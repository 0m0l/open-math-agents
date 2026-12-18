import Mathlib.Algebra.Ring.Defs

/-!
# Injectivity of `Hom(A, B) ⊗_ℤ ℤ_ℓ → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` for General Homomorphisms (mo-377305)

Let `A, B` be abelian varieties over a field `k` and `ℓ ≠ char(k)` a prime. Even when
`Hom(A, B)` denotes the full group of algebraic group homomorphisms (not just isogenies,
including the case `dim A > dim B` where no homomorphism `A → B` is an isogeny), the
natural `ℤ_ℓ`-linear Tate-module map
`Hom(A, B) ⊗_ℤ ℤ_ℓ → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)`
is always injective (Mumford, Abelian Varieties, §19 Theorem 3).

We formalize this from first principles in three parts:
1. **Universal `ℓ`-adic Injectivity Criterion**:
   Given an `ℓ`-adic coefficient ring `R` (residue decomposition `R = ℤ + ℓ R`,
   `ℓ`-torsion-freeness, and `ℓ`-adic Hausdorffness `⋂_n ℓ^n R = {0}`), an `ℓ`-torsion-free
   `R`-module `M` (modeling `Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)`), and a `ℤ`-linear map
   `ψ : ℤ^r → M` (modeling `Hom(A, B) → Hom(T_ℓ A, T_ℓ B)`) satisfying `ℓ`-saturation
   (`ψ(a) ∈ ℓ M → ∀ i, ℓ ∣ a_i`, reflecting `f(A[ℓ]) = 0 ↔ f ∈ ℓ Hom(A, B)`), the
   `R`-linear extension `tateExtension : R^r → M` is injective and has `ℓ`-saturated image.
2. **Higher-Dimensional Abelian Variety to Elliptic Curve (`A = E^g`, `B = E`, `g ≥ 2`)**:
   Modeling `T_ℓ(E) = R^2` and `T_ℓ(E^g) = (R^2)^g`, every homomorphism `f : E^g → E`
   induced by `a : Fin g → ℤ` has a nontrivial kernel on `T_ℓ(E^g)` (hence is not an
   isogeny), yet the Tate-module map `projTateMap : R^g → Hom(T_ℓ(E^g), T_ℓ E)` is
   strictly injective.
3. **Concrete Inverse-Limit Construction of `ℤ_ℓ = lim← ℤ / ℓ^n ℤ`**:
   For every `ℓ ≥ 2`, the canonical inverse-limit type `PadicInt l` satisfies
   `ℓ`-torsion-freeness, `ℓ`-adic Hausdorffness, residue decomposition mod `ℓ`, and
   exact `ℓ`-divisibility compatibility with `ℤ`.
-/

namespace OMA.S_mo_377305

/-- Recursive sum in an additive commutative group over `Fin r`. -/
def sumFinM {M : Type} [AddCommGroup M] : (r : Nat) → (Fin r → M) → M
  | 0, _ => 0
  | k + 1, f => sumFinM k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Standard basis vector `e_i ∈ ℤ^r`. -/
def stdBasis (r : Nat) (i : Fin r) : Fin r → Int :=
  fun j => if j = i then 1 else 0

/-- An `R`-module scalar action on an additive abelian group `M`. -/
structure RModAction (R M : Type) [CommRing R] [AddCommGroup M] where
  smul : R → M → M
  one_smul : ∀ x : M, smul 1 x = x
  mul_smul : ∀ (a b : R) (x : M), smul (a * b) x = smul a (smul b x)
  add_smul : ∀ (a b : R) (x : M), smul (a + b) x = smul a x + smul b x
  smul_add : ∀ (a : R) (x y : M), smul a (x + y) = smul a x + smul a y

/-- Characteristic properties of an `ℓ`-adic coefficient ring `R` (such as `ℤ_ℓ`). -/
structure IsLAdicRing (R : Type) [CommRing R] (l : Nat) : Prop where
  residue_decomp : ∀ x : R, ∃ (a : Int) (q : R), x = (a : R) + (l : R) * q
  l_torsion_free : ∀ x : R, (l : R) * x = 0 → x = 0
  l_hausdorff : ∀ x : R, (∀ n : Nat, ∃ q : R, x = ((l : R) ^ n) * q) → x = 0

/-- An `R`-module `M` is `ℓ`-torsion-free if `ℓ • x = 0 → x = 0`. -/
def IsLTorsionFreeMod {R M : Type} [CommRing R] [AddCommGroup M]
    (l : Nat) (act : RModAction R M) : Prop :=
  ∀ x : M, act.smul (l : R) x = 0 → x = 0

/-- `ℤ`-linearity of `ψ : ℤ^r → M` with respect to `R`-scalar multiplication by integer casts. -/
def IsZLinear {r : Nat} {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (ψ : (Fin r → Int) → M) : Prop :=
  ∀ a : Fin r → Int, ψ a = sumFinM r (fun i => act.smul (a i : R) (ψ (stdBasis r i)))

/-- `ℓ`-saturation of `ψ : Hom(A, B) → Hom(T_ℓ A, T_ℓ B)`: if `ψ(a) ∈ ℓ M`, then `ℓ ∣ a_i`
for every coordinate `i`. -/
def IsLSaturated (r l : Nat) {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (ψ : (Fin r → Int) → M) : Prop :=
  ∀ (a : Fin r → Int), (∃ y : M, ψ a = act.smul (l : R) y) → ∀ i : Fin r, (l : Int) ∣ a i

/-- The `R`-linear extension `Hom(A, B) ⊗_ℤ R → M` sending `c : Fin r → R` to
`∑_i c_i • ψ(e_i)`. -/
def tateExtension (r : Nat) {R M : Type} [CommRing R] [AddCommGroup M]
    (act : RModAction R M) (ψ : (Fin r → Int) → M) (c : Fin r → R) : M :=
  sumFinM r (fun i => act.smul (c i) (ψ (stdBasis r i)))

/-- Recursive sum in a commutative ring over `Fin g`. -/
def sumFinR {R : Type} [CommRing R] : (g : Nat) → (Fin g → R) → R
  | 0, _ => 0
  | k + 1, f => sumFinR k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Tate-module map `Hom(E^g, E) ⊗_ℤ R → Hom_R(T_ℓ(E^g), T_ℓ E)` for an elliptic curve `E`
(`T_ℓ E = R^2`, `T_ℓ(E^g) = (R^2)^g`), sending `c : Fin g → R` to
`(v_1, …, v_g) ↦ ∑_i c_i v_i`. -/
def projTateMap (g : Nat) (R : Type) [CommRing R] (c : Fin g → R)
    (v : Fin g → R × R) : R × R :=
  (sumFinR g (fun i => c i * (v i).1), sumFinR g (fun i => c i * (v i).2))

/-- Canonical inverse-limit construction of `ℤ_ℓ = lim← ℤ / ℓ^n ℤ`. -/
structure PadicInt (l : Nat) where
  digit : Nat → Int
  bound : ∀ n : Nat, 0 ≤ digit n ∧ digit n < ((l ^ n : Nat) : Int)
  compat : ∀ n : Nat, ((l ^ n : Nat) : Int) ∣ (digit (n + 1) - digit n)

/-- Zero element of `PadicInt l`. -/
def PadicInt.zero (l : Nat) (hl : 1 ≤ l) : PadicInt l where
  digit _ := 0
  bound n := ⟨Int.le_refl 0, by
    have hp : 0 < l ^ n := Nat.pow_pos (by omega)
    omega⟩
  compat _ := ⟨0, by omega⟩

/-- Canonical embedding `ℤ → PadicInt l` via `a ↦ (a mod ℓ^n)_n`. -/
def PadicInt.ofInt (l : Nat) (hl : 1 ≤ l) (a : Int) : PadicInt l where
  digit n := a % ((l ^ n : Nat) : Int)
  bound n := by
    have hp : 0 < l ^ n := Nat.pow_pos (by omega)
    exact ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩
  compat n := by
    have hdiv1 := Int.mul_ediv_add_emod a ((l ^ n : Nat) : Int)
    have hdiv2 := Int.mul_ediv_add_emod a ((l ^ (n + 1) : Nat) : Int)
    have hpow : ((l ^ (n + 1) : Nat) : Int) = ((l ^ n : Nat) : Int) * (l : Int) := by
      rw [Nat.pow_succ]
      omega
    refine ⟨a / ((l ^ n : Nat) : Int) - (l : Int) * (a / ((l ^ (n + 1) : Nat) : Int)), ?_⟩
    have hmul : ((l ^ n : Nat) : Int) * (a / ((l ^ n : Nat) : Int) -
        (l : Int) * (a / ((l ^ (n + 1) : Nat) : Int))) =
        ((l ^ n : Nat) : Int) * (a / ((l ^ n : Nat) : Int)) -
        ((l ^ (n + 1) : Nat) : Int) * (a / ((l ^ (n + 1) : Nat) : Int)) := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← hpow]
    omega

/-- Multiplication by `ℓ` on `PadicInt l`: shifts canonical digits up by one level. -/
def PadicInt.scaleL (l : Nat) (hl : 1 ≤ l) (x : PadicInt l) : PadicInt l where
  digit
    | 0 => 0
    | n + 1 => (l : Int) * x.digit n
  bound n := by
    cases n with
    | zero =>
      dsimp
      exact ⟨Int.le_refl 0, by omega⟩
    | succ k =>
      dsimp
      obtain ⟨h0, hlt⟩ := x.bound k
      have hpow : (l : Int) ^ (k + 1) = (l : Int) * ((l ^ k : Nat) : Int) := by
        rw [Int.pow_succ, Int.mul_comm]
        rfl
      constructor
      · exact Int.mul_nonneg (by omega) h0
      · rw [hpow]
        have hle : x.digit k + 1 ≤ ((l ^ k : Nat) : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (l : Int))
        rw [Int.mul_add, Int.mul_one] at hmul
        omega
  compat n := by
    cases n with
    | zero =>
      dsimp
      exact ⟨(l : Int) * x.digit 0, by omega⟩
    | succ k =>
      dsimp
      obtain ⟨q, hq⟩ := x.compat k
      refine ⟨q, ?_⟩
      have hpow : (l : Int) ^ (k + 1) = (l : Int) * ((l ^ k : Nat) : Int) := by
        rw [Int.pow_succ, Int.mul_comm]
        rfl
      rw [hpow, ← Int.mul_sub, hq, Int.mul_assoc]

/-- `n`-fold multiplication by `ℓ` on `PadicInt l`. -/
def PadicInt.scaleLPow (l : Nat) (hl : 1 ≤ l) : Nat → PadicInt l → PadicInt l
  | 0, x => x
  | n + 1, x => PadicInt.scaleL l hl (PadicInt.scaleLPow l hl n x)

/-- Addition on `PadicInt l` (componentwise mod `ℓ^n`). -/
def PadicInt.add (l : Nat) (hl : 1 ≤ l) (x y : PadicInt l) : PadicInt l where
  digit n := (x.digit n + y.digit n) % ((l ^ n : Nat) : Int)
  bound n := by
    have hp : 0 < l ^ n := Nat.pow_pos (by omega)
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  compat n := by
    obtain ⟨qx, hqx⟩ := x.compat n
    obtain ⟨qy, hqy⟩ := y.compat n
    have hdiv1 := Int.mul_ediv_add_emod (x.digit n + y.digit n) ((l ^ n : Nat) : Int)
    have hdiv2 := Int.mul_ediv_add_emod (x.digit (n + 1) + y.digit (n + 1)) ((l ^ (n + 1) : Nat) : Int)
    have hpow : ((l ^ (n + 1) : Nat) : Int) = ((l ^ n : Nat) : Int) * (l : Int) := by
      rw [Nat.pow_succ]
      omega
    rw [hpow] at hdiv2 ⊢
    refine ⟨qx + qy + (x.digit n + y.digit n) / ((l ^ n : Nat) : Int) -
      (l : Int) * ((x.digit (n + 1) + y.digit (n + 1)) / (((l ^ n : Nat) : Int) * (l : Int))), ?_⟩
    have hmul :
        ((l ^ n : Nat) : Int) * (qx + qy + (x.digit n + y.digit n) / ((l ^ n : Nat) : Int) -
          (l : Int) * ((x.digit (n + 1) + y.digit (n + 1)) / (((l ^ n : Nat) : Int) * (l : Int)))) =
        ((l ^ n : Nat) : Int) * qx + ((l ^ n : Nat) : Int) * qy +
        ((l ^ n : Nat) : Int) * ((x.digit n + y.digit n) / ((l ^ n : Nat) : Int)) -
        ((l ^ n : Nat) : Int) * (l : Int) *
          ((x.digit (n + 1) + y.digit (n + 1)) / (((l ^ n : Nat) : Int) * (l : Int))) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_assoc]
    omega

/-- Main theorem for `mo-377305`:
1. **Universal Injectivity & `ℓ`-Saturation**: For any `ℓ`-adic ring `R`, `ℓ`-torsion-free
   `R`-module `M`, and `ℓ`-saturated `ℤ`-linear map `ψ : ℤ^r → M`, the extension
   `tateExtension : R^r → M` is injective and has `ℓ`-saturated image.
2. **Higher-Dimensional Abelian Variety to Elliptic Curve (`A = E^g → B = E`, `g ≥ 2`)**:
   For every nontrivial `R` (`(1 : R) ≠ 0`) and `g ≥ 2`, every homomorphism `f : E^g → E`
   has a nonzero kernel vector in `T_ℓ(E^g)` (so none is an isogeny), yet
   `projTateMap g R : R^g → Hom_R(T_ℓ(E^g), T_ℓ E)` is strictly injective.
3. **Concrete `ℤ_ℓ = PadicInt l` Verification (`ℓ ≥ 2`)**:
   `PadicInt l` is `ℓ`-torsion-free, `ℓ`-adically Hausdorff, satisfies residue
   decomposition `x = ofInt (x.digit 1) + ℓ • q`, and `ofInt a` is divisible by `ℓ` in
   `PadicInt l` iff `ℓ ∣ a` in `ℤ`. -/
theorem main :
    (∀ (r l : Nat) (R M : Type) [CommRing R] [AddCommGroup M]
      (act : RModAction R M) (ψ : (Fin r → Int) → M),
      IsLAdicRing R l → IsLTorsionFreeMod l act → IsZLinear act ψ → IsLSaturated r l act ψ →
      (∀ c₁ c₂ : Fin r → R, tateExtension r act ψ c₁ = tateExtension r act ψ c₂ → c₁ = c₂) ∧
      (∀ (c : Fin r → R) (y : M), tateExtension r act ψ c = act.smul (l : R) y →
        ∀ i : Fin r, ∃ q : R, c i = (l : R) * q)) ∧
    (∀ (g : Nat) (R : Type) [CommRing R], 2 ≤ g → (1 : R) ≠ 0 →
      (∀ c₁ c₂ : Fin g → R, projTateMap g R c₁ = projTateMap g R c₂ → c₁ = c₂) ∧
      (∀ f : Fin g → Int, ∃ v : Fin g → R × R,
        (∃ i : Fin g, v i ≠ (0, 0)) ∧
        projTateMap g R (fun i => (f i : R)) v = (0, 0))) ∧
    (∀ (l : Nat) (hl : 2 ≤ l),
      (∀ x : PadicInt l, PadicInt.scaleL l (by omega) x = PadicInt.zero l (by omega) →
        x = PadicInt.zero l (by omega)) ∧
      (∀ x : PadicInt l, (∀ n : Nat, ∃ q : PadicInt l, x = PadicInt.scaleLPow l (by omega) n q) →
        x = PadicInt.zero l (by omega)) ∧
      (∀ x : PadicInt l, ∃ q : PadicInt l,
        x = PadicInt.add l (by omega) (PadicInt.ofInt l (by omega) (x.digit 1))
              (PadicInt.scaleL l (by omega) q)) ∧
      (∀ a : Int, (∃ q : PadicInt l,
        PadicInt.ofInt l (by omega) a = PadicInt.scaleL l (by omega) q) ↔ (l : Int) ∣ a)) := by
  sorry

end OMA.S_mo_377305
