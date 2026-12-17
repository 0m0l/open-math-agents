import Mathlib

/-!
# Centrality of `e_{QR}` in `k C_H(R)` for Brauer pairs in normalizer subsystems

Source: https://mathoverflow.net/questions/422841

Let `G` be a finite group, `k` an algebraically closed field of characteristic `p > 0`,
`b` a block of `k[G]`, `(P, e)` a maximal `(G, b)`-Brauer pair, and for `U ≤ P`, let `e_U`
be the unique block of `k[C_G(U)]` with `(U, e_U) ≤ (P, e)`. Let `Q ≤ P` be fully
`F_{(P,e)}(G,b)`-normalized, set `H = N_G(Q, e_Q)`, and let `R ≤ N_P(Q)`.
MathOverflow 422841 asks whether `(R, e_{QR})` is an `(H, e_Q)`-Brauer pair and in
particular why `e_{QR}` is central in `k[C_H(R)]` (a claim attributed in the post to the
proof of Proposition 8.5.4 in Linckelmann's *The Block Theory of Finite Group Algebras*, vol. 2).

We formalize the claim that `e_{QR}` is central in `k[C_H(R)]` (which is a necessary
condition for `(R, e_{QR})` to be an `(H, e_Q)`-Brauer pair) so that a counterexample
(`OMA.disproof`) refutes both centrality and the Brauer-pair property.
-/

namespace OMA.S_mo_422841

open scoped BigOperators

/-- Predicate expressing that `x : MonoidAlgebra k G` belongs to the subalgebra `k[M]`
for a subgroup `M ≤ G`. -/
def inSubalg (k : Type*) [Semiring k] {G : Type*} [Group G]
    (M : Subgroup G) (x : MonoidAlgebra k G) : Prop :=
  ∀ g : G, x.coeff g ≠ 0 → g ∈ M

/-- Conjugation action of `g : G` on `MonoidAlgebra k G`: `g * x * g⁻¹`. -/
noncomputable def conjAlg (k : Type*) [Semiring k] {G : Type*} [Group G]
    (g : G) (x : MonoidAlgebra k G) : MonoidAlgebra k G :=
  MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ (1 : k)

/-- Predicate expressing that `x` lies in the center `Z(k[M])` inside `k[G]`. -/
def IsCentralIn (k : Type*) [Semiring k] {G : Type*} [Group G]
    (M : Subgroup G) (x : MonoidAlgebra k G) : Prop :=
  inSubalg k M x ∧ ∀ m ∈ M, conjAlg k m x = x

/-- A block idempotent of `k[M]` is a primitive central idempotent in `k[M]`. -/
def IsBlock (k : Type*) [CommRing k] {G : Type*} [Group G]
    (M : Subgroup G) (b : MonoidAlgebra k G) : Prop :=
  b ≠ 0 ∧ b * b = b ∧ IsCentralIn k M b ∧
    ∀ f, IsCentralIn k M f → f * f = f → f * b = f → f = 0 ∨ f = b

/-- The Brauer projection onto `C_G(U)`: restriction of coefficients to `Subgroup.centralizer U`. -/
noncomputable def brauerProj (k : Type*) [Semiring k] {G : Type*} [Group G] [Fintype G]
    (U : Subgroup G) (x : MonoidAlgebra k G) : MonoidAlgebra k G := by
  classical
  exact ∑ g : G, if g ∈ Subgroup.centralizer (U : Set G) then
    x.coeff g • MonoidAlgebra.single g (1 : k) else 0

/-- A Brauer pair `(P, e)` for `(G, k)` consists of a `p`-subgroup `P ≤ G` and a block `e`
of `k[C_G(P)]`. -/
def IsBrauerPair (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G]
    (P : Subgroup G) (e : MonoidAlgebra k G) : Prop :=
  IsPGroup p P ∧ IsBlock k (Subgroup.centralizer (P : Set G)) e

/-- Direct normal inclusion of Brauer pairs: `(U, f) ◁ (V, g)`. -/
def NormalSubpair (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G] [Fintype G]
    (U V : Subgroup G) (f g : MonoidAlgebra k G) : Prop :=
  IsBrauerPair p k U f ∧ IsBrauerPair p k V g ∧
    U ≤ V ∧ (∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U) ∧
    (∀ v ∈ V, conjAlg k v f = f) ∧ brauerProj k V f * g = g

/-- Inclusion of Brauer pairs `(U, f) ≤ (V, g)`, the reflexive-transitive closure of `◁`. -/
def SubpairLe (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G] [Fintype G]
    (a b : Subgroup G × MonoidAlgebra k G) : Prop :=
  Relation.ReflTransGen (fun x y => NormalSubpair p k x.1 y.1 x.2 y.2) a b

/-- `(P, e)` is a `(G, b)`-Brauer pair when `(P, e)` is a Brauer pair with `(1, b) ≤ (P, e)`. -/
def IsGBrauerPair (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G] [Fintype G]
    (b : MonoidAlgebra k G) (P : Subgroup G) (e : MonoidAlgebra k G) : Prop :=
  IsBrauerPair p k P e ∧ SubpairLe p k (⊥, b) (P, e)

/-- Maximal `(G, b)`-Brauer pair with respect to subpair inclusion. -/
def IsMaximalGBrauerPair (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G] [Fintype G]
    (b : MonoidAlgebra k G) (P : Subgroup G) (e : MonoidAlgebra k G) : Prop :=
  IsGBrauerPair p k b P e ∧
    ∀ P' e', IsGBrauerPair p k b P' e' → SubpairLe p k (P, e) (P', e') → P' = P ∧ e' = e

/-- `Q'` is `F_{(P,e)}(G,b)`-conjugate to `Q` in `P` when conjugation by some `g : G`
maps `(Q, e_Q)` to `(Q', e_{Q'})`. -/
def IsFusionConj (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G] [Fintype G]
    (P : Subgroup G) (e : MonoidAlgebra k G) (Q Q' : Subgroup G) : Prop :=
  ∃ g : G, ∃ f f',
    IsBrauerPair p k Q f ∧ SubpairLe p k (Q, f) (P, e) ∧
    IsBrauerPair p k Q' f' ∧ SubpairLe p k (Q', f') (P, e) ∧
    Q' = Q.map (MulAut.conj g).toMonoidHom ∧ conjAlg k g f = f'

/-- `Q ≤ P` is fully `F`-normalized if `|N_P(Q')| ≤ |N_P(Q)|` for all `F`-conjugates `Q'`. -/
def IsFullyNormalized (p : ℕ) (k : Type*) [CommRing k] {G : Type*} [Group G] [Fintype G]
    (P : Subgroup G) (e : MonoidAlgebra k G) (Q : Subgroup G) : Prop :=
  Q ≤ P ∧ ∀ Q' : Subgroup G, Q' ≤ P → IsFusionConj p k P e Q Q' →
    Nat.card ↥(Subgroup.normalizer (Q' : Set G) ⊓ P) ≤
      Nat.card ↥(Subgroup.normalizer (Q : Set G) ⊓ P)

/-- The stabilizer `N_G(Q, e_Q)` of the Brauer pair `(Q, e_Q)` in `G`. -/
noncomputable def normalizerStab (k : Type*) [Semiring k] {G : Type*} [Group G]
    (Q : Subgroup G) (e_Q : MonoidAlgebra k G) : Subgroup G where
  carrier := {g : G | g ∈ Subgroup.normalizer (Q : Set G) ∧ conjAlg k g e_Q = e_Q}
  one_mem' := ⟨Subgroup.one_mem _, by simp [conjAlg, ← MonoidAlgebra.one_def]⟩
  mul_mem' := by
    rintro a b ⟨haN, haE⟩ ⟨hbN, hbE⟩
    have hmul : conjAlg k (a * b) e_Q = conjAlg k a (conjAlg k b e_Q) := by
      simp only [conjAlg, mul_inv_rev]
      have h1 : MonoidAlgebra.single (a * b) (1 : k) =
          MonoidAlgebra.single a (1 : k) * MonoidAlgebra.single b (1 : k) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      have h2 : MonoidAlgebra.single (b⁻¹ * a⁻¹) (1 : k) =
          MonoidAlgebra.single b⁻¹ (1 : k) * MonoidAlgebra.single a⁻¹ (1 : k) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [h1, h2]
      simp only [mul_assoc]
    exact ⟨Subgroup.mul_mem _ haN hbN, by rw [hmul, hbE, haE]⟩
  inv_mem' := by
    rintro a ⟨haN, haE⟩
    refine ⟨Subgroup.inv_mem _ haN, ?_⟩
    have hmul : conjAlg k (a⁻¹ * a) e_Q = conjAlg k a⁻¹ (conjAlg k a e_Q) := by
      simp only [conjAlg, mul_inv_rev]
      have h1 : MonoidAlgebra.single (a⁻¹ * a) (1 : k) =
          MonoidAlgebra.single a⁻¹ (1 : k) * MonoidAlgebra.single a (1 : k) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      have h2 : MonoidAlgebra.single (a⁻¹ * a⁻¹⁻¹) (1 : k) =
          MonoidAlgebra.single a⁻¹ (1 : k) * MonoidAlgebra.single a⁻¹⁻¹ (1 : k) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [h1, h2]
      simp only [mul_assoc]
    have hone : conjAlg k (1 : G) e_Q = e_Q := by
      simp [conjAlg, ← MonoidAlgebra.one_def]
    have h := congrArg (conjAlg k a⁻¹) haE
    rw [← hmul, inv_mul_cancel, hone] at h
    exact h.symm

/-- Claim in MathOverflow 422841: for any finite group `G`, algebraically closed field `k` of
characteristic `p > 0`, block `b` of `k[G]`, maximal `(G, b)`-Brauer pair `(P, e)`, fully
`F`-normalized `Q ≤ P`, and `R ≤ N_P(Q)`, the block `e_{QR}` is central in `k[C_H(R)]`
where `H = N_G(Q, e_Q)`. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (p : ℕ) [Fact p.Prime]
      (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
      (b : MonoidAlgebra k G), IsBlock k (⊤ : Subgroup G) b →
      ∀ (P : Subgroup G) (e : MonoidAlgebra k G),
        IsMaximalGBrauerPair p k b P e →
        ∀ (Q : Subgroup G) (e_Q : MonoidAlgebra k G),
          IsFullyNormalized p k P e Q →
          IsBrauerPair p k Q e_Q →
          SubpairLe p k (Q, e_Q) (P, e) →
          (∀ f, IsBrauerPair p k Q f → SubpairLe p k (Q, f) (P, e) → f = e_Q) →
          ∀ (R : Subgroup G), R ≤ Subgroup.normalizer (Q : Set G) ⊓ P →
            ∀ (e_QR : MonoidAlgebra k G),
              IsBrauerPair p k (Q ⊔ R) e_QR →
              SubpairLe p k (Q ⊔ R, e_QR) (P, e) →
              (∀ f, IsBrauerPair p k (Q ⊔ R) f → SubpairLe p k (Q ⊔ R, f) (P, e) → f = e_QR) →
              IsCentralIn k (Subgroup.centralizer (R : Set G) ⊓ normalizerStab k Q e_Q) e_QR := by
  sorry

end OMA.S_mo_422841
