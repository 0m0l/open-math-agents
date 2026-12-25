/-
Dualizing sheaf of the classifying stack BG versus Delta_* omega_{BG} = Ind_G^{G x G} k

Source: https://mathoverflow.net/questions/460576
For an algebraic group G over a field k, Rep(G) ~= IndCoh(BG). The question
asks why omega_{BG} seems to correspond both to the trivial representation
(monoidal unit) and to the regular representation (unit of self-duality).
The author's edit resolves the confusion: omega_{BG} is the trivial
representation k, whereas Delta_* omega_{BG} (the unit of Verdier self-duality
on BG x BG) is the induced representation Ind_G^{G x G} k, i.e., the regular
representation k[G] as a G x G-bimodule!

We formalize the exact representation-theoretic structure for any group G
and field k:
1. Induced bimodule Ind_G^{G x G} k = {f : G x G -> k | f(h1 g, h2 g) = f(h1, h2)}
   carrying the left (G x G)-action ((g1, g2) • f)(h1, h2) = f(g1^{-1} h1, g2^{-1} h2),
   isomorphic (k-linearly AND (G x G)-equivariantly!) to the regular bimodule
   Reg(G, k) = (G -> k) with ((g1, g2) • phi)(x) = phi(g1^{-1} x g2).
2. Frobenius reciprocity (explicit k-linear equivalence):
   For ANY (G x G)-representation V over k (with any MulAction/DistribMulAction),
   (G x G)-equivariant k-linear maps V -> Reg(G, k) correspond bijectively and
   k-linearly to diagonal Delta(G)-invariant linear functionals lambda : V ->ₗ[k] k
   (lambda((g, g) • v) = lambda(v) for all g in G, v in V).
   Equivalently, Hom_{G x G}(V, Delta_* omega_{BG}) ~= Hom_G(Delta^* V, omega_{BG})!
3. Distinction between omega_{BG} (trivial rep) and Delta_* omega_{BG} (regular rep):
   For any finite group G, finrank_k (G -> k) = |G| while finrank_k k = 1, so
   Reg(G, k) ~=ₗ[k] k iff |G| = 1 (hence omega_{BG} != Delta_* omega_{BG} for
   every nontrivial finite group G!).
4. Invariants of Reg(G, k):
   - Left G-invariants {phi : G -> k | forall g x, phi(g^{-1} x) = phi(x)} are
     isomorphic to k (1-dimensional: Hom_G(k, k[G]) ~= k, matching the counit
     pushforward of Delta_* omega_{BG} along pr_2 : BG x BG -> BG being omega_{BG}!).
   - Diagonal Delta(G)-invariants {phi : G -> k | forall g x, phi(g^{-1} x g) = phi(x)}
     are precisely the class functions on G (which have dimension >= 2 for |G| >= 2,
     matching the Hochschild/inertia invariants of Delta_* omega_{BG}!).

Not formalized: derived/dg-categorical structure of IndCoh(BG) for general
non-finite algebraic groups G.

Conventions: groups and vector spaces live in Type; k[G] is modeled as the
function module G -> k (equal to the group algebra for finite G).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_460576

/-- The induced representation Ind_G^{G x G} k inside (G x G -> k). -/
def indDiag (G k : Type) [Group G] [Field k] : Submodule k (G × G → k) where
  carrier := {f | ∀ h1 h2 g : G, f (h1 * g, h2 * g) = f (h1, h2)}
  add_mem' := fun {a b} ha hb h1 h2 g => by simp [ha h1 h2 g, hb h1 h2 g]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c {a} ha h1 h2 g => by simp [ha h1 h2 g]

/-- The (G x G)-action on Ind_G^{G x G} k: ((g1, g2) • f)(h1, h2) = f(g1^{-1} h1, g2^{-1} h2). -/
def indAct {G k : Type} [Group G] [Field k] (p : G × G) (f : indDiag G k) : indDiag G k :=
  ⟨fun h => f.1 (p.1⁻¹ * h.1, p.2⁻¹ * h.2), fun h1 h2 g => by
    change f.1 (p.1⁻¹ * (h1 * g), p.2⁻¹ * (h2 * g)) = f.1 (p.1⁻¹ * h1, p.2⁻¹ * h2)
    rw [← mul_assoc, ← mul_assoc]
    exact f.2 (p.1⁻¹ * h1) (p.2⁻¹ * h2) g⟩

/-- The (G x G)-bimodule action on the regular representation G -> k. -/
def regAct {G k : Type} [Group G] [Field k] (p : G × G) (φ : G → k) : G → k :=
  fun x => φ (p.1⁻¹ * x * p.2)

/-- (G x G)-equivariant linear maps V -> (G -> k). -/
def eqvHom (G k V : Type) [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G × G → V →ₗ[k] V) : Submodule k (V →ₗ[k] (G → k)) where
  carrier := {Φ | ∀ p : G × G, ∀ v : V, Φ (ρ p v) = regAct p (Φ v)}
  add_mem' := fun {a b} ha hb p v => funext fun x => by
    change (a (ρ p v) x) + (b (ρ p v) x) = (a v (p.1⁻¹ * x * p.2)) + (b v (p.1⁻¹ * x * p.2))
    rw [congrFun (ha p v) x, congrFun (hb p v) x]; rfl
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {a} ha p v => funext fun x => by
    change c • (a (ρ p v) x) = c • (a v (p.1⁻¹ * x * p.2))
    rw [congrFun (ha p v) x]; rfl

/-- Diagonal Delta(G)-invariant linear functionals V ->ₗ[k] k. -/
def diagInv (G k V : Type) [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G × G → V →ₗ[k] V) : Submodule k (V →ₗ[k] k) where
  carrier := {μ | ∀ g : G, ∀ v : V, μ (ρ (g, g) v) = μ v}
  add_mem' := fun {a b} ha hb g v => by simp [ha g v, hb g v]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {a} ha g v => by simp [ha g v]

/-- Left G-invariants of G -> k. -/
def leftInv (G k : Type) [Group G] [Field k] : Submodule k (G → k) where
  carrier := {φ | ∀ g x : G, φ (g⁻¹ * x) = φ x}
  add_mem' := fun {a b} ha hb g x => by simp [ha g x, hb g x]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {a} ha g x => by simp [ha g x]

theorem main : (∀ (G k : Type) [Group G] [Field k], ∃ e : indDiag G k ≃ₗ[k] (G → k), (∀ p : G × G, ∀ f : indDiag G k, e (indAct p f) = regAct p (e f)) ∧ (∀ f : indDiag G k, ∀ x : G, e f x = f.1 (x, 1))) ∧ (∀ (G k V : Type) [Group G] [Field k] [AddCommGroup V] [Module k V] (ρ : G × G → V →ₗ[k] V), ρ (1, 1) = LinearMap.id → (∀ p q : G × G, ρ (p * q) = (ρ p).comp (ρ q)) → Nonempty (eqvHom G k V ρ ≃ₗ[k] diagInv G k V ρ)) ∧ (∀ (G k : Type) [Group G] [Fintype G] [Field k], Module.finrank k (G → k) = Fintype.card G ∧ (Nonempty ((G → k) ≃ₗ[k] k) ↔ Fintype.card G = 1)) ∧ (∀ (G k : Type) [Group G] [Field k], Nonempty (leftInv G k ≃ₗ[k] k) ∧ (∀ φ : G → k, (∀ g : G, regAct (g, g) φ = φ) ↔ ∀ g x : G, φ (g⁻¹ * x * g) = φ x)) := by sorry

end OMA.S_mo_460576
