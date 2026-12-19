import Mathlib.Init

namespace OMA.S_mo_476353

/-!
# de Rham cohomology relative to a closed subset (mo-476353)

Problem: Does there exist a sheaf-theoretic version of relative de Rham cohomology H^\bullet(M, N)
for an arbitrary closed subset N \subseteq M (not required to be a submanifold), defined by
requiring forms \omega \in \Omega^\bullet(M) to vanish on some open neighborhood U \supseteq N?

Answer: Yes. This is the global sections complex \Omega^\bullet(M, N) = \Gamma(M, j_! j^{-1} \Omega^\bullet_M)
of the extension-by-zero subsheaf along the open complement j : M \setminus N \hookrightarrow M.
Concretely, for any topological space M, any closed (in fact arbitrary) subset N \subseteq M,
and any cochain complex of forms with local exterior derivative d:
1. The forms vanishing on some open neighborhood U \supseteq N form a well-defined subcomplex
   \Omega^\bullet(M, N) \subseteq \Omega^\bullet(M) (closed under 0, +, -, and d, with d^2 = 0).
2. They fit into an exact sequence of cochain complexes
     0 \to \Omega^k(M, N) \xrightarrow{\iota} \Omega^k(M) \xrightarrow{q} \Omega^k_{\mathrm{germ}}(N) \to 0
   where \Omega^k_{\mathrm{germ}}(N) = \Omega^k(M) / \sim_N is the quotient by equality on an
   open neighborhood of N, with a well-defined induced germ differential d_{\mathrm{germ}}
   satisfying d_{\mathrm{germ}} \circ q = q \circ d and d_{\mathrm{germ}}^2 = 0.
3. The construction is genuinely non-degenerate (there exists a witness with a nonzero relative
   form and a global form not vanishing near N).
-/

/-- Topological space structure (open sets containing the whole space and closed under binary intersection). -/
structure TopSpace where
  X : Type
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)

/-- U is an open neighborhood of the subset N in T. -/
def IsOpenNbhd (T : TopSpace) (N U : T.X → Prop) : Prop :=
  T.IsOpen U ∧ ∀ x, N x → U x

/-- Cochain complex of differential forms on T equipped with a local vanishing predicate on open sets. -/
structure DeRhamComplex (T : TopSpace) where
  Form : Nat → Type
  zero : ∀ k, Form k
  add : ∀ k, Form k → Form k → Form k
  neg : ∀ k, Form k → Form k
  add_assoc : ∀ k (a b c : Form k), add k (add k a b) c = add k a (add k b c)
  add_comm : ∀ k (a b : Form k), add k a b = add k b a
  zero_add : ∀ k (a : Form k), add k (zero k) a = a
  add_neg_cancel : ∀ k (a : Form k), add k a (neg k a) = zero k
  d : ∀ k, Form k → Form (k + 1)
  d_add : ∀ k (a b : Form k), d k (add k a b) = add (k + 1) (d k a) (d k b)
  d_neg : ∀ k (a : Form k), d k (neg k a) = neg (k + 1) (d k a)
  d_comp : ∀ k (a : Form k), d (k + 1) (d k a) = zero (k + 2)
  VanishesOn : ∀ k, Form k → (T.X → Prop) → Prop
  vanishes_zero : ∀ k U, VanishesOn k (zero k) U
  vanishes_add : ∀ k a b U, VanishesOn k a U → VanishesOn k b U → VanishesOn k (add k a b) U
  vanishes_neg : ∀ k a U, VanishesOn k a U → VanishesOn k (neg k a) U
  vanishes_mono : ∀ k a U V, (∀ x, V x → U x) → VanishesOn k a U → VanishesOn k a V
  vanishes_d : ∀ k a U, T.IsOpen U → VanishesOn k a U → VanishesOn (k + 1) (d k a) U

/-- A form vanishes on some open neighborhood of N. -/
def VanishesNearNbhd (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop)
    (k : Nat) (ω : D.Form k) : Prop :=
  ∃ U, IsOpenNbhd T N U ∧ D.VanishesOn k ω U

/-- The relative de Rham group \Omega^k(M, N) of forms vanishing on some open neighborhood of N. -/
def RelForm (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) : Type :=
  { ω : D.Form k // VanishesNearNbhd T D N k ω }

/-- Germ equivalence relation along N: two forms agree on some open neighborhood of N. -/
def GermRel (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop)
    (k : Nat) (ω₁ ω₂ : D.Form k) : Prop :=
  VanishesNearNbhd T D N k (D.add k ω₁ (D.neg k ω₂))

/-- The germ quotient \Omega^k_{\mathrm{germ}}(N) = \Omega^k(M) / \sim_N. -/
def GermForm (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat) : Type :=
  Quot (GermRel T D N k)

/-- Exactness of 0 → A → B → C → 0 with basepoint z : B. -/
def IsShortExact {A B C : Type} (ι : A → B) (q : B → C) (z : B) : Prop :=
  (∀ x y : A, ι x = ι y → x = y) ∧
  (∀ c : C, ∃ b : B, q b = c) ∧
  (∀ b : B, q b = q z ↔ ∃ x : A, ι x = b)

/--
Main theorem (mo-476353):
For any topological space T, any subset N ⊆ T (no submanifold assumption), and any de Rham
cochain complex D on T:
1. Subcomplex closure: VanishesNearNbhd is closed under 0, +, -, and d, inducing a relative
   differential relD : \Omega^k(M, N) → \Omega^{k+1}(M, N) with relD ∘ relD = 0.
2. Short exact sequence: 0 → \Omega^k(M, N) → \Omega^k(M) → \Omega^k_{\mathrm{germ}}(N) → 0
   is exact in every degree k.
3. Induced germ differential: there exists germD : \Omega^k_{\mathrm{germ}}(N) → \Omega^{k+1}_{\mathrm{germ}}(N)
   commuting with the quotient projection and satisfying germD ∘ germD = 0.
4. Non-degeneracy: there exists a concrete witness (T, D, N) with both a nonzero relative 0-form
   and a global 0-form not vanishing near N.
-/
theorem main :
    (∀ (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop) (k : Nat),
      VanishesNearNbhd T D N k (D.zero k) ∧
      (∀ ω₁ ω₂, VanishesNearNbhd T D N k ω₁ → VanishesNearNbhd T D N k ω₂ →
        VanishesNearNbhd T D N k (D.add k ω₁ ω₂)) ∧
      (∀ ω, VanishesNearNbhd T D N k ω → VanishesNearNbhd T D N k (D.neg k ω)) ∧
      (∀ ω, VanishesNearNbhd T D N k ω → VanishesNearNbhd T D N (k + 1) (D.d k ω)) ∧
      (∃ (relD : ∀ m, RelForm T D N m → RelForm T D N (m + 1)),
        (∀ m (x : RelForm T D N m), (relD m x).1 = D.d m x.1) ∧
        (∀ m (x : RelForm T D N m), (relD (m + 1) (relD m x)).1 = D.zero (m + 2))) ∧
      IsShortExact (Subtype.val : RelForm T D N k → D.Form k)
        (Quot.mk (GermRel T D N k)) (D.zero k) ∧
      (∃ (germD : ∀ m, GermForm T D N m → GermForm T D N (m + 1)),
        (∀ m (ω : D.Form m),
          germD m (Quot.mk (GermRel T D N m) ω) = Quot.mk (GermRel T D N (m + 1)) (D.d m ω)) ∧
        (∀ m (z : GermForm T D N m),
          germD (m + 1) (germD m z) = Quot.mk (GermRel T D N (m + 2)) (D.zero (m + 2))))) ∧
    (∃ (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop),
      (∃ ω : RelForm T D N 0, ω.1 ≠ D.zero 0) ∧
      (∃ ω : D.Form 0, ¬ VanishesNearNbhd T D N 0 ω)) := by
  sorry

end OMA.S_mo_476353
