import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Abel

/-!
MO 315406. Homological Lyndon-Hochschild-Serre in the double bar model.
All degrees are stored in one direct sum. A word with p pushes has p+1 vertices.
A node over B represents the homogeneous bar simplex with a coefficient in B.
-/
namespace OMA.S_mo_315406
noncomputable section
open scoped TensorProduct
variable {A B C : Type}

abbrev Chains (A : Type) := A →₀ ℤ
def gen (x : A) : Chains A := Finsupp.single x 1
def lin [AddCommGroup B] (f : A → B) : Chains A →+ B :=
  Finsupp.liftAddHom fun x => zmultiplesHom B (f x)

def send (f : A → B) : Chains A →+ Chains B := lin (fun x => gen (f x))

inductive Word (A B : Type)
  | pt (a : A) (b : B)
  | push (a : A) (t : Word A B)

open Word

def col : Word A B → ℕ
  | pt _ _ => 0
  | push _ t => col t + 1

def lastB : Word A B → B
  | pt _ b => b
  | push _ t => lastB t

def relabel (f : A → A) (g : B → B) : Word A B → Word A B
  | pt a b => pt (f a) (g b)
  | push a t => push (f a) (relabel f g t)

def inc (a : A) : Chains B →+ Chains (Word A B) := send (pt a)
def cone (a : A) : Chains (Word A B) →+ Chains (Word A B) := send (push a)
def dropV : Chains (Word A B) →+ Chains B :=
  lin fun t => match t with
    | pt _ b => gen b
    | push _ _ => 0

/-- Deleting the first vertex, then the remaining vertices with opposite signs.
The correction removes the empty simplex from the unaugmented bar complex. -/
def face (d : Chains B →+ Chains B) : Word A B → Chains (Word A B)
  | pt a b => inc a (d (gen b))
  | push a t => gen t - cone a (face d t) - inc a (dropV (gen t))

def total (d : Chains B →+ Chains B) : Chains (Word A B) →+ Chains (Word A B) :=
  lin (face d)

abbrev Basis (Q G : Type) := Word Q (Word G Unit)
def barD (G : Type) : Chains (Word G Unit) →+ Chains (Word G Unit) := total 0
def doubleD (Q G : Type) : Chains (Basis Q G) →+ Chains (Basis Q G) := total (barD G)
def front : Word A B → Word A Unit
  | pt a _ => pt a ()
  | push a t => push a (front t)

def pairWord (b : B) : Word A Unit → Word A B
  | pt a _ => pt a b
  | push a t => push a (pairWord b t)

/-- Independent tensor-product differential, horizontal first, with
the sign of the horizontal degree on the vertical boundary. -/
def tensorBar (Q G : Type) : Chains (Basis Q G) →+ Chains (Basis Q G) :=
  lin fun x => send (pairWord (lastB x)) (barD Q (gen (front x))) +
    ((-1 : ℤ) ^ col x) • send (fun b => pairWord b (front x)) (barD G (gen (lastB x)))


def spanZ (P : A → Prop) : AddSubgroup (Chains A) :=
  AddSubgroup.closure {z | ∃ x, P x ∧ z = gen x}

def degree (x : Basis A B) := col x + col (lastB x)
def piece (Q G : Type) (n k : ℕ) : AddSubgroup (Chains (Basis Q G)) :=
  spanZ fun x => degree x = n ∧ col x ≤ k

variable {K G Q : Type} [Group K] [Group G] [Group Q]
def translate (π : G →* Q) (g : G) : Basis Q G → Basis Q G :=
  relabel (π g * ·) (relabel (g * ·) id)
def act (π : G →* Q) (g : G) := send (translate π g)
def aug (Q G : Type) : Chains (Basis Q G) →+ ℤ :=
  (lin (fun _ : Unit => (1 : ℤ))).comp (dropV.comp dropV)

/-- The basis is a free G-set. Its integer span therefore gives a free
group-ring module. All grading and filtration data are on the basis. -/
def Resolution (π : G →* Q) (D : Chains (Basis Q G) →+ Chains (Basis Q G))
    (ε : Chains (Basis Q G) →+ ℤ) (F : ℕ → ℕ → AddSubgroup (Chains (Basis Q G))) : Prop :=
  (∀ x, translate π 1 x = x) ∧
  (∀ g h x, translate π (g*h) x = translate π g (translate π h x)) ∧
  (∀ g x, translate π g x = x → g = 1) ∧
  (∀ n k, F n k = piece Q G n k) ∧
  (∀ n k l, k ≤ l → F n k ≤ F n l) ∧
  (∀ n k, n ≤ k → F n k = spanZ (fun x => degree x = n)) ∧
  (∀ n k g z, z ∈ F n k → act π g z ∈ F n k) ∧
  (∀ n k, ∃ P : Chains (Basis Q G) →+ Chains (Basis Q G),
    (∀ g z, P (act π g z) = act π g (P z)) ∧
    (∀ z, P z ∈ F n k) ∧ (∀ z ∈ F n k, P z = z)) ∧
  (∀ z, D (D z) = 0) ∧
  (∀ g z, D (act π g z) = act π g (D z)) ∧
  (∀ n k z, z ∈ F (n+1) k → D z ∈ F n k) ∧
  (∀ z ∈ F 0 0, D z = 0) ∧
  (∀ g z, ε (act π g z) = ε z) ∧
  (∀ a, ∃ z ∈ F 0 0, ε z = a) ∧
  (∀ z, ε (D z) = 0) ∧
  (∀ n z, z ∈ F n n → D z = 0 → (n = 0 → ε z = 0) →
    ∃ y ∈ F (n+1) (n+1), D y = z)

/-- Left modules, with the action written as additive endomorphisms. -/
structure Coeff (G : Type) [Group G] where
  M : Type
  group : AddCommGroup M
  rho : G → M →+ M
  one : ∀ m, rho 1 m = m
  mul : ∀ g h m, rho (g*h) m = rho g (rho h m)

instance (V : Coeff G) : AddCommGroup V.M := V.group

variable (V : Coeff G)
abbrev Raw (Q : Type) (V : Coeff G) := Chains (Basis Q G) ⊗[ℤ] V.M

def extendT {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    (X ⊗[ℤ] V.M) →+ (Y ⊗[ℤ] V.M) :=
  (TensorProduct.map f.toIntLinearMap (LinearMap.id : V.M →ₗ[ℤ] V.M)).toAddMonoidHom

def balance {X : Type} [AddCommGroup X] (a : G → X →+ X) (g : G) (x : X) (m : V.M) :
    X ⊗[ℤ] V.M := a g x ⊗ₜ[ℤ] V.rho g m - x ⊗ₜ[ℤ] m

def relations {X : Type} [AddCommGroup X] (a : G → X →+ X) : AddSubgroup (X ⊗[ℤ] V.M) :=
  AddSubgroup.closure {z | ∃ g x m, z = balance V a g x m}

/-- Relations for the homological LHS double complex
B(Q) tensor over Q with (B(G) tensor over K with M).
First impose the K relations on the inner two factors. Then impose
the diagonal Q relations using arbitrary lifts of elements of Q. -/
def twoStage (ι : K →* G) (_π : G →* Q) (s : Q → G) : AddSubgroup (Raw Q V) :=
  AddSubgroup.closure {z | ∃ k x m, z =
    send (relabel id (relabel (ι k * ·) id)) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m} ⊔
  AddSubgroup.closure {z | ∃ q x m, z =
    send (relabel (q * ·) (relabel (s q * ·) id)) x ⊗ₜ[ℤ] V.rho (s q) m - x ⊗ₜ[ℤ] m}

def cutAct (π : G →* Q) (U : AddSubgroup (Chains (Basis Q G)))
    (h : ∀ g z, z ∈ U → act π g z ∈ U) (g : G) : U →+ U :=
  ((act π g).comp U.subtype).codRestrict U fun z => h g z z.property

/-- Injectivity of the induced inclusion after tensoring over the group ring,
expressed by the inverse image of the balancing subgroup. -/
def FaithfulCut (π : G →* Q) (U : AddSubgroup (Chains (Basis Q G)))
    (h : ∀ g z, z ∈ U → act π g z ∈ U) : Prop :=
  (relations V (act π)).comap (extendT V U.subtype) = relations V (cutAct π U h)

/-- A filtered complex presented on an ambient direct sum. The actual group is
the quotient by rel. The filtration is stored by its full preimage. -/
structure Model (X : Type) [AddCommGroup X] where
  rel : AddSubgroup X
  diff : X →+ X
  filt : ℕ → ℤ → AddSubgroup X

def induced (D : Chains (Basis Q G) →+ Chains (Basis Q G))
    (F : ℕ → ℕ → AddSubgroup (Chains (Basis Q G))) (N : AddSubgroup (Raw Q V)) :
    Model (Raw Q V) where
  rel := N
  diff := extendT V D
  filt n k := if k < 0 then N else N ⊔ (extendT V (F n k.toNat).subtype).range

/-- Independent column description by the generators in bidegree (i,n-i), i ≤ k. -/
def lhsModel (ι : K →* G) (π : G →* Q) (s : Q → G) : Model (Raw Q V) where
  rel := twoStage V ι π s
  diff := extendT V (tensorBar Q G)
  filt n k := twoStage V ι π s ⊔ AddSubgroup.closure
    {z | ∃ (x : Basis Q G) (m : V.M), degree x = n ∧ (col x : ℤ) ≤ k ∧ z = gen x ⊗ₜ[ℤ] m}

variable {X : Type} [AddCommGroup X]
def Model.cy (T : Model X) (n : ℕ) (k r : ℤ) :=
  T.filt n k ⊓ (T.filt (n-1) (k-r)).comap T.diff

/-- Numerator and denominator of the filtered homological spectral sequence
at total degree n and column k for r ≥ 1. Both contain the relations. -/
def Model.terms (T : Model X) (n : ℕ) (k r : ℤ) : AddSubgroup X × AddSubgroup X :=
  (T.cy n k r, T.cy n (k-1) (r-1) ⊔
    (T.filt n k ⊓ (T.rel ⊔ (T.filt (n+1) (k+r-1)).map T.diff)))

def Model.page (T : Model X) (n : ℕ) (k r : ℤ) : Type :=
  (T.terms n k r).1 ⧸ ((T.terms n k r).2.comap (T.terms n k r).1.subtype)

/-- Associated graded homology in cycle representatives. -/
def Model.graded (T : Model X) (n : ℕ) (k : ℤ) : AddSubgroup X × AddSubgroup X :=
  (T.filt n k ⊓ T.rel.comap T.diff, (T.filt n (k-1) ⊓ T.rel.comap T.diff) ⊔
    (T.filt n k ⊓ (T.rel ⊔ (T.filt (n+1) (n+1)).map T.diff)))

/-- In the two-stage bar model the column differential computes inner
K-homology. On these classes the differential to the next lower column
is the outer Q-bar differential. Use total representatives throughout.
A class is an outer cycle iff its differential is a vertical boundary
in column k-1, i.e. is in the lower columns plus d of column k-1. -/
def Model.outerCycles (T : Model X) (n : ℕ) (k : ℤ) :=
  T.cy n k 1 ⊓ (T.filt (n-1) (k-2) ⊔ (T.filt n (k-1)).map T.diff).comap T.diff

/-- Lower columns are discarded. Boundaries are differentials of vertical
cycles in column k+1, including vertical boundaries from column k. -/
def Model.outerBoundaries (T : Model X) (n : ℕ) (k : ℤ) :=
  T.filt n (k-1) ⊔ (T.cy (n+1) (k+1) 1).map T.diff

def Model.iterated (T : Model X) (n : ℕ) (k : ℤ) : Type :=
  T.outerCycles n k ⧸ ((T.outerBoundaries n k).comap (T.outerCycles n k).subtype)

instance (T : Model X) (n : ℕ) (k r : ℤ) : AddCommGroup (T.page n k r) := by
  unfold Model.page
  infer_instance
instance (T : Model X) (n : ℕ) (k : ℤ) : AddCommGroup (T.iterated n k) := by
  unfold Model.iterated
  infer_instance

def Model.Valid (T : Model X) : Prop :=
  (∀ x, T.diff (T.diff x) = 0) ∧
  (∀ x ∈ T.rel, T.diff x ∈ T.rel) ∧
  (∀ n k, T.rel ≤ T.filt n k) ∧
  (∀ n k l, k ≤ l → T.filt n k ≤ T.filt n l) ∧
  (∀ n k x, x ∈ T.filt n k → T.diff x ∈ T.filt (n-1) k) ∧
  (∀ k x, x ∈ T.filt 0 k → T.diff x ∈ T.rel)

/-- The homogeneous bar complex on G restricted to a subgroup K.
The augmentation is dropV to the free rank-one group on Unit. -/
def Restricted (ι : K →* G) : Prop :=
  (∀ k (x : Word G Unit), relabel (ι k * ·) id x = x → k = 1) ∧
  (∀ k x, barD G (send (relabel (ι k * ·) id) x) =
    send (relabel (ι k * ·) id) (barD G x)) ∧
  (∀ x, barD G (barD G x) = 0) ∧
  (∀ x, barD G (gen x) ∈ spanZ (fun y => col y + 1 = col x)) ∧
  (∀ x : Chains (Word G Unit), dropV (barD G x) = 0) ∧
  (∀ z : Chains Unit, ∃ y : Chains (Word G Unit), y ∈ spanZ (fun t => col t = 0) ∧ dropV y = z) ∧
  (∀ n (x : Chains (Word G Unit)), x ∈ spanZ (fun t => col t = n) →
    barD G x = 0 → (n = 0 → dropV x = 0) →
    ∃ y ∈ spanZ (fun t => col t = n+1), barD G y = x)

/-- A chain complex presented on an ambient group: the degree-q chains are
`deg q`, the actual complex is the quotient by `rel`, and `d` is the differential. -/
structure Pres (X : Type) [AddCommGroup X] where
  deg : ℕ → AddSubgroup X
  rel : AddSubgroup X
  d : X →+ X

/-- Cycles in degree q, by representatives: boundary lies in the relations. -/
def Pres.cycles (P : Pres X) (q : ℕ) : AddSubgroup X := P.deg q ⊓ P.rel.comap P.d

/-- Boundaries in degree q, by representatives: relations plus images of degree q+1. -/
def Pres.bounds (P : Pres X) (q : ℕ) : AddSubgroup X :=
  P.deg q ⊓ (P.rel ⊔ (P.deg (q+1)).map P.d)

/-- The q-th homology of the presented complex. -/
abbrev Pres.H (P : Pres X) (q : ℕ) : Type :=
  P.cycles q ⧸ (P.bounds q).comap (P.cycles q).subtype

/-- The complex computing H_q(K; M): the homogeneous bar complex of G, which is a free
K-resolution of the integers by `Restricted`, tensored over K with M (diagonal coinvariants). -/
def innerPres (ι : K →* G) : Pres (Chains (Word G Unit) ⊗[ℤ] V.M) where
  deg q := AddSubgroup.closure
    {z | ∃ (b : Word G Unit) (m : V.M), col b = q ∧ z = gen b ⊗ₜ[ℤ] m}
  rel := AddSubgroup.closure {z | ∃ (k : K) (x : Chains (Word G Unit)) (m : V.M),
    z = send (relabel (ι k * ·) id) x ⊗ₜ[ℤ] V.rho (ι k) m - x ⊗ₜ[ℤ] m}
  d := extendT V (barD G)

/-- The complex computing H_p(Q; W): the homogeneous bar complex of Q tensored over Q
with W (diagonal coinvariants). -/
def outerPres (W : Coeff Q) : Pres (Chains (Word Q Unit) ⊗[ℤ] W.M) where
  deg p := AddSubgroup.closure
    {z | ∃ (u : Word Q Unit) (w : W.M), col u = p ∧ z = gen u ⊗ₜ[ℤ] w}
  rel := relations W (fun a => send (relabel (a * ·) id))
  d := extendT W (barD Q)

/-- An element g of G acts diagonally on the inner chains. -/
def innerAct (g : G) : Chains (Word G Unit) ⊗[ℤ] V.M →+ Chains (Word G Unit) ⊗[ℤ] V.M :=
  (TensorProduct.map (send (relabel (g * ·) id)).toIntLinearMap
    (V.rho g).toIntLinearMap).toAddMonoidHom

/-- `W` is H_q(K; M) as a Q-module: `e` identifies the groups, and a in Q acts
through the lift s a, diagonally on representing cycles. -/
def InnerModule (ι : K →* G) (s : Q → G) (q : ℕ) (W : Coeff Q)
    (e : W.M ≃+ (innerPres V ι).H q) : Prop :=
  ∀ (a : Q) (z : (innerPres V ι).cycles q), ∃ z' : (innerPres V ι).cycles q,
    z'.val = innerAct V (s a) z.val ∧
    e (W.rho a (e.symm (QuotientAddGroup.mk z))) = QuotientAddGroup.mk z'

/-- A single explicit filtered free resolution works for all modules.
The target is the entire two-stage homological LHS filtered complex, for
every choice of lifts. Its second page is given in iterated bar coordinates,
and also as H_p(Q; H_q(K; M)), both homologies computed by bar complexes
independently of the filtration. Its stable terms are the associated graded
of the abutment. -/
theorem main :
    ∀ (K G Q : Type) [Group K] [Group G] [Group Q]
      (ι : K →* G) (π : G →* Q), Function.Injective ι → Function.Surjective π →
      (∀ g, π g = 1 ↔ ∃ k, ι k = g) →
      Restricted ι ∧
      ∃ (D : Chains (Basis Q G) →+ Chains (Basis Q G))
        (ε : Chains (Basis Q G) →+ ℤ) (F : ℕ → ℕ → AddSubgroup (Chains (Basis Q G))),
        Resolution π D ε F ∧
        ∃ h : ∀ n k g z, z ∈ F n k → act π g z ∈ F n k,
          ∀ V : Coeff G,
            let T := induced V D F (relations V (act π))
            (∀ n k, FaithfulCut V π (F n k) (h n k)) ∧
            T.Valid ∧
            (∃ s : Q → G, ∀ q, π (s q) = q) ∧
            (∀ s : Q → G, (∀ q, π (s q) = q) →
              T = lhsModel V ι π s ∧
              (∀ p q : ℕ, Nonempty (T.page (p+q) p 2 ≃+ (lhsModel V ι π s).iterated (p+q) p)) ∧
              ∀ q : ℕ, ∃ (W : Coeff Q) (e : W.M ≃+ (innerPres V ι).H q),
                InnerModule V ι s q W e ∧
                ∀ p : ℕ, Nonempty (T.page (p+q) p 2 ≃+ (outerPres W).H p)) ∧
            (∀ (n : ℕ) (k r : ℤ), k < 0 ∨ (n : ℤ) < k → ∀ x : T.page n k r, x = 0) ∧
            (∀ (n : ℕ) (k r : ℤ), k < r → (n : ℤ)+1 ≤ k+r-1 →
              T.terms n k r = T.graded n k) := by
  sorry

end
end OMA.S_mo_315406
