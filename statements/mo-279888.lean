import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Basic

/-!
# A finite isomorphism invariant from the two membership tables
Source: https://mathoverflow.net/questions/279888/what-does-the-algebras-of-elementary-embeddings-look-like-in-this-forcing-extens
Credit: @Cameron-Lyons

This gives a classification for given pairs and cuts, without selecting
a particular implementation of Woodin's forcing. It works even for
pairs with different ordinal actions. It is not a realization claim
about arbitrary finite LD systems.

A table records which y belong to f(x) for x and y in the cut. The
empty word denotes the identity table. In a list the last application
is on the LEFT of the list, i.e. b :: w denotes the value of w applied
to generator b. To test a word at a pair, scan changes that pair once per
letter and tests ordinary membership at the end. The test uses just the
two input tables. No elementary embedding needs to be applied to
another embedding in computing it. The observer is a single finite
machine for all word lengths. Its final test is ordinary membership.

The first assertion verifies the local application formula. On actual
embeddings the displayed definition of applyAt is Laver application:
a bounded piece of the membership relation of g, after applying f, is
the membership relation of f applied to g on the image level. Choose
a level containing the tested pair. See the proof header for details.

The hypotheses on generated tables in admissible are left identity,
left distributivity, and Steel's well-foundedness. These general facts
for elementary embeddings are the external inputs. No finiteness or
normal form is assumed. Adding the identity does not enlarge these
quotients by Steel's theorem. The isomorphism sought is unmarked.

In the common-lift case all words first reset at the same length N,
a power of two fixed by the ground monogenic table and the cut.
Then the classification takes an especially simple form. At each
length below N take the partition by equality of answers to all
membership queries. Keep this list of finite partitions up to ONE
simultaneous interchange of the two letters. No cross-length tests,
multiplication tables or searches over new generators are needed.
-/

namespace OMA.S_mo_279888

open Set Function Order
open scoped Classical ZFSet

noncomputable section

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}
abbrev Point := Z × Z
abbrev Table := Point → Prop
abbrev Pairing := Bool → Table
abbrev Word := List Bool

def inside (γ : O) (p : Point) := p.1 ∈ V_ γ ∧ p.2 ∈ V_ γ

def relation (f : Z → Z) (p : Point) := p.2 ∈ f p.1

def trace (γ : O) (f : Z → Z) : Table := fun p => inside γ p ∧ relation f p

def one (γ : O) : Table := trace γ id

def probe (B : Table) (p : Point) : Point :=
  let z := ZFSet.pair p.1 p.2
  let code := ZFSet.sep (fun t => ∃ x y : Z, t = ZFSet.pair x y ∧ B (x,y))
    (V_ (succ z.rank))
  (code,z)

def applyAt (L : O) (f g : Z → Z) (x : Z) : Z :=
  ZFSet.sep (fun y => relation f (probe (relation g) (x,y))) (V_ L)

def act (γ : O) (A B : Table) : Table := fun p => inside γ p ∧ A (probe B p)

def scan (γ : O) (F : Pairing) : Word → Table
  | [] => one γ
  | i :: w => fun p => inside γ p ∧ scan γ F w (probe (F i) p)

inductive Built (γ : O) (F : Pairing) : Table → Prop where
  | root : Built γ F (one γ)
  | gen (i : Bool) : Built γ F (F i)
  | mul {x y} : Built γ F x → Built γ F y → Built γ F (act γ x y)

def family (γ : O) (F : Pairing) : Set Table := {x | Built γ F x}

def step (γ : O) (F : Pairing) (z x : Table) :=
  Built γ F x ∧ x ≠ one γ ∧ ∃ y, Built γ F y ∧ z = act γ x y

def admissible (γ : O) (F : Pairing) :=
  (∀ x, Built γ F x → act γ (one γ) x = x) ∧
  (∀ x y z, Built γ F x → Built γ F y → Built γ F z →
    act γ x (act γ y z) = act γ (act γ x y) (act γ x z)) ∧
  WellFounded (step γ F)

def isomorphic (γ : O) (F : Pairing) (δ : O) (G : Pairing) :=
  ∃ f : Table → Table, BijOn f (family γ F) (family δ G) ∧
    ∀ x y, Built γ F x → Built γ F y → f (act γ x y) = act δ (f x) (f y)

def covers (γ : O) (F H : Pairing) (n : ℕ) :=
  ∀ x, Built γ F x → ∃ w : Word, w.length ≤ n ∧ scan γ H w = x

def matchTests (γ : O) (F : Pairing) (δ : O) (H : Pairing) (n : ℕ) :=
  ∀ u v : Word, u.length ≤ n → v.length ≤ n →
    (scan γ F u = scan γ F v ↔ scan δ H u = scan δ H v)

def certificate (γ : O) (F : Pairing) (δ : O) (G : Pairing) :=
  ∃ n H, (∀ i, Built δ G (H i)) ∧ covers γ F F n ∧ covers δ G H n ∧
    matchTests γ F δ H (n+1)

def follow (d : Bool → Point → Point) : Word → Table
  | [] => fun p => p.2 ∈ p.1
  | i :: w => fun p => follow d w (d i p)

def observer (γ : O) (F : Pairing) :=
  ∃ S : Set Point, S.Finite ∧ (∀ p ∈ S, inside γ p) ∧
    ∃ d : Bool → Point → Point, (∀ i, MapsTo (d i) S S) ∧
      (∀ w, ∀ p ∈ S, scan γ F w p ↔ follow d w p) ∧
      ∀ u v, scan γ F u = scan γ F v ↔ ∀ p ∈ S, (follow d u p ↔ follow d v p)

def uniform (γ : O) (F : Pairing) (N : ℕ) :=
  0 < N ∧ ∀ w : Word, 0 < w.length → w.length ≤ N →
    (scan γ F w = one γ ↔ w.length = N)

def layers (γ : O) (F : Pairing) (δ : O) (G : Pairing) (N : ℕ) :=
  ∃ π : Equiv.Perm Bool, ∀ u v : Word, u.length = v.length → u.length < N →
    (scan γ F u = scan γ F v ↔ scan δ (G ∘ π) u = scan δ (G ∘ π) v)

theorem main :
    (∀ (L γ : O) (f g : Z → Z), IsSuccLimit γ → γ < L →
      trace γ (applyAt L f g) = act γ (trace γ f) (trace γ g)) ∧
    (∀ γ F δ G, admissible γ F → admissible δ G →
      (family γ F).Finite ∧ (∃ n, covers γ F F n) ∧
      (IsSuccLimit γ → observer γ F) ∧
      (isomorphic γ F δ G ↔ certificate γ F δ G) ∧
      ∀ N M, uniform γ F N → uniform δ G M →
        (isomorphic γ F δ G ↔ N = M ∧ layers γ F δ G N)) := by
  sorry

end

end OMA.S_mo_279888
