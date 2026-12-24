import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
MathOverflow 20193. Use cellular chains and the monodromy of the given
finite branched cover of compact connected Riemann surfaces. Delete
the branch values (and one auxiliary point if the list is empty) and
their inverse images. The punctured base retracts onto a bouquet with
handle loops and all but one of the puncture loops. Its lifted graph
has sheets S for vertices and edges (e,s) from s to p(e)s. The cycle
condition below tests the boundary against every vertex function.
Connect sheet o to each sheet s by a path t(s) in the graph.

We give explicit integral cycle generators before filling the punctures.
They still generate after filling, since this only attaches disks, i.e.
quotients by the lifted meridian boundaries. For a meridian with cycle of length
r on the sheets, the local model z ↦ z^r makes the attaching chain the
lift of the r-fold word from one sheet in that orbit. The endpoint
identity below proves that these are cycles, and also certifies the
connector inputs by lifting words from o. No knowledge of the boundary
subgroup is needed for generators: every integral cycle is already an
exact linear combination before taking its class modulo that subgroup. The method uses based
representatives of the base generators and the actual cover. Branch
indices alone do not specify the handle permutations.

For a torus with two simple branch points take a,b,c as free generators,
with c the first meridian. Replace a,b individually by ac,bc if needed
to make their permutations trivial. These Nielsen moves preserve the
given homology basis downstairs. Use Bool for sheets, some false and
some true for the adjusted handles, none for c. Filling the first disk
kills both lifts of c taken together. The second meridian has base
chain -c by the punctured surface relation [a,b] c d = 1, unchanged
in abelianization by the moves. It too exchanges sheets, so its disk
boundary traverses both lifts of each letter, hence is the transfer
of -c. We compute the resulting integral homology explicitly and show
why there is no ordered generating family fixed by all cover automorphisms.
-/
namespace OMA.S_mo_20193

abbrev Chain (E S : Type) := E → S → ℤ

def boundary {E S : Type} [Fintype E] [Fintype S]
    (p : E → Equiv.Perm S) (z : Chain E S) (w : S → ℤ) :=
  ∑ e, ∑ s, z e s * (w s - w (p e s))

def closed {E S : Type} [Fintype E] [Fintype S]
    (p : E → Equiv.Perm S) (z : Chain E S) := ∀ w, boundary p z w = 0

def loop {E S : Type} [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (t : S → Chain E S) (e : E) (s : S) : Chain E S :=
  fun i j => (if i = e then if j = s then 1 else 0 else 0) +
    (t s i j - t (p e s) i j)

/-- Letters of a based word. True is the positive orientation. -/
abbrev Word (E : Type) := List (E × Bool)

def step {E S : Type} (p : E → Equiv.Perm S) (a : E × Bool) : Equiv.Perm S :=
  if a.2 then p a.1 else (p a.1).symm

def dest {E S : Type} (p : E → Equiv.Perm S) : Word E → S → S
  | [], s => s
  | a :: u, s => dest p u (step p a s)

def downstairs {E : Type} [DecidableEq E] : Word E → E → ℤ
  | [], _ => 0
  | a :: u, i =>
    (if i = a.1 then if a.2 then 1 else -1 else 0) + downstairs u i

/-- The oriented cellular chain of the lift from s. For a negative
letter the edge is indexed by its other endpoint. -/
def lifted {E S : Type} [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) : Word E → S → Chain E S
  | [], _, _, _ => 0
  | a :: u, s, i, j =>
    (if i = a.1 then
      if a.2 then (if j = s then 1 else 0)
      else (if p a.1 j = s then -1 else 0)
    else 0) + lifted p u (step p a s) i j

abbrev TChain := Chain (Option Bool) Bool

def mono : Option Bool → Equiv.Perm Bool
  | none => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  | some _ => Equiv.refl _

def cap (n : ℤ) : TChain
  | none, _ => n
  | some _, _ => 0

def homologous (x y : TChain) : Prop :=
  ∃ a b : ℤ, ∀ i j, x i j = y i j + a * cap 1 i j + b * cap (-1) i j

def handles (v : Bool → Bool → ℤ) : TChain
  | none, _ => 0
  | some i, j => v i j

theorem main :
    (∀ (E S : Type) [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
        (p : E → Equiv.Perm S) (o : S) (r : S → Word E),
      (∀ s, dest p (r s) o = s) →
      (∀ e s, closed p (loop p (fun j => lifted p (r j) o) e s)) ∧
      (∀ z, closed p z → ∀ i j, z i j =
        ∑ e, ∑ s, z e s * loop p (fun k => lifted p (r k) o) e s i j)) ∧
    (∀ (E S : Type) [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
        (p : E → Equiv.Perm S) (u : Word E) (s : S) (w : S → ℤ),
      boundary p (lifted p u s) w = w s - w (dest p u s)) ∧
    (∀ u : Word (Option Bool), ∀ i j,
      lifted mono u false i j + lifted mono u true i j = downstairs u i) ∧
    (∀ σ : Equiv.Perm Bool, (∀ s, σ s = s) ∨ (∀ s, mono none (σ s) = s)) ∧
    (∀ v, closed mono (handles v)) ∧
    (∀ z, closed mono z → ∃! v, homologous z (handles v)) ∧
    (∃ z, closed mono z ∧ ¬homologous z (fun i j => z i (!j))) := by
  sorry

end OMA.S_mo_20193
