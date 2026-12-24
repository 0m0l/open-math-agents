import Mathlib

/-!
# A determinant character detecting Kreweras webs

Source: https://mathoverflow.net/questions/361646 (Martin Rubey)
Background: Kuperberg's rank two spiders, and Hopkins and Rubey,
Promotion of Kreweras words, arXiv:2005.14031. The sufficiency direction
is related to the all-positive signing in Kasteleyn's dimer method.
Credit: @asieke

Use the standard basis of the defining representation of SL₃ and its dual.
A nonzero state in the contraction of the alternating volume tensors at
the trivalent vertices assigns three distinct indices to the three edges
there. Single out index zero. Its edges give a transport of lines from
black to white. Compare two states having the same zero-index boundary
ports by going forward along one transport and back along the other.
Fix unused black boundary ports. The resulting permutation moves whole
copies of the defining representation in the direct sum indexed by
black vertices. The criterion is triviality of the determinant character
on all these relative transports. It detects the webs in question without
looking at faces in the test itself.

Use a combinatorial disk drawing, allowing either boundary color. Edges
are oriented from black to white and the two sides are called plus and
minus. Turns at an internal vertex preserve incidence and carry plus to
minus. Each component reaches the rim, the dual is connected, and the
faces meeting the rim are connected using just boundary edges. Use Euler's
count after identifying boundary vertices. At an internal face the walk
from each plus edge around its white endpoint to the next minus edge
induces a cycle on black corners. An internal face has twice as many
sides as black corners. The lower bound three is non-ellipticity. These
standard disk conditions, including the rotation of each inner face, are
all the embedding data needed here.
-/

namespace OMA.S_mo_361646
open Finset Equiv Matrix
open scoped Classical Kronecker
noncomputable section

structure Web (E B W F : Type) where
  black : E → B
  white : E → W
  rim : Finset (B ⊕ W)
  plus : E → F
  minus : E → F
  frame : Finset F
  anchor : F
  turn : B ⊕ W → Perm E
  cycle : F → Perm B

variable {E B W F : Type} (G : Web E B W F)

def touch (v : B ⊕ W) (e : E) :=
  Sum.inl (G.black e) = v ∨ Sum.inr (G.white e) = v

def boundary (e : E) :=
  Sum.inl (G.black e) ∈ G.rim ∨ Sum.inr (G.white e) ∈ G.rim

variable [Fintype E] [Fintype B] [Fintype W] [Fintype F]

structure Disk : Prop where
  valence : ∀ v, (univ.filter (touch G v)).card = if v ∈ G.rim then 1 else 3
  rotation : ∀ v ∉ G.rim, ∀ e,
    (touch G v (G.turn v e) ↔ touch G v e) ∧
    (touch G v e → G.minus (G.turn v e) = G.plus e)
  components : ∀ S : Finset (B ⊕ W), S.Nonempty →
    (∀ e, Sum.inl (G.black e) ∈ S ↔ Sum.inr (G.white e) ∈ S) →
    ∃ v ∈ S, v ∈ G.rim
  dual : ∀ S : Finset F, S.Nonempty → S ≠ univ →
    ∃ e, (G.minus e ∈ S ∧ G.plus e ∉ S) ∨ (G.plus e ∈ S ∧ G.minus e ∉ S)
  euler : Fintype.card (B ⊕ W) + Fintype.card F =
    Fintype.card E + 1 + G.rim.card
  start : G.anchor ∈ G.frame
  ends : ∀ e, boundary G e → G.plus e ∈ G.frame ∧ G.minus e ∈ G.frame
  sectors : ∀ S : Finset F, G.anchor ∈ S →
    (∀ e, boundary G e → (G.minus e ∈ S ↔ G.plus e ∈ S)) → G.frame ⊆ S
  circuit : ∀ f ∉ G.frame, (G.cycle f).IsCycle ∧ 3 ≤ (G.cycle f).support.card
  corners : ∀ f ∉ G.frame, ∀ b, G.cycle f b ≠ b ↔ ∃ e, G.plus e = f ∧ G.black e = b
  next : ∀ f ∉ G.frame, ∀ e, G.plus e = f →
    ∃ e', G.minus e' = f ∧ G.black e' = G.cycle f (G.black e) ∧ G.white e' = G.white e

def Kreweras := ∀ f ∉ G.frame, ¬ 4 ∣ 2 * (G.cycle f).support.card

def mark (c : E → ZMod 3) (i : ZMod 3) (e : E) : ℤ := if c e = i then 1 else 0

def State (c : E → ZMod 3) :=
  ∀ v ∉ G.rim, ∀ i, ∑ e ∈ univ.filter (touch G v), mark c i e = 1

def link (x : E → ℤ) (b : B) (w : W) :=
  ∃ e, x e = 1 ∧ G.black e = b ∧ G.white e = w

def Transport (x y : E → ℤ) (p : Perm B) :=
  (∀ b w, link G x b w ↔ link G y (p b) w) ∧
  ∀ b, (∀ w, ¬ link G x b w) → p b = b

def slots (p : Perm B) : Matrix (B × Fin 3) (B × Fin 3) ℂ :=
  p.permMatrix ℂ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)

def action (B : Type) (g : SpecialLinearGroup (Fin 3) ℂ) :
    Matrix (B × Fin 3) (B × Fin 3) ℂ :=
  (1 : Matrix B B ℂ) ⊗ₖ g.val

theorem main :
    ∀ {E B W F : Type} [Fintype E] [Fintype B] [Fintype W] [Fintype F]
      (G : Web E B W F), Disk G →
      (∃ c, State G c) ∧
      (∀ (p : Perm B) (g : SpecialLinearGroup (Fin 3) ℂ),
          Commute (slots p) (action B g)) ∧
      (∀ c d, State G c → State G d →
        (∀ e, boundary G e → mark c 0 e = mark d 0 e) →
        ∃! p, Transport G (mark c 0) (mark d 0) p) ∧
      (Kreweras G ↔
        ∀ c d, State G c → State G d →
          (∀ e, boundary G e → mark c 0 e = mark d 0 e) →
          ∀ p, Transport G (mark c 0) (mark d 0) p → (slots p).det = 1) := by
  sorry

end
end OMA.S_mo_361646
