import Mathlib

/-!
# Products of cones and cones of joins

Source: https://mathoverflow.net/questions/372100

For pointed compact Hausdorff spaces the reduced analogue uses the smash
product. The reduced join is modeled by the top and right edges of the
square. Its pointed pushout property identifies the edge maps and
determines the canonical map into the smash of the cones.

The homeomorphism
sends a point of radius `r` with edge coordinates `(s,t)` to the point
with square coordinates `(r*s,r*t)`. In particular, at radius one it
extends the canonical map of the reduced join into the smash of the cones.

For a singleton second factor, the Cartesian pushout is the first
reduced cone itself. The double reduced cone of a discrete three-point
space differs from its reduced cone, which embeds in a line. The ordinary
cone on the same discrete space also fails to embed in a line, disproving
the proposed comparison for finite CW complexes.
-/

namespace OMA.S_mo_372100

open Set Topology
open scoped unitInterval

/-- Collapse one subset to a point. -/
def collapseRel {X : Type*} (s : Set X) : Setoid X where
  r x y := x = y ∨ x ∈ s ∧ y ∈ s
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (rfl | ⟨hx, hy⟩) h
      · exact h
      · rcases h with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩

abbrev Collapse {X : Type*} (s : Set X) := Quotient (collapseRel s)

def mk {X : Type*} (s : Set X) (x : X) : Collapse s := Quotient.mk (collapseRel s) x

def coneBad {A : Type*} (a : A) : Set (A × I) :=
  {p | p.1 = a ∨ p.2 = 0}

abbrev Cone {A : Type*} (a : A) := Collapse (coneBad a)

def coneMk {A : Type*} (a x : A) (r : I) : Cone a := mk _ (x, r)

def conePt {A : Type*} (a : A) : Cone a := coneMk a a 0

def smashBad {A B : Type*} (a : A) (b : B) : Set (A × B) :=
  {p | p.1 = a ∨ p.2 = b}

abbrev Smash {A B : Type*} (a : A) (b : B) := Collapse (smashBad a b)

def smashMk {A B : Type*} (a : A) (b : B) (x : A) (y : B) : Smash a b :=
  mk _ (x, y)

def rimSet : Set (I × I) := {p | p.1 = 1 ∨ p.2 = 1}

abbrev Rim := ↑rimSet

def rimTop : Rim := ⟨(1, 1), Or.inl rfl⟩

def topEdge (s : I) : Rim := ⟨(s, 1), Or.inr rfl⟩

def rightEdge (t : I) : Rim := ⟨(1, t), Or.inl rfl⟩

def joinBad {A B : Type*} (a : A) (b : B) : Set ((A × B) × Rim) :=
  {p | p.1.1 = a ∨ p.1.2 = b ∨ p.2.val.1 = 0 ∨ p.2.val.2 = 0}

abbrev Join {A B : Type*} (a : A) (b : B) := Collapse (joinBad a b)

def joinMk {A B : Type*} (a : A) (b : B) (x : A) (y : B) (p : Rim) :
    Join a b := mk _ ((x, y), p)

def joinPt {A B : Type*} (a : A) (b : B) : Join a b := joinMk a b a b rimTop

/-- The ordinary cone collapses only the end at radius zero. -/
def ordinaryBad {A : Type*} : Set (A × I) := {p | p.2 = 0}

abbrev OrdinaryCone (A : Type*) := Collapse (ordinaryBad (A := A))

/-- Apply two pointed maps before taking the smash quotient. -/
def smashMap {A B C D : Type*} {a : A} {b : B} {c : C} {d : D}
    (f : A → C) (g : B → D) (hf : f a = c) (hg : g b = d) :
    Smash a b → Smash c d :=
  Quotient.lift (fun p : A × B => smashMk c d (f p.1) (g p.2)) (by
    intro p q h
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · apply Quotient.sound
      right
      refine ⟨?_, ?_⟩
      · rcases hp with h | h
        · exact Or.inl ((congrArg f h).trans hf)
        · exact Or.inr ((congrArg g h).trans hg)
      · rcases hq with h | h
        · exact Or.inl ((congrArg f h).trans hf)
        · exact Or.inr ((congrArg g h).trans hg))

def smashPt {A B : Type*} (a : A) (b : B) : Smash a b := smashMk a b a b

def coneIn {A : Type*} (a : A) (x : A) : Cone a := coneMk a x 1

def intoLeft {A B : Type*} (a : A) (b : B) :
    Smash a b → Smash (conePt a) b :=
  smashMap (coneIn a) id (Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) rfl

def intoRight {A B : Type*} (a : A) (b : B) :
    Smash a b → Smash a (conePt b) :=
  smashMap id (coneIn b) rfl (Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))

def leftToSmash {A B : Type*} (a : A) (b : B) :
    Smash (conePt a) b → Smash (conePt a) (conePt b) :=
  smashMap id (coneIn b) rfl (Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))

def rightToSmash {A B : Type*} (a : A) (b : B) :
    Smash a (conePt b) → Smash (conePt a) (conePt b) :=
  smashMap (coneIn a) id (Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) rfl

/-- The universal property in the category of pointed topological spaces. -/
structure IsPointedPushout {S L R J : Type}
    [TopologicalSpace S] [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace J]
    (s : S) (l : L) (r : R) (j : J)
    (f : S → L) (g : S → R) (i : L → J) (k : R → J) : Prop where
  continuous_f : Continuous f
  continuous_g : Continuous g
  continuous_i : Continuous i
  continuous_k : Continuous k
  pointed_f : f s = l
  pointed_g : g s = r
  pointed_i : i l = j
  pointed_k : k r = j
  commutes : ∀ x, i (f x) = k (g x)
  universal :
    ∀ {W : Type} [TopologicalSpace W] (w : W) (u : L → W) (v : R → W),
      Continuous u → Continuous v → u l = w → v r = w →
      (∀ x, u (f x) = v (g x)) →
      ∃! h : J → W, Continuous h ∧ h j = w ∧
        (∀ x, h (i x) = u x) ∧ (∀ y, h (k y) = v y)

/-- The reduced pushout and the radial extension of its canonical map. -/
def ReducedConeJoin {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) : Prop :=
  ∃ (i : Smash (conePt a) b → Join a b)
    (k : Smash a (conePt b) → Join a b)
    (j : Join a b → Smash (conePt a) (conePt b))
    (h : Cone (joinPt a b) ≃ₜ Smash (conePt a) (conePt b)),
    IsPointedPushout (smashPt a b) (smashPt (conePt a) b) (smashPt a (conePt b))
      (joinPt a b) (intoLeft a b) (intoRight a b) i k ∧
    (∀ (x : A) (y : B) (s : I),
      i (smashMk (conePt a) b (coneMk a x s) y) = joinMk a b x y (topEdge s)) ∧
    (∀ (x : A) (y : B) (t : I),
      k (smashMk a (conePt b) x (coneMk b y t)) = joinMk a b x y (rightEdge t)) ∧
    IsEmbedding j ∧
    j (joinPt a b) = smashPt (conePt a) (conePt b) ∧
    (∀ x, j (i x) = leftToSmash a b x) ∧
    (∀ y, j (k y) = rightToSmash a b y) ∧
    (∀ z, h (coneIn (joinPt a b) z) = j z) ∧
    h (conePt (joinPt a b)) = smashPt (conePt a) (conePt b) ∧
    ∀ (x : A) (y : B) (p : Rim) (r : I),
      h (coneMk (joinPt a b) (joinMk a b x y p) r) =
        smashMk (conePt a) (conePt b)
          (coneMk a x (r * p.val.1)) (coneMk b y (r * p.val.2))

/-- The Cartesian diagram with a singleton second factor. -/
def SingletonCartesianJoin {A : Type} [TopologicalSpace A] (a : A) : Prop :=
  let p : Unit := ()
  IsPointedPushout (a, p) (conePt a, p) (a, conePt p) (conePt a)
    (fun z => (coneIn a z.1, z.2)) (fun z => (z.1, coneIn p z.2))
    Prod.fst (fun z => coneIn a z.1) ∧
  Nonempty (Cone a × Cone p ≃ₜ Cone a)

theorem main :
    (∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
      (a : A) (b : B), ReducedConeJoin a b) ∧
    (∀ {A : Type} [TopologicalSpace A] (a : A), SingletonCartesianJoin a) ∧
    ¬ Nonempty (Cone (conePt (0 : Fin 3)) ≃ₜ Cone (0 : Fin 3)) ∧
    ¬ Nonempty (Cone (conePt (0 : Fin 3)) ≃ₜ (Cone (0 : Fin 3) × Cone ())) ∧
    ¬ Nonempty (OrdinaryCone (Fin 3) ≃ₜ Cone (0 : Fin 3)) := by sorry

end OMA.S_mo_372100
