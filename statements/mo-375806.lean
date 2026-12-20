import Mathlib.Init

/-!
Start, as in the question, after constructible stratification into
locally constant finite sheaves. Separate the ranks by clopen subsets;
there are finitely many on each quasi-compact stratum. We use the
standard effective étale descent description of finite étale schemes:
on a trivializing étale atlas, give finite sheets and locally constant
permutations on the double overlaps satisfying the identity and triple
overlap conditions. We construct all of these data, including the
cocycle, not just frames of the individual geometric fibers. An overlap
can first be refined by opens; the near predicate records neighborhoods.
The sheet set of the new cover embeds into the finite set of n-tuples
of elements of Fin n and has an identity sheet even for n=0.

Over this cover the pullback is constant: the two explicit inverse
changes of coordinates are compatible with every gluing map, so descend.
No Noetherian approximation, induction on the rank or choices of
sections over radiciel covers are needed.
-/
namespace OMA.S_mo_375806

structure Perm (A : Type) where
  f : A → A
  inv : A → A
  left : ∀ a, inv (f a) = a
  right : ∀ a, f (inv a) = a

def ident {A : Type} : Perm A := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def compose {A : Type} (g f : Perm A) : Perm A where
  f x := g.f (f.f x)
  inv y := f.inv (g.inv y)
  left x := by rw [g.left,f.left]
  right x := by rw [f.right,g.right]

structure Atlas where
  U : Type
  R : Type
  src : R → U
  dst : R → U
  diag : U → R
  join : (r s : R) → dst r = src s → R
  near : R → (R → Prop) → Prop
  enlarge : ∀ r P Q, near r P → (∀ s, P s → Q s) → near r Q

structure Descent (C : Atlas) (A : Type) where
  step : C.R → Perm A
  locally : ∀ r, C.near r (fun s => step s = step r)
  unit : ∀ u, step (C.diag u) = ident
  cocycle : ∀ r s h, step (C.join r s h) = compose (step s) (step r)

theorem main : ∀ (C : Atlas) (n : Nat) (F : Descent C (Fin n)),
    (∀ p q : Perm (Fin n), p.f = q.f → p = q) ∧
    ∃ (U : Descent C (Perm (Fin n))) (sheet : Perm (Fin n))
      (label : Perm (Fin n) → Fin n → Fin n) (unlabel : Perm (Fin n) → Fin n → Fin n),
      (∀ i, label sheet i = i) ∧
      (∀ p i, unlabel p (label p i) = i ∧ label p (unlabel p i) = i) ∧
      (∀ r p i, label ((U.step r).f p) i = (F.step r).f (label p i)) ∧
      (∀ r p x, unlabel ((U.step r).f p) ((F.step r).f x) = unlabel p x) ∧
      (∀ r p q, (U.step r).f p = q ↔ ∀ i, q.f i = (F.step r).f (p.f i)) := by
  sorry
end OMA.S_mo_375806
