import Mathlib.Init
/-!
An étale van Kampen theorem valid over arbitrary fields. Let X=U∪V
with U,V,W=U∩V connected opens, based at the same geometric point
in W. Then π₁(X) is the profinite pushout of π₁(U) and π₁(V)
over π₁(W). Test against each finite group G. By the fibre functor
description of étale π₁, homomorphisms to G classify pointed étale
right G-torsors. An isomorphism of pointed torsors is unique on a
connected base (the fibre functor is faithful and the chosen point
generates the fibre). Thus a compatible pair gives a unique overlap
identification, without conjugacy choices.

Here is the descent calculation on the small étale site. For each
étale T/X, A,B,C are sections on T_U,T_V,T_W of the respective
torsors, using the identification on W. Take D, their fibre product.
Restriction and G-action are componentwise. For *any* étale covering
of T, a matching family in D is a pair of matching families agreeing
on the overlap. The first assertion proves the sheaf axiom using
only the two sheaf bijections (a,b) and separatedness (c) on W.
For T over U the B-to-C restriction is an isomorphism, and conversely
over V. The next assertions compute these local isomorphisms, proving
that D is locally the given finite locally constant torsor, hence
representable finite étale. Gluing is canonical: any global sheaf
giving these restrictions has exactly the same sections by its sheaf
axiom on T_U,T_V. Finally, the framed isomorphism on W is tested by
equivariance of the identity on the regular G-set, which we prove
equals literal agreement of the homomorphisms. This gives the
pushout universal property with finite targets, hence profinite ones
by inverse limits.
-/
namespace OMA.S_mo_317248
def Bij {A B : Type} (f : A → B) :=
  ∀ y, ∃ x, f x = y ∧ ∀ x', f x' = y → x' = x

def D {A B C : Type} (u : A → C) (v : B → C) :=
  {p : A × B // u p.1 = v p.2}

def restrict {A B C L M N : Type} (u : A → C) (v : B → C)
    (s : L → N) (t : M → N) (a : A → L) (b : B → M) (c : C → N)
    (hu : ∀ x, s (a x) = c (u x)) (hv : ∀ y, t (b y) = c (v y)) :
    D u v → D s t :=
  fun p => ⟨(a p.val.1,b p.val.2),(hu _).trans
    ((congrArg c p.property).trans (hv _).symm)⟩

theorem main :
    (∀ {A B C L M N : Type} (u : A → C) (v : B → C)
      (s : L → N) (t : M → N) (a : A → L) (b : B → M) (c : C → N)
      (hu : ∀ x, s (a x) = c (u x)) (hv : ∀ y, t (b y) = c (v y)),
      Bij a → Bij b → (∀ x y, c x = c y → x=y) →
      Bij (restrict u v s t a b c hu hv)) ∧
    (∀ {A B C : Type} (u : A → C) (v : B → C),
      (Bij v → Bij (fun p : D u v => p.val.1)) ∧
      (Bij u → Bij (fun p : D u v => p.val.2))) ∧
    (∀ {G I : Type} (mul : G → G → G) (e : G), (∀ x, mul x e = x) → (∀ x, mul e x = x) →
      ∀ ρ σ : I → G,
      ((∃ f : G → G, f e = e ∧ (∀ x y, f (mul x y) = mul (f x) y) ∧
        (∀ i x, f (mul (ρ i) x) = mul (σ i) (f x))) ↔ ρ = σ)) := by
  sorry
end OMA.S_mo_317248
