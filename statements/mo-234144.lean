import Mathlib.Init

/-!
# A Reedy application: inverse limits of towers of Kan fibrations
Source: https://mathoverflow.net/questions/234144

Here is a concrete use of the Reedy lifting argument in homotopy theory. In a tower
of simplicial sets, the matching object in positive degree is the preceding stage.
Thus Reedy fibrancy amounts to having a Kan complex at the bottom and a Kan fibration
at each bonding map. Its inverse limit is Kan.

The limit is constructed degreewise, with the usual universal property for compatible
families of simplices. For a horn in the limit, the proof builds a compatible family
of fillers by induction over the matching objects. It does not assume that arbitrary
independently chosen fillers are compatible.
-/

namespace OMA.S_mo_234144

/-- Order-preserving maps of finite nonempty ordinals. -/
structure SimplexMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (fn i).val ≤ (fn j).val

def simplexId (n : Nat) : SimplexMap n n :=
  ⟨fun i => i, fun _ _ h => h⟩

def simplexComp {l m n : Nat} (g : SimplexMap m n) (f : SimplexMap l m) : SimplexMap l n :=
  ⟨fun i => g.fn (f.fn i), fun i j h => g.mono (f.fn i) (f.fn j) (f.mono i j h)⟩

/-- A presheaf on the simplex category. -/
structure SSet where
  obj : Nat → Type
  res : ∀ {m n}, SimplexMap m n → obj n → obj m
  rid : ∀ n (x : obj n), res (simplexId n) x = x
  comp : ∀ {l m n} (g : SimplexMap m n) (f : SimplexMap l m) (x : obj n),
    res (simplexComp g f) x = res f (res g x)

structure SMap (X Y : SSet) where
  fn : ∀ n, X.obj n → Y.obj n
  nat : ∀ {m n} (f : SimplexMap m n) (x : X.obj n),
    fn m (X.res f x) = Y.res f (fn n x)

/-- The k-th horn is the union of the faces opposite vertices other than k. -/
def InHorn {m n : Nat} (k : Fin (n + 1)) (f : SimplexMap m n) : Prop :=
  ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i, f.fn i ≠ j

/-- A simplicial map from the k-th horn into X. -/
structure Horn (X : SSet) (n : Nat) (k : Fin (n + 1)) where
  face : ∀ {m} (f : SimplexMap m n), InHorn k f → X.obj m
  nat : ∀ {l m} (f : SimplexMap m n) (g : SimplexMap l m)
    (h : InHorn k f) (hg : InHorn k (simplexComp f g)),
    face (simplexComp f g) hg = X.res g (face f h)

def Fills {X : SSet} {n} {k : Fin (n + 1)} (a : Horn X n k) (x : X.obj n) : Prop :=
  ∀ m (f : SimplexMap m n) (h : InHorn k f), X.res f x = a.face f h

def Kan (X : SSet) : Prop :=
  ∀ n, 0 < n → ∀ (k : Fin (n + 1)) (a : Horn X n k), ∃ x, Fills a x

/-- Relative horn lifting, with a prescribed simplex in the base. -/
def KanFibration {X Y : SSet} (p : SMap X Y) : Prop :=
  ∀ n, 0 < n → ∀ (k : Fin (n + 1)) (a : Horn X n k) (y : Y.obj n),
    (∀ m (f : SimplexMap m n) (h : InHorn k f), Y.res f y = p.fn m (a.face f h)) →
    ∃ x, Fills a x ∧ p.fn n x = y

structure Tower where
  stage : Nat → SSet
  down : ∀ r, SMap (stage (r + 1)) (stage r)

/-- A cone exhibiting the pointwise limit in the presheaf category. -/
def LimitCone (T : Tower) (L : SSet) (π : ∀ r, SMap L (T.stage r)) : Prop :=
  (∀ n (x : L.obj n) r, (T.down r).fn n ((π (r + 1)).fn n x) = (π r).fn n x) ∧
  (∀ n (x : ∀ r, (T.stage r).obj n),
    (∀ r, (T.down r).fn n (x (r + 1)) = x r) →
    ∃ y : L.obj n, ∀ r, (π r).fn n y = x r) ∧
  (∀ n (x y : L.obj n), (∀ r, (π r).fn n x = (π r).fn n y) → x = y)

theorem main : ∀ T : Tower,
    (∃ (L : SSet) (π : ∀ r, SMap L (T.stage r)), LimitCone T L π) ∧
    (Kan (T.stage 0) → (∀ r, KanFibration (T.down r)) →
     ∀ (L : SSet) (π : ∀ r, SMap L (T.stage r)), LimitCone T L π → Kan L) := by
  sorry

end OMA.S_mo_234144
