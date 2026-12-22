import Mathlib
/-! # Sequences of sequences of sequences and elementary embeddings
https://mathoverflow.net/questions/381201 -/
namespace OMA.S_mo_381201
universe u
inductive Op : Nat → Type
| pair : Op 2
| ins : Op 2
def L : FirstOrder.Language where
  Functions := Op
  Relations n := PLift (n = 2)
instance : L.Structure ZFSet.{u} where
  funMap := fun f v => match f with
    | .pair => ZFSet.pair (v 0) (v 1)
    | .ins => insert (v 0) (v 1)
  RelMap := fun ⟨h⟩ v => v (h ▸ (0 : Fin 2)) ∈ v (h ▸ (1 : Fin 2))
noncomputable def graph (b : Ordinal.{u}) (f : Ordinal.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio b => ZFSet.pair i.val.toZFSet (f i.val)
noncomputable def stage (a : Ordinal.{u}) (v : ZFSet.{u}) :=
  graph (Ordinal.omega (a+1)) fun _ => graph (Ordinal.omega a) fun _ => v
noncomputable def value (f x : ZFSet.{u}) : ZFSet.{u} :=
  (by classical exact if h : ∃ y, ZFSet.pair x y ∈ f then Classical.choose h else ∅)
/-- A set-theoretic sequence (its graph), with specified length and range predicate. -/
def Seq (s : ZFSet.{u}) (length : Ordinal.{u}) (P : ZFSet.{u} → Prop) : Prop :=
  ∃ f : Ordinal.{u} → ZFSet.{u}, s = graph length f ∧ ∀ i < length, P (f i)

def Admissible (s : ZFSet.{u}) (k : Ordinal.{u}) : Prop :=
  ∃ f : Ordinal.{u} → ZFSet.{u}, s = graph (k+1) f ∧ ∀ a ≤ k, Order.IsSuccLimit a →
    Seq (f a) (Ordinal.omega (a+1)) (fun t => Seq t (Ordinal.omega a) (fun y => y ∈ (Ordinal.omega a).toZFSet))

def entry (F : ZFSet.{u}) (a b : Ordinal.{u}) (v : ZFSet.{u}) :=
  value (value F a.toZFSet) b.toZFSet = v

/-- The target is a transitive membership class with the usual pair and insertion operations (the definitional expansion of membership). -/
theorem main : ∀ (M : Set ZFSet.{u}) (trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
    [L.Structure M] (hp : ∀ x y : M, ((FirstOrder.Language.Structure.funMap (L := L) Op.pair ![x,y] : M) : ZFSet) = ZFSet.pair x y)
    (hi : ∀ x y : M, ((FirstOrder.Language.Structure.funMap (L := L) Op.ins ![x,y] : M) : ZFSet) = insert (x : ZFSet) (y : ZFSet))
    (hm : ∀ v : Fin 2 → M, FirstOrder.Language.Structure.RelMap (L := L) (⟨rfl⟩ : PLift (2 = 2)) v ↔ (v 0 : ZFSet) ∈ (v 1 : ZFSet))
    (j : L.ElementaryEmbedding ZFSet.{u} M) (k : Ordinal.{u}),
    (∀ a < k, (j a.toZFSet : ZFSet) = a.toZFSet) → k.toZFSet ∈ (j k.toZFSet : ZFSet) →
    ∃ F : ZFSet.{u}, Admissible F k ∧
      ∃ v, entry F k 0 v ∧ ¬ entry (j F) k 0 v := by sorry
end OMA.S_mo_381201
