import Mathlib

namespace OMA.S_mo_205847

universe u

open scoped Topology

abbrev InputSlots {m : ℕ} (arity : Fin m → ℕ) := Σ i : Fin m, Fin (arity i)

def leftUnitSlots (n : ℕ) : InputSlots (fun _ : Fin 1 => n) ≃ Fin n :=
  Equiv.uniqueSigma (fun _ : Fin 1 => Fin n)

def rightUnitSlots (n : ℕ) : InputSlots (fun _ : Fin n => 1) ≃ Fin n :=
  Equiv.sigmaUnique (Fin n) (fun _ => Fin 1)

/-- Substitution takes an explicit numbering of the leaves. Substituting units
with a permuted numbering gives the symmetric action. Continuity uses the
compactly generated product topology. -/
structure TopOperad where
  Op : ℕ → Type u
  topology : ∀ n, TopologicalSpace (Op n)
  compactlyGenerated : ∀ n, @CompactlyGeneratedSpace (Op n) (topology n)
  unit : Op 1
  subst : ∀ {m n : ℕ} {arity : Fin m → ℕ},
    (InputSlots arity ≃ Fin n) → Op m → (∀ i, Op (arity i)) → Op n
  continuous_subst : ∀ {m n : ℕ} {arity : Fin m → ℕ} (e : InputSlots arity ≃ Fin n),
    letI : ∀ k, TopologicalSpace (Op k) := topology
    Continuous[TopologicalSpace.compactlyGenerated.{u} (Op m × (∀ i, Op (arity i))),
      topology n] (fun x => subst e x.1 x.2)
  left_unit : ∀ {n : ℕ} (x : Op n), subst (leftUnitSlots n) unit (fun _ => x) = x
  right_unit : ∀ {n : ℕ} (x : Op n), subst (rightUnitSlots n) x (fun _ => unit) = x
  assoc : ∀ {m n r : ℕ} {arity : Fin m → ℕ} {next : Fin n → ℕ}
    {combined : Fin m → ℕ} (e : InputSlots arity ≃ Fin n)
    (a : InputSlots next ≃ Fin r) (b : InputSlots combined ≃ Fin r)
    (c : ∀ i : Fin m, (Σ j : Fin (arity i), Fin (next (e ⟨i, j⟩))) ≃ Fin (combined i)),
    (∀ i j k, a ⟨e ⟨i, j⟩, k⟩ = b ⟨i, c i ⟨j, k⟩⟩) →
    ∀ (x : Op m) (y : ∀ i, Op (arity i)) (z : ∀ j, Op (next j)),
      subst a (subst e x y) z =
        subst b x (fun i => subst (c i) (y i) (fun j => z (e ⟨i, j⟩)))

instance (P : TopOperad.{u}) (n : ℕ) : TopologicalSpace (P.Op n) := P.topology n

structure OperadHom (P Q : TopOperad.{u}) where
  map : ∀ n, C(P.Op n, Q.Op n)
  map_unit : map 1 P.unit = Q.unit
  map_subst : ∀ {m n : ℕ} {arity : Fin m → ℕ} (e : InputSlots arity ≃ Fin n)
    (x : P.Op m) (y : ∀ i, P.Op (arity i)),
    map n (P.subst e x y) = Q.subst e (map m x) (fun i => map (arity i) (y i))

def OperadIso (P Q : TopOperad.{u}) : Prop :=
  ∃ (f : OperadHom P Q) (g : OperadHom Q P),
    (∀ n x, g.map n (f.map n x) = x) ∧ (∀ n y, f.map n (g.map n y) = y)

def unaryMul (P : TopOperad.{u}) (x y : P.Op 1) : P.Op 1 :=
  P.subst (leftUnitSlots 1) x (fun _ => y)

/-- Row and column substitution use the same labels on the rectangular grid. -/
def Interchange {P Q R : TopOperad.{u}} (f : OperadHom P R) (g : OperadHom Q R) : Prop :=
  ∀ {m n : ℕ} (p : P.Op m) (q : Q.Op n),
    R.subst ((Equiv.sigmaEquivProd (Fin m) (Fin n)).trans finProdFinEquiv)
      (f.map m p) (fun _ : Fin m => g.map n q) =
    R.subst ((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans
      ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv))
      (g.map n q) (fun _ : Fin n => f.map m p)

/-- The Boardman–Vogt tensor product represents pairs of maps satisfying interchange. -/
def IsBVTensor (P Q T : TopOperad.{u}) : Prop :=
  ∃ (i : OperadHom P T) (j : OperadHom Q T), Interchange i j ∧
    ∀ (R : TopOperad.{u}) (f : OperadHom P R) (g : OperadHom Q R),
      Interchange f g →
        ∃! h : OperadHom T R,
          (∀ n x, h.map n (i.map n x) = f.map n x) ∧
          (∀ n y, h.map n (j.map n y) = g.map n y)

abbrev Length := Set.Icc (0 : ℝ) 1

def zeroLength : Length := ⟨0, by constructor <;> norm_num⟩

def fullLength : Length := ⟨1, by constructor <;> norm_num⟩

/-- The original Boardman–Vogt segment product. -/
def joinLength (s t : Length) : Length :=
  ⟨1 - (1 - s.val) * (1 - t.val), by
    have hs : 0 ≤ 1 - s.val := sub_nonneg.mpr s.property.2
    have ht : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
    constructor
    · apply sub_nonneg.mpr
      calc
        (1 - s.val) * (1 - t.val) ≤ 1 * (1 - t.val) :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 s.property.1) ht
        _ ≤ 1 := by simpa only [one_mul] using sub_le_self (1 : ℝ) t.property.1
    · exact sub_le_self 1 (mul_nonneg hs ht)⟩

/-- A map from the unary interval operad to the target operad. -/
structure IntervalHom (P : TopOperad.{u}) where
  map : C(Length, P.Op 1)
  map_zero : map zeroLength = P.unit
  map_join : ∀ s t, map (joinLength s t) = unaryMul P (map s) (map t)

/-- The coproduct with the unary interval operad, specified by its universal property. -/
def IsIntervalCoproduct {P A : TopOperad.{u}}
    (i : OperadHom P A) (j : IntervalHom A) : Prop :=
  ∀ (R : TopOperad.{u}) (f : OperadHom P R) (g : IntervalHom R),
    ∃! h : OperadHom A R,
      (∀ n x, h.map n (i.map n x) = f.map n x) ∧
      (∀ t, h.map 1 (j.map t) = g.map t)

/-- Place the absorbing length on the output and every input. -/
def setExternalLengths (A : TopOperad.{u}) (e : A.Op 1) (n : ℕ) (x : A.Op n) :
    A.Op n :=
  A.subst (leftUnitSlots n) e (fun _ => A.subst (rightUnitSlots n) x (fun _ => e))

/-- The W-construction as operations in the interval coproduct with every
external edge of length one. The unit in this subspace is the length-one edge. -/
def IsW (P W : TopOperad.{u}) : Prop :=
  ∃ (A : TopOperad.{u}) (i : OperadHom P A) (j : IntervalHom A),
    IsIntervalCoproduct i j ∧
    ∃ h : ∀ n, W.Op n ≃ₜ {x : A.Op n // setExternalLengths A (j.map fullLength) n x = x},
      (h 1 W.unit).val = j.map fullLength ∧
      ∀ {m n : ℕ} {arity : Fin m → ℕ} (e : InputSlots arity ≃ Fin n)
        (x : W.Op m) (y : ∀ k, W.Op (arity k)),
        (h n (W.subst e x y)).val =
          A.subst e (h m x).val (fun k => (h (arity k) (y k)).val)

/--
MathOverflow 205847, asked by Dean Barber.
https://mathoverflow.net/questions/205847

For every pair of topological operads, is the W-construction of their
Boardman–Vogt tensor product isomorphic to the Boardman–Vogt tensor product
of their W-constructions?

The question asks about topological operads. We use the usual compactly
generated convention and symmetric, single-colour operads, including arity zero
as in Barber's comment describing the tensor unit. We state the displayed
isomorphism of topological operads for each pair. Drummond-Cole's comment
raises a homotopy interpretation as a separate possibility.

The question names the Boardman–Vogt W functor. We use the original real interval
with length product 1 minus the product of the complements, as described in
Berger and Moerdijk, Section 8.1, https://arxiv.org/abs/math/0502155.
The interval coproduct description is Baez and Otter, Section 6 and Theorem 42,
https://math.ucr.edu/home/baez/phylo.pdf. Composing on every external edge
with the absorbing length gives exactly their subspace of trees with all
external lengths equal to one. The fixed-point condition describes this subspace,
with the length-one edge as its unit. All construction witnesses are specified up
to isomorphism by their universal properties and this subspace description.

Controls: For the tensor unit, the interval coproduct is just the interval operad,
whose external-length subspace is the singleton at length one. Both sides give
the tensor unit. Following Drummond-Cole's arity-one suggestion, take both
operads from the discrete two-element monoid with multiplication given by maximum.
I enumerated reduced words through two vertices using only lengths zero and
one. Among pairs of distinct indecomposable words in this endpoint calculation,
zero of three pairs commute on the left and one of one commutes on the right.
-/
theorem main :
    ∀ (P Q PQ WP WQ WPQ T : TopOperad.{u}),
      IsBVTensor P Q PQ → IsW P WP → IsW Q WQ →
      IsW PQ WPQ → IsBVTensor WP WQ T → OperadIso WPQ T := by
  sorry

end OMA.S_mo_205847
