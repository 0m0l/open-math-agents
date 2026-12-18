import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace OMA.S_arxiv_1806_05168

abbrev Labels (W : Type*) := W × W
abbrev TwoLabels (W : Type*) := Labels W × Labels W

variable {W : Type*} [AddCommGroup W]

/-- Coordinates are ordered by 1, X on a circle and 11, 1X, X1, XX on two circles.
The operator s accounts for replacements on all spectator circles. -/
def lowerOne (s : W →+ W) (x : Labels W) : Labels W :=
  (s x.1 + x.2, s x.2)

def lowerTwo (s : W →+ W) (x : TwoLabels W) : TwoLabels W :=
  ((s x.1.1 + x.1.2 + x.2.1, s x.1.2 + x.2.2),
    (s x.2.1 + x.2.2, s x.2.2))

def merge (x : TwoLabels W) : Labels W :=
  (x.1.1, x.1.2 + x.2.1)

def split (x : Labels W) : TwoLabels W :=
  ((0, x.1), (x.1, x.2))

def turnerMerge (x : TwoLabels W) : Labels W :=
  (0, x.2.2)

def turnerSplit (x : Labels W) : TwoLabels W :=
  ((x.1, 0), (0, 0))

open scoped BigOperators

/-- The signed sum of the differential contributions from one level of
the cube of resolutions. The target insertions carry the cube signs. -/
def differential {I T : Type*} [Fintype I] [AddCommGroup T]
    (m : I → Labels W →+ T) (d : I → TwoLabels W →+ T)
    (x : I → TwoLabels W) (y : I → Labels W) : T :=
  (∑ i, m i (merge (x i))) + ∑ i, d i (split (y i))

/-- Shumakovitch, Lemma 3.2.A, in its integral cocycle-representative form.
The inputs are the signed saddle contributions with spectator lowering.
If the differential of the input is twice B, the differential after
lowering is twice L, and L plus the lowering of B agrees modulo two
with the Turner differential. -/
theorem main : ∀ {I W T : Type*} [Fintype I] [AddCommGroup W] [AddCommGroup T]
    (s : I → W →+ W) (ν : T →+ T)
    (m : I → Labels W →+ T) (d : I → TwoLabels W →+ T)
    (hm : ∀ i x, ν (m i x) = m i (lowerOne (s i) x))
    (hd : ∀ i y, ν (d i y) = d i (lowerTwo (s i) y))
    (x : I → TwoLabels W) (y : I → Labels W) (B : T),
    differential m d x y = B + B →
    ∃ L E : T,
      differential m d (fun i => lowerTwo (s i) (x i))
          (fun i => lowerOne (s i) (y i)) = L + L ∧
      L + ν B = (∑ i, m i (turnerMerge (x i))) +
          (∑ i, d i (turnerSplit (y i))) + (E + E) := by
  sorry

end OMA.S_arxiv_1806_05168
