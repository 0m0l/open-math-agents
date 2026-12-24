import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_260524

abbrev Plane := ℝ × ℝ
abbrev Entry (n : ℕ) := ZMod (2 ^ n)

/-- The defining laws of the classical Laver table. The last entry is zero modulo 2^n. -/
def IsLaverTable {n : ℕ} (op : Entry n → Entry n → Entry n) : Prop :=
  (∀ x, op x 1 = x + 1) ∧
  (∀ x y z, op x (op y z) = op (op x y) (op x z))

def label {n : ℕ} (a : Entry n) : ℕ :=
  if a = 0 then 2 ^ n else a.val

/-- Reverse the n bits of the zero-based label, then return to one-based numbering. -/
def reverseBits {n : ℕ} (a : Entry n) : Entry n :=
  ((1 + ∑ i ∈ Finset.range n, if (label a - 1).testBit i then 2 ^ (n - 1 - i) else 0 : ℕ) :
    Entry n)

noncomputable def coordinate {n : ℕ} (a : Entry n) : ℝ :=
  (label a : ℝ) / (2 : ℝ) ^ n

def tablePlot {n : ℕ} (op : Entry n → Entry n → Entry n) : Set Plane :=
  Set.range fun p : Entry n × Entry n =>
    (coordinate p.1, coordinate (reverseBits (op (reverseBits p.1) (reverseBits p.2))))

/-- MathOverflow 260524. For the Hausdorff limit of the bit-reordered Laver
table plots, state the proposed negative answers about open connected sets,
components with interior, and singleton components, also for paths. -/
theorem main :
    ∀ op : (n : ℕ) → Entry n → Entry n → Entry n,
      (∀ n, IsLaverTable (op n)) →
      ∀ C : Set Plane, IsCompact C →
        Tendsto (fun n => Metric.hausdorffEDist (tablePlot (op n)) C) atTop (𝓝 0) →
        (∀ U : Set C, IsOpen U → ¬ IsConnected U ∧ ¬ IsPathConnected U) ∧
        (∀ x : C, interior (connectedComponent x) = ∅ ∧ interior (pathComponent x) = ∅) ∧
        (∀ x : C, connectedComponent x ≠ {x} ∧ pathComponent x ≠ {x}) := by
  sorry

end OMA.S_mo_260524
