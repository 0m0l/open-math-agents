import Mathlib

/-!
# Arbitrary rates of convergence for two Schottky orbits

Source: https://mathoverflow.net/questions/358484
Credit: @Cameron-Lyons

The question puts no order or word-length hypothesis on the sequence.
Even in a single classical Schottky group with a single pair of points and
a fixed target, every positive null sequence can be realized as the rate
of separation, up to a universal factor. This rules out bounds in the
index in terms of Hausdorff dimension. We use the real locus of the
Riemann sphere with ordinary Euclidean distance in its finite chart.

We certify a classical Schottky group by the disjoint closed isometric
disks of its generators and their inverses. For a determinant-one matrix
with c > 0, these disks have centers −d/c and a/c and common radius 1/c.
The identity |g(z)−a/c| |z+d/c| = 1/c² pairs their exteriors with the
opposite interiors on the sphere. The limit set is taken in its equivalent
description as the closure of the fixed points of nonidentity elements
(a classical Schottky group is purely loxodromic). We only need finite
fixed points. Scalar matrices in SL₂ are exactly ±I.

The two starting points 0,1 are the repelling and attracting fixed points
of the same generator. The target is not fixed by any nonidentity element.
We require the sequence to consist of distinct projective transformations,
to omit the identity and to contain no inverse pair, as in the question.
Such a subset can also be extended to a choice of one from each inverse
pair. The extra estimate for all u in [0,1] lets one start the second
orbit even at a point with trivial stabilizer, such as the target itself.
-/

namespace OMA.S_mo_358484

open Filter Set
open scoped Topology MatrixGroups

noncomputable section

abbrev Mob := SL(2, ℝ)

def A : Mob := ⟨!![10,0;99/10,1/10], by norm_num [Matrix.det_fin_two]⟩
def B : Mob := ⟨!![2,31/8;8,16], by norm_num [Matrix.det_fin_two]⟩
def C : Mob := ⟨!![6,143/8;8,24], by norm_num [Matrix.det_fin_two]⟩

def gen (i : Fin 3) := if i = 0 then A else if i = 1 then B else C
def Gamma : Subgroup Mob := Subgroup.closure (range gen)

def den (g : Mob) (x : ℝ) := g 1 0 * x + g 1 1
def act (g : Mob) (x : ℝ) := (g 0 0 * x + g 0 1) / den g x

def center (i : Fin 3 × Bool) :=
  (if i.2 then gen i.1 0 0 else -gen i.1 1 1) / gen i.1 1 0

def radius (i : Fin 3 × Bool) := (gen i.1 1 0)⁻¹

def complexAct (g : Mob) (z : ℂ) :=
  ((g 0 0 : ℂ)*z + g 0 1) / ((g 1 0 : ℂ)*z + g 1 1)

def schottky : Prop :=
  (∀ i, 0 < gen i 1 0) ∧
  (∀ i j, i ≠ j → radius i + radius j < |center i - center j|) ∧
  ∀ i (z : ℂ), z ≠ (center (i,false) : ℂ) →
    ‖complexAct (gen i) z - (center (i,true) : ℂ)‖ * ‖z - (center (i,false) : ℂ)‖ =
      radius (i,true) ^ 2

def scalar (g : Mob) := g = 1 ∨ g = -1
def fixes (g : Mob) (z : ℝ) := den g z ≠ 0 ∧ act g z = z
def limitSet := closure {z : ℝ | ∃ g ∈ Gamma, ¬ scalar g ∧ fixes g z}

def primitive (g : ℕ → Mob) :=
  (∀ n, g n ∈ Gamma ∧ ¬ scalar (g n)) ∧
  (∀ n m, n ≠ m → g n ≠ g m ∧ g n ≠ -g m) ∧
  ∀ n m, ¬ scalar (g n * g m)

theorem main :
    schottky ∧ A ∈ Gamma ∧ fixes A 0 ∧ fixes A 1 ∧
    0 ∈ limitSet ∧ 1 ∈ limitSet ∧
    ∃ ξ ∈ limitSet, 0 < ξ ∧ ξ < 1 ∧
      (∀ h ∈ Gamma, ¬ scalar h → ¬ fixes h ξ) ∧
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ 1) → Tendsto ε atTop (𝓝 0) →
        ∃ g : ℕ → Mob, primitive g ∧
          (∀ u ∈ Icc (0:ℝ) 1, Tendsto (fun n => act (g n) u) atTop (𝓝 ξ)) ∧
          (∀ n, ε n / 4096 ≤ |act (g n) 1 - act (g n) 0| ∧
            |act (g n) 1 - act (g n) 0| ≤ ε n) ∧
          ∀ n, ∀ u ∈ Icc (0:ℝ) 1, 0 < den (g n) u ∧
            u * ε n / 4096 ≤ act (g n) u - act (g n) 0 ∧
            act (g n) u - act (g n) 0 ≤ ε n := by
  sorry

end

end OMA.S_mo_358484
