import OMAStatements.S_mo_109489

-- Credit: @yuka30240
-- A counterexample from two weighted certificates on a disjoint union.
-- Edges in sep distinguish letters, so G is the confusability graph.
-- The 27 lines on a cubic surface give the Schlaefli graph used in
-- Haemers' rank bound. All inner products are checked below.
-- QPower bounds a weighted code sum by positive semidefinite kernels.
-- PPower uses two biorthogonal families after clearing denominators.
-- The product of the two letter weights is at least one. Cauchy-Schwarz
-- gives a bound of 3483^n, violated in length two after any completion.

namespace Counter
abbrev I := Fin 27
abbrev L := Fin 7
abbrev M := 3483
end Counter

-- Line classes and centered kernels, in the order of the six exceptional curves, six conics and fifteen lines.
namespace Counter

def pA (i : I) (j : L) : ℤ :=
  ((#[
    #[0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 1],
    #[-2, 0, 1, 1, 1, 1, 1],
    #[-2, 1, 0, 1, 1, 1, 1],
    #[-2, 1, 1, 0, 1, 1, 1],
    #[-2, 1, 1, 1, 0, 1, 1],
    #[-2, 1, 1, 1, 1, 0, 1],
    #[-2, 1, 1, 1, 1, 1, 0],
    #[-1, 1, 1, 0, 0, 0, 0],
    #[-1, 1, 0, 1, 0, 0, 0],
    #[-1, 1, 0, 0, 1, 0, 0],
    #[-1, 1, 0, 0, 0, 1, 0],
    #[-1, 1, 0, 0, 0, 0, 1],
    #[-1, 0, 1, 1, 0, 0, 0],
    #[-1, 0, 1, 0, 1, 0, 0],
    #[-1, 0, 1, 0, 0, 1, 0],
    #[-1, 0, 1, 0, 0, 0, 1],
    #[-1, 0, 0, 1, 1, 0, 0],
    #[-1, 0, 0, 1, 0, 1, 0],
    #[-1, 0, 0, 1, 0, 0, 1],
    #[-1, 0, 0, 0, 1, 1, 0],
    #[-1, 0, 0, 0, 1, 0, 1],
    #[-1, 0, 0, 0, 0, 1, 1]] : Array (Array ℤ))[i.val]!)[j.val]!
def pB (i : I) (j : L) : ℤ :=
  ((#[
    #[0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 1],
    #[2, 0, 1, 1, 1, 1, 1],
    #[2, 1, 0, 1, 1, 1, 1],
    #[2, 1, 1, 0, 1, 1, 1],
    #[2, 1, 1, 1, 0, 1, 1],
    #[2, 1, 1, 1, 1, 0, 1],
    #[2, 1, 1, 1, 1, 1, 0],
    #[1, 1, 1, 0, 0, 0, 0],
    #[1, 1, 0, 1, 0, 0, 0],
    #[1, 1, 0, 0, 1, 0, 0],
    #[1, 1, 0, 0, 0, 1, 0],
    #[1, 1, 0, 0, 0, 0, 1],
    #[1, 0, 1, 1, 0, 0, 0],
    #[1, 0, 1, 0, 1, 0, 0],
    #[1, 0, 1, 0, 0, 1, 0],
    #[1, 0, 1, 0, 0, 0, 1],
    #[1, 0, 0, 1, 1, 0, 0],
    #[1, 0, 0, 1, 0, 1, 0],
    #[1, 0, 0, 1, 0, 0, 1],
    #[1, 0, 0, 0, 1, 1, 0],
    #[1, 0, 0, 0, 1, 0, 1],
    #[1, 0, 0, 0, 0, 1, 1]] : Array (Array ℤ))[i.val]!)[j.val]!
def xu (i : I) (j : I) : ℤ :=
  ((#[
    #[4, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    #[1, 4, 1, 1, 1, 1, -2, 1, -2, -2, -2, -2, -2, 1, 1, 1, 1, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1],
    #[1, 1, 4, 1, 1, 1, -2, -2, 1, -2, -2, -2, 1, -2, 1, 1, 1, -2, 1, 1, 1, -2, -2, -2, 1, 1, 1],
    #[1, 1, 1, 4, 1, 1, -2, -2, -2, 1, -2, -2, 1, 1, -2, 1, 1, 1, -2, 1, 1, -2, 1, 1, -2, -2, 1],
    #[1, 1, 1, 1, 4, 1, -2, -2, -2, -2, 1, -2, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, -2, 1, -2, 1, -2],
    #[1, 1, 1, 1, 1, 4, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, -2, 1, -2, -2],
    #[1, -2, -2, -2, -2, -2, 4, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    #[-2, 1, -2, -2, -2, -2, 1, 4, 1, 1, 1, 1, -2, 1, 1, 1, 1, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1],
    #[-2, -2, 1, -2, -2, -2, 1, 1, 4, 1, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, 1, -2, -2, -2, 1, 1, 1],
    #[-2, -2, -2, 1, -2, -2, 1, 1, 1, 4, 1, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, -2, 1, 1, -2, -2, 1],
    #[-2, -2, -2, -2, 1, -2, 1, 1, 1, 1, 4, 1, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, -2, 1, -2, 1, -2],
    #[-2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, -2, 1, -2, -2],
    #[-2, -2, 1, 1, 1, 1, -2, -2, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2],
    #[-2, 1, -2, 1, 1, 1, -2, 1, -2, 1, 1, 1, 1, 4, 1, 1, 1, 1, -2, -2, -2, 1, 1, 1, -2, -2, -2],
    #[-2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, 1, 1, 4, 1, 1, -2, 1, -2, -2, 1, -2, -2, 1, 1, -2],
    #[-2, 1, 1, 1, -2, 1, -2, 1, 1, 1, -2, 1, 1, 1, 1, 4, 1, -2, -2, 1, -2, -2, 1, -2, 1, -2, 1],
    #[-2, 1, 1, 1, 1, -2, -2, 1, 1, 1, 1, -2, 1, 1, 1, 1, 4, -2, -2, -2, 1, -2, -2, 1, -2, 1, 1],
    #[1, -2, -2, 1, 1, 1, 1, -2, -2, 1, 1, 1, 1, 1, -2, -2, -2, 4, 1, 1, 1, 1, 1, 1, -2, -2, -2],
    #[1, -2, 1, -2, 1, 1, 1, -2, 1, -2, 1, 1, 1, -2, 1, -2, -2, 1, 4, 1, 1, 1, -2, -2, 1, 1, -2],
    #[1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -2, 1, -2, 1, 1, 4, 1, -2, 1, -2, 1, -2, 1],
    #[1, -2, 1, 1, 1, -2, 1, -2, 1, 1, 1, -2, 1, -2, -2, -2, 1, 1, 1, 1, 4, -2, -2, 1, -2, 1, 1],
    #[1, 1, -2, -2, 1, 1, 1, 1, -2, -2, 1, 1, -2, 1, 1, -2, -2, 1, 1, -2, -2, 4, 1, 1, 1, 1, -2],
    #[1, 1, -2, 1, -2, 1, 1, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 4, 1, 1, -2, 1],
    #[1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -2, 1, -2, -2, 1, 1, -2, -2, 1, 1, 1, 4, -2, 1, 1],
    #[1, 1, 1, -2, -2, 1, 1, 1, 1, -2, -2, 1, -2, -2, 1, 1, -2, -2, 1, 1, -2, 1, 1, -2, 4, 1, 1],
    #[1, 1, 1, -2, 1, -2, 1, 1, 1, -2, 1, -2, -2, -2, 1, -2, 1, -2, 1, -2, 1, 1, -2, 1, 1, 4, 1],
    #[1, 1, 1, 1, -2, -2, 1, 1, 1, 1, -2, -2, -2, -2, -2, 1, 1, -2, -2, 1, 1, -2, 1, 1, 1, 1, 4]] : Array (Array ℤ))[i.val]!)[j.val]!
def xv (i : I) (j : I) : ℤ :=
  ((#[
    #[40, -5, -5, -5, -5, -5, -5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, -5, -5, -5, -5, -5, -5, -5, -5, -5, -5],
    #[-5, 40, -5, -5, -5, -5, 4, -5, 4, 4, 4, 4, 4, -5, -5, -5, -5, 4, 4, 4, 4, -5, -5, -5, -5, -5, -5],
    #[-5, -5, 40, -5, -5, -5, 4, 4, -5, 4, 4, 4, -5, 4, -5, -5, -5, 4, -5, -5, -5, 4, 4, 4, -5, -5, -5],
    #[-5, -5, -5, 40, -5, -5, 4, 4, 4, -5, 4, 4, -5, -5, 4, -5, -5, -5, 4, -5, -5, 4, -5, -5, 4, 4, -5],
    #[-5, -5, -5, -5, 40, -5, 4, 4, 4, 4, -5, 4, -5, -5, -5, 4, -5, -5, -5, 4, -5, -5, 4, -5, 4, -5, 4],
    #[-5, -5, -5, -5, -5, 40, 4, 4, 4, 4, 4, -5, -5, -5, -5, -5, 4, -5, -5, -5, 4, -5, -5, 4, -5, 4, 4],
    #[-5, 4, 4, 4, 4, 4, 40, -5, -5, -5, -5, -5, 4, 4, 4, 4, 4, -5, -5, -5, -5, -5, -5, -5, -5, -5, -5],
    #[4, -5, 4, 4, 4, 4, -5, 40, -5, -5, -5, -5, 4, -5, -5, -5, -5, 4, 4, 4, 4, -5, -5, -5, -5, -5, -5],
    #[4, 4, -5, 4, 4, 4, -5, -5, 40, -5, -5, -5, -5, 4, -5, -5, -5, 4, -5, -5, -5, 4, 4, 4, -5, -5, -5],
    #[4, 4, 4, -5, 4, 4, -5, -5, -5, 40, -5, -5, -5, -5, 4, -5, -5, -5, 4, -5, -5, 4, -5, -5, 4, 4, -5],
    #[4, 4, 4, 4, -5, 4, -5, -5, -5, -5, 40, -5, -5, -5, -5, 4, -5, -5, -5, 4, -5, -5, 4, -5, 4, -5, 4],
    #[4, 4, 4, 4, 4, -5, -5, -5, -5, -5, -5, 40, -5, -5, -5, -5, 4, -5, -5, -5, 4, -5, -5, 4, -5, 4, 4],
    #[4, 4, -5, -5, -5, -5, 4, 4, -5, -5, -5, -5, 40, -5, -5, -5, -5, -5, -5, -5, -5, 4, 4, 4, 4, 4, 4],
    #[4, -5, 4, -5, -5, -5, 4, -5, 4, -5, -5, -5, -5, 40, -5, -5, -5, -5, 4, 4, 4, -5, -5, -5, 4, 4, 4],
    #[4, -5, -5, 4, -5, -5, 4, -5, -5, 4, -5, -5, -5, -5, 40, -5, -5, 4, -5, 4, 4, -5, 4, 4, -5, -5, 4],
    #[4, -5, -5, -5, 4, -5, 4, -5, -5, -5, 4, -5, -5, -5, -5, 40, -5, 4, 4, -5, 4, 4, -5, 4, -5, 4, -5],
    #[4, -5, -5, -5, -5, 4, 4, -5, -5, -5, -5, 4, -5, -5, -5, -5, 40, 4, 4, 4, -5, 4, 4, -5, 4, -5, -5],
    #[-5, 4, 4, -5, -5, -5, -5, 4, 4, -5, -5, -5, -5, -5, 4, 4, 4, 40, -5, -5, -5, -5, -5, -5, 4, 4, 4],
    #[-5, 4, -5, 4, -5, -5, -5, 4, -5, 4, -5, -5, -5, 4, -5, 4, 4, -5, 40, -5, -5, -5, 4, 4, -5, -5, 4],
    #[-5, 4, -5, -5, 4, -5, -5, 4, -5, -5, 4, -5, -5, 4, 4, -5, 4, -5, -5, 40, -5, 4, -5, 4, -5, 4, -5],
    #[-5, 4, -5, -5, -5, 4, -5, 4, -5, -5, -5, 4, -5, 4, 4, 4, -5, -5, -5, -5, 40, 4, 4, -5, 4, -5, -5],
    #[-5, -5, 4, 4, -5, -5, -5, -5, 4, 4, -5, -5, 4, -5, -5, 4, 4, -5, -5, 4, 4, 40, -5, -5, -5, -5, 4],
    #[-5, -5, 4, -5, 4, -5, -5, -5, 4, -5, 4, -5, 4, -5, 4, -5, 4, -5, 4, -5, 4, -5, 40, -5, -5, 4, -5],
    #[-5, -5, 4, -5, -5, 4, -5, -5, 4, -5, -5, 4, 4, -5, 4, 4, -5, -5, 4, 4, -5, -5, -5, 40, 4, -5, -5],
    #[-5, -5, -5, 4, 4, -5, -5, -5, -5, 4, 4, -5, 4, 4, -5, -5, 4, 4, -5, -5, 4, -5, -5, 4, 40, -5, -5],
    #[-5, -5, -5, 4, -5, 4, -5, -5, -5, 4, -5, 4, 4, 4, -5, 4, -5, 4, -5, 4, -5, -5, 4, -5, -5, 40, -5],
    #[-5, -5, -5, -5, 4, 4, -5, -5, -5, -5, 4, 4, 4, 4, 4, -5, -5, 4, 4, -5, -5, 4, -5, -5, -5, -5, 40]] : Array (Array ℤ))[i.val]!)[j.val]!
def adj (i j : I) : Prop := xu i j = 1
instance (i j : I) : Decidable (adj i j) := inferInstanceAs (Decidable (xu i j = 1))

def intDot (n : ℕ) (u v : Fin n → ℤ) : ℤ :=
  (List.ofFn fun j => u j * v j).sum

theorem intDot_eq {n : ℕ} (u v : Fin n → ℤ) :
    intDot n u v = ∑ i, u i * v i := by
  simp [intDot, List.sum_ofFn]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem lineData : ∀ i j : I,
    (adj i j ↔ adj j i) ∧
    (i = j → xu i j = 4 ∧ xv i j = 40 ∧ intDot 7 (pA i) (pB j) = 1) ∧
    (adj i j → xv i j = -5 ∧ intDot 7 (pA i) (pB j) = 0) ∧
    (i ≠ j → ¬adj i j → xu i j = -2) ∧
    intDot 27 (xu i) (xu j) = 18 * xu i j ∧
    intDot 27 (xv i) (xv j) = 54 * xv i j := by decide +kernel

set_option maxRecDepth 10000 in
theorem pivot : ∀ i : I, ∃ j : L, pB i j = 1 := by decide +kernel
end Counter

-- Groups, sizes, two costs, and the confusability graph.
namespace Counter
noncomputable section

inductive Gr where
 | K
 | R (i : I)
 | U (i : I)
 | V (i : I)
 | Z (i : I)
 | Y
 deriving DecidableEq, Fintype

open Gr

abbrev size : Gr → ℕ
 | K => M
 | R _ => 127
 | U _ => 144
 | V _ => 294
 | Z _ => 3189
 | Y => 1092

abbrev p : Gr → ℕ
 | K => M
 | R _ | U _ => 129
 | V _ => 294
 | Z _ => 3189
 | Y => 1425

def q : Gr → ℝ
 | K => M
 | R _ => 127^2/129
 | U _ => 144^2/129
 | V _ => 294
 | Z _ => 3189
 | Y => 837

def sep : Gr → Gr → Prop
 | R i, R j | R i, U j | U j, R i => i ≠ j
 | U i, U j => i ≠ j ∧ ¬adj i j
 | V i, V j => adj i j
 | Z i, V j | V j, Z i => i = j
 | V _, Y | Y, V _ => True
 | _, _ => False

lemma sep_swap (x y : Gr) : sep x y ↔ sep y x := by
  cases x <;> cases y <;> simp [sep, ne_comm, show ∀ (i j : I), adj i j ↔ adj j i from fun i j => (lineData i j).1]

abbrev Letter := Σ g, Fin (size g)

def G : SimpleGraph Letter where
  Adj x y := x.1 ≠ y.1 ∧ ¬sep x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, mt (sep_swap _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma separate {x y : Letter} (hne : x ≠ y) (h : ¬G.Adj x y) :
    (x.1 = y.1 ∧ x ≠ y) ∨ sep x.1 y.1 := by
  change ¬(_ ∧ _) at h
  tauto

lemma qpos (x : Gr) : 0 < q x := by cases x <;> norm_num [q,M]
lemma sizepos (x : Gr) : 0 < size x := by cases x <;> norm_num [size, M]

def pw (x : Letter) : ℝ := (p x.1 : ℝ) / size x.1
def qw (x : Letter) : ℝ := q x.1 / size x.1

lemma pq (x : Letter) : 1 ≤ pw x * qw x := by
  unfold pw qw
  cases x.1 <;> norm_num [p,q,size,M]

end
end Counter

-- Finite sums of positive rank-one kernels.
namespace Counter
noncomputable section

inductive Cone {X : Type} : (X → X → ℝ) → Prop where
 | single (v : X → ℝ) : Cone (fun i j => v i * v j)
 | scale {K} {c : ℝ} : 0 ≤ c → Cone K → Cone (fun i j => c * K i j)
 | add {K L} : Cone K → Cone L → Cone (fun i j => K i j + L i j)

variable {X T : Type} {A B : X → X → ℝ}

lemma Cone.map (h : Cone A) (f : T → X) : Cone (fun i j => A (f i) (f j)) := by
  induction h with
  | single v => exact single (fun i => v (f i))
  | scale h _ ih => exact ih.scale h
  | add _ _ ha hb => exact ha.add hb

lemma Cone.congr (h : Cone A) (e : ∀ i j, A i j = B i j) : Cone B := by
  rwa [← show A = B from funext fun i => funext (e i)]

lemma Cone.mul (h : Cone A) (k : Cone B) : Cone (fun i j => A i j * B i j) := by
  induction h with
  | single v =>
    induction k with
    | single w => exact (single fun i => v i * w i).congr (by intros; ring)
    | scale h _ ih => exact (ih.scale h).congr (by intros; ring)
    | add _ _ ha hb => exact (ha.add hb).congr (by intros; ring)
  | scale h _ ih => exact (ih.scale h).congr (by intros; ring)
  | add _ _ ha hb => exact (ha.add hb).congr (by intros; ring)

lemma Cone.zero : Cone (fun _ _ : X => (0:ℝ)) := by
  simpa using single (fun _ : X => (0:ℝ))

lemma Cone.one : Cone (fun _ _ : X => (1:ℝ)) := by
  simpa using single (fun _ : X => (1:ℝ))

lemma Cone.fsum [Fintype T] (K : T → X → X → ℝ) (h : ∀ t, Cone (K t)) :
    Cone (fun i j => ∑ t, K t i j) := by
  classical
  generalize (Finset.univ : Finset T) = s
  induction s using Finset.induction_on with
  | empty => simpa using (@Cone.zero X)
  | @insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

lemma Cone.diag (h : Cone A) (i : X) : 0 ≤ A i i := by
  induction h with
  | single v => exact mul_self_nonneg _
  | scale h _ ih => exact mul_nonneg h ih
  | add _ _ ha hb => exact add_nonneg ha hb

lemma Cone.eval [Fintype X] (h : Cone A) (v : X → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * A i j := by
  induction h with
  | single w =>
    refine le_of_le_of_eq (mul_self_nonneg (∑ i, v i * w i)) ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  | @scale K c hc _ ih =>
    refine le_of_le_of_eq (mul_nonneg hc ih) ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  | add _ _ ha hb => simpa only [mul_add, Finset.sum_add_distrib] using add_nonneg ha hb

lemma Cone.center [Fintype X] [DecidableEq X] :
    Cone (fun i j : X => (if i = j then (Fintype.card X : ℝ) else 0) - 1) := by
  let n : ℝ := Fintype.card X
  let v (t i : X) : ℝ := (if i=t then n else 0) - 1
  have h := Cone.fsum (fun t i j => v t i * v t j) (fun t => Cone.single (v t))
  refine (h.scale (show 0 ≤ 1/n by unfold n; positivity)).congr ?_
  intro i j
  have hn : n ≠ 0 := by
    let : Nonempty X := ⟨i⟩
    unfold n
    positivity
  simp only [v, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib]
  simp [ite_mul, n]
  unfold n at hn
  split <;> field_simp

end
end Counter

-- The two centered kernels from the lines supply the group certificate.
namespace Counter
noncomputable section
open Gr

lemma linePSD (u : I → I → ℤ) (s : ℤ) (hs : 0 < s)
    (h : ∀ i j, intDot 27 (u i) (u j) = s * u i j) :
    Cone (fun i j => (u i j : ℝ)) := by
  have c := Cone.fsum (fun (t i j : I) => (u i t : ℝ) * (u j t : ℝ))
    (fun t => Cone.single (fun i => (u i t : ℝ)))
  refine (c.scale (show 0 ≤ 1/(s:ℝ) by positivity)).congr ?_
  intro i j
  have hh := h i j
  rw [intDot_eq] at hh
  have he : ∑ t, (u i t : ℝ) * (u j t : ℝ) = (s:ℝ) * u i j := by exact_mod_cast hh
  rw [he]
  field_simp

def idx : Gr → I
 | R i | U i | V i | Z i => i
 | _ => 0

def α : ℝ := 27 * (127^2/129) / 3483
def β : ℝ := 9 * 294 / 3483

def d : Gr → ℝ
 | R _ => 1
 | U _ => 127^2/144^2
 | _ => 0

def e : Gr → ℝ
 | U _ => 1 - 127^2/144^2
 | _ => 0

def f (x : Gr) := (1-α)*d x - α*e x

def b : Gr → ℝ
 | V _ => 1
 | Z _ => -294/3189
 | _ => 0

def c : Gr → ℝ
 | Y => -β
 | x => (1-β)*b x

def groupK (x y : Gr) : ℝ :=
  (1/α)*(d x * d y * ((if idx x = idx y then 27 else 0)-1)) +
  (1/(2*(1-α)))*(e x * e y * xu (idx x) (idx y)) +
  (1/(α*(1-α)))*(f x * f y) +
  (1/(5*β))*(b x * b y * xv (idx x) (idx y)) +
  (1/(β*(1-β)))*(c x * c y)

theorem groupPSD : Cone groupK := by
  have hu := linePSD xu 18 (by decide) fun i j => (lineData i j).2.2.2.2.1
  have hv := linePSD xv 54 (by decide) fun i j => (lineData i j).2.2.2.2.2
  have hi := (@Cone.center I _ _).map idx
  simp only [I, Fintype.card_fin, Nat.cast_ofNat] at hi
  unfold groupK
  refine ((((Cone.add ?_ ?_).add ?_).add ?_).add ?_)
  · exact ((Cone.single d).mul hi).scale (by norm_num [α])
  · exact ((Cone.single e).mul (hu.map idx)).scale (by norm_num [α])
  · exact (Cone.single f).scale (by norm_num [α])
  · exact ((Cone.single b).mul (hv.map idx)).scale (by norm_num [β])
  · exact (Cone.single c).scale (by norm_num [β])

lemma xu_diag (i : I) : xu i i = 4 := ((lineData i i).2.1 rfl).1
lemma xv_diag (i : I) : xv i i = 40 := ((lineData i i).2.1 rfl).2.1

set_option maxHeartbeats 1000000 in
lemma groupDiag (x : Gr) : 1 + groupK x x ≤ M / q x := by
  cases x <;> norm_num [groupK, q, f, c, d, e, b, α, β, idx, xu_diag, xv_diag, M]

lemma adj_ne {i j : I} (h : adj i j) : i ≠ j := by
  rintro rfl
  simp [adj, xu_diag] at h

set_option maxHeartbeats 1000000 in
lemma groupEdge (x y : Gr) (h : sep x y) : groupK x y = -1 := by
  cases x <;> cases y <;> simp only [sep] at h <;> try contradiction
  all_goals try subst_vars
  all_goals try
    have hn := adj_ne h
    have hv := ((lineData _ _).2.2.1 h).1
    norm_num [groupK, f, c, d, e, b, α, β, idx, hn, hv]
  all_goals try
    obtain ⟨hn, ha⟩ := h
    have hu := (lineData _ _).2.2.2.1 hn ha
    norm_num [groupK, f, c, d, e, b, α, β, idx, hn, hu]
  all_goals try have hrev := Ne.symm h
  all_goals norm_num [groupK, f, c, d, e, b, α, β, idx, *, xv_diag, xu_diag, ne_comm]
end
end Counter

-- Split a group vector among its letters, then take products.
namespace Counter
noncomputable section

def pos (x : Letter) (g : Gr) : Fin (size g) :=
  if h : x.1 = g then h ▸ x.2 else ⟨0, sizepos g⟩

def active (g : Gr) (x : Letter) : ℝ := if x.1 = g then 1 else 0

def cloneK (x y : Letter) : ℝ :=
  ∑ g : Gr, active g x * active g y *
    ((if pos x g = pos y g then (size g : ℝ) else 0) - 1)

lemma clonePSD : Cone cloneK := by
  unfold cloneK
  apply Cone.fsum
  intro g
  have h := (@Cone.center (Fin (size g)) _ _).map (fun x => pos x g)
  rw [Fintype.card_fin] at h
  exact (Cone.single (active g)).mul h

lemma cloneSame {g : Gr} (x y : Fin (size g)) :
    cloneK ⟨g,x⟩ ⟨g,y⟩ = (if x = y then (size g : ℝ) else 0) - 1 := by
  unfold cloneK
  rw [Finset.sum_eq_single g]
  · simp [active,pos]
  · intro a _ h
    simp [active, h.symm]
  · simp

lemma Cone.joint {X : Type} {A B : X → X → ℝ} (h : Cone A) (k : Cone B) :
    Cone (fun i j => (1+A i j)*(1+B i j)-1) :=
  ((h.add k).add (h.mul k)).congr (by intros; ring)

def Q (x y : Letter) : ℝ := (1+groupK x.1 y.1)*(1+cloneK x y)

lemma QPSD : Cone (fun x y => Q x y - 1) :=
  (groupPSD.map Sigma.fst).joint clonePSD

lemma Qedge {x y : Letter} (hne : x ≠ y) (h : ¬G.Adj x y) : Q x y = 0 := by
  unfold Q
  rcases separate hne h with ⟨he,_⟩|hs
  · obtain ⟨a,u⟩ := x
    obtain ⟨b,v⟩ := y
    change a = b at he
    subst b
    have hv : u ≠ v := fun e => hne (by rw [e])
    simp [cloneSame, hv]
  · simp [groupEdge _ _ hs]

lemma Qdiag (x : Letter) : qw x * Q x x ≤ M := by
  obtain ⟨g,t⟩ := x
  have hs : 0 < (size g : ℝ) := by exact_mod_cast sizepos g
  have hq := qpos g
  simp only [qw,Q,cloneSame, if_true, add_sub_cancel]
  have hd := (le_div_iff₀ hq).mp (groupDiag g)
  field_simp
  nlinarith

lemma prodPSD {X T : Type} [Fintype T] (A : T → X → X → ℝ)
    (h : ∀ t, Cone (fun i j => A t i j - 1)) :
    Cone (fun i j => (∏ t, A t i j)-1) := by
  classical
  generalize (Finset.univ : Finset T) = s
  induction s using Finset.induction_on with
  | empty => simpa using (@Cone.zero X)
  | @insert t s ht ih =>
    simpa [Finset.prod_insert ht] using (h t).joint ih

lemma qwpos (x : Letter) : 0 < qw x := by
  exact div_pos (qpos _) (by exact_mod_cast sizepos _)

lemma qbound {n : ℕ} {X : Type} [Fintype X] (w : X → Fin n → Letter)
    (hw : ∀ i j, i ≠ j → ∃ t, w i t ≠ w j t ∧ ¬G.Adj (w i t) (w j t)) :
    (∑ i, ∏ t, qw (w i t)) ≤ (M:ℝ)^n := by
  classical
  let a i := ∏ t, qw (w i t)
  let B i j := ∏ t, Q (w i t) (w j t)
  have hB : Cone (fun i j => B i j - 1) :=
    prodPSD (fun t i j => Q (w i t) (w j t)) fun t => QPSD.map fun i => w i t
  have ha i : 0 < a i := Finset.prod_pos fun _ _ => qwpos _
  have hb i : a i * B i i ≤ (M:ℝ)^n := by
    unfold a B
    rw [← Finset.prod_mul_distrib]
    have hpos (x : Letter) : 0 ≤ Q x x := by linarith [QPSD.diag x]
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (fun t _ => mul_nonneg (qwpos (w i t)).le (hpos _))
      (fun t _ => Qdiag (w i t))
  have hd : ∑ i, ∑ j, a i * a j * B i j ≤ ∑ i, a i * (M:ℝ)^n := by
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb i) (ha i).le
    · intro j _ hji
      obtain ⟨t,ht,hh⟩ := hw i j hji.symm
      have hz : B i j = 0 := Finset.prod_eq_zero (Finset.mem_univ t) (Qedge ht hh)
      rw [hz,mul_zero]
    · simp
  have h := hB.eval a
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  have ht := (sub_nonneg.mp h).trans hd
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul] at ht
  rcases isEmpty_or_nonempty X with he|he
  · simp [M]
  · exact le_of_mul_le_mul_left ht (Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty)
end
end Counter

-- Extend each primal and dual line pair to dual bases using a pivot.
namespace Counter
noncomputable section

variable {T : Type} [DecidableEq T]

def basisVec (i j : T) : ℝ := if i=j then 1 else 0

def dot {S : Type} [Fintype S] (u v : S → ℝ) : ℝ := ∑ i, u i * v i

@[simp] lemma basisLeft [Fintype T] (i : T) (v : T → ℝ) :
    dot (basisVec i) v = v i := by simp [dot,basisVec,ite_mul]

@[simp] lemma basisRight [Fintype T] (u : T → ℝ) (i : T) :
    dot u (basisVec i) = u i := by simp [dot,basisVec,mul_ite]

lemma subLeft {S : Type} [Fintype S] (u v z : S → ℝ) (s : ℝ) :
    dot (fun i => u i - s * v i) z = dot u z - s * dot v z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

lemma subRight {S : Type} [Fintype S] (u v z : S → ℝ) (s : ℝ) :
    dot z (fun i => u i - s * v i) = dot z u - s * dot z v := by
  simp [dot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]

def A (i : I) (j : L) : ℝ := pA i j
def B (i : I) (j : L) : ℝ := pB i j

lemma ABdiag (i : I) : dot (A i) (B i) = 1 := by
  have h := ((lineData i i).2.1 rfl).2.2
  rw [intDot_eq] at h
  unfold dot A B
  exact_mod_cast h

lemma ABedge {i j : I} (h : adj i j) : dot (A i) (B j) = 0 := by
  have he := ((lineData i j).2.2.1 h).2
  rw [intDot_eq] at he
  unfold dot A B
  exact_mod_cast he

def piv (i : I) := Classical.choose (pivot i)

lemma Bpiv (i : I) : B i (piv i) = 1 := by
  unfold B piv
  exact_mod_cast Classical.choose_spec (pivot i)

def ix (i : I) : Fin 6 → L := (piv i).succAbove

def AC (i : I) (j : Fin 6) (k : L) : ℝ :=
  basisVec (ix i j) k - B i (ix i j) * basisVec (piv i) k

def BC (i : I) (j : Fin 6) (k : L) : ℝ :=
  basisVec (ix i j) k - A i (ix i j) * B i k

lemma BAC (i : I) (j : Fin 6) : dot (AC i j) (B i) = 0 := by
  unfold AC
  rw [subLeft,basisLeft,basisLeft,Bpiv]
  ring

lemma ABC (i : I) (j : Fin 6) : dot (A i) (BC i j) = 0 := by
  unfold BC
  rw [subRight,basisRight,ABdiag]
  ring

lemma ACBC (i : I) (j k : Fin 6) : dot (AC i j) (BC i k) = basisVec j k := by
  unfold BC
  rw [subRight,basisRight,BAC]
  simp [AC, basisVec, ix, Fin.ne_succAbove]
end
end Counter

-- Use the remaining six coordinates for the Z groups.
namespace Counter
noncomputable section
open Gr

abbrev Core := (L × Fin 294) ⊕ Fin 1425
abbrev Rest := (Fin 6 × Fin 294) ⊕ Fin 1425

def coreEquiv : Fin M ≃ Core :=
  Fintype.equivOfCardEq (by simp [Core,L,M])

def frontEquiv : Fin M ≃ I × Fin 129 :=
  Fintype.equivOfCardEq (by simp [I,M])

def restEquiv : Fin 3189 ≃ Rest :=
  Fintype.equivOfCardEq (by simp [Rest])

def block (v : L → ℝ) (t : Fin 294) : Core → ℝ
  | .inl (i,j) => v i * basisVec t j
  | .inr _ => 0

def back (t : Fin 1425) : Core → ℝ
  | .inl _ => 0
  | .inr j => basisVec t j

lemma blockDot (v w : L → ℝ) (s t : Fin 294) :
    dot (block v s) (block w t) = dot v w * basisVec s t := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [block,basisVec,ite_mul,mul_ite,Finset.sum_ite_irrel]

lemma backDot (s t : Fin 1425) : dot (back s) (back t) = basisVec s t := by
  unfold dot
  rw [Fintype.sum_sum_type]
  simp [back,basisVec,mul_ite]

lemma blockBack (v : L → ℝ) (s : Fin 294) (t : Fin 1425) :
    dot (block v s) (back t) = 0 := by
  unfold dot
  rw [Fintype.sum_sum_type]
  simp [block,back]

lemma backBlock (v : L → ℝ) (s : Fin 294) (t : Fin 1425) :
    dot (back t) (block v s) = 0 := by
  unfold dot
  rw [Fintype.sum_sum_type]
  simp [block,back]

def rest (v : Fin 6 → L → ℝ) : Rest → Core → ℝ
  | .inl (i,s) => block (v i) s
  | .inr t => back t

lemma restDot (i : I) (s t : Rest) :
    dot (rest (AC i) s) (rest (BC i) t) = basisVec s t := by
  rcases s with ⟨j,x⟩|x <;> rcases t with ⟨k,y⟩|y <;>
    simp [rest, blockDot, ACBC, blockBack, backBlock, backDot, basisVec, Prod.mk.injEq]
  split_ifs <;> grind

def P (a : I → L → ℝ) (l : I → Fin 6 → L → ℝ) :
    (g : Gr) → Fin (p g) → Fin M → ℝ
  | K, s => basisVec s
  | R i, s => fun t => basisVec (i,s) (frontEquiv t)
  | U i, s => fun t => basisVec (i,s) (frontEquiv t)
  | V i, s => fun t => block (a i) s (coreEquiv t)
  | Z i, s => fun t => rest (l i) (restEquiv s) (coreEquiv t)
  | Y, s => fun t => back s (coreEquiv t)

lemma dotEquiv {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T) (v w : T → ℝ) :
    dot (fun t => v (e t)) (fun t => w (e t)) = dot v w :=
  e.sum_comp (fun t => v t * w t)

lemma pDiag (x : Gr) (s t : Fin (p x)) :
    dot (P A AC x s) (P B BC x t) = basisVec s t := by
  cases x <;> simp only [P, dotEquiv, basisLeft, blockDot, ABdiag, one_mul, restDot, backDot]
  all_goals simp [basisVec,eq_comm]

lemma pEdge (x y : Gr) (h : sep x y) (s : Fin (p x)) (t : Fin (p y)) :
    dot (P A AC x s) (P B BC y t) = 0 := by
  cases x <;> cases y <;> simp only [sep] at h <;> try contradiction
  all_goals try subst_vars
  all_goals try
    rw [P,P,dotEquiv,basisLeft]
    unfold basisVec
    split <;> grind
  all_goals try
    rw [P,P,dotEquiv,blockDot,ABedge h,zero_mul]
  all_goals try
    rw [P,P,dotEquiv,blockBack]
  all_goals try
    rw [P,P,dotEquiv,backBlock]
  all_goals rw [P,P,dotEquiv]
  · rcases restEquiv t with ⟨j,r⟩|r <;> simp [rest, blockDot, ABC, blockBack]
  · rcases restEquiv s with ⟨j,r⟩|r <;> simp [rest, blockDot, BAC, backBlock]
end
end Counter

-- A rational dimension per letter gives an integer multiplicity after scaling.
namespace Counter
noncomputable section
abbrev den := 127*144*1092
def mult (g : Gr) := den * p g / size g

lemma multexact (g : Gr) : size g * mult g = p g * den := by
  cases g <;> norm_num [mult, size, p, den, M]

def arrange (g : Gr) : Fin (size g) × Fin (mult g) ≃ Fin (p g) × Fin den :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, multexact])

abbrev Slots (x : Letter) := Fin (mult x.1)
abbrev W := Fin M × Fin den

def inflate (P : (g : Gr) → Fin (p g) → Fin M → ℝ)
    (x : Letter) (s : Slots x) (z : W) : ℝ :=
  P x.1 (arrange x.1 (x.2,s)).1 z.1 * basisVec (arrange x.1 (x.2,s)).2 z.2

lemma dotProduct {T X : Type} [Fintype T] [Fintype X] (v w : T → ℝ) (a b : X → ℝ) :
    dot (fun z : T × X => v z.1 * a z.2) (fun z => w z.1 * b z.2) =
    dot v w * dot a b := by
  unfold dot
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

abbrev lp := inflate (P A AC)
abbrev rp := inflate (P B BC)

lemma inflateSame {g : Gr} (x y : Fin (size g)) (s t : Fin (mult g)) :
    dot (lp ⟨g,x⟩ s) (rp ⟨g,y⟩ t) = basisVec (x,s) (y,t) := by
  unfold lp rp inflate
  rw [dotProduct, pDiag, basisRight]
  change basisVec (arrange g (x,s)).1 (arrange g (y,t)).1 *
    basisVec (arrange g (x,s)).2 (arrange g (y,t)).2 = _
  have hd (u v : Fin (p g) × Fin den) :
      basisVec u.1 v.1 * basisVec u.2 v.2 = basisVec u v := by
    simp only [basisVec, Prod.ext_iff]
    split_ifs <;> grind
  rw [hd]
  simp only [basisVec, Equiv.apply_eq_iff_eq]

lemma inflateEdge {x y : Letter} (hne : x ≠ y) (h : ¬G.Adj x y) (s : Slots x) (t : Slots y) :
    dot (lp x s) (rp y t) = 0 := by
  rcases separate hne h with ⟨he,_⟩|hs
  · obtain ⟨a,u⟩ := x
    obtain ⟨b,v⟩ := y
    change a = b at he
    subst b
    have hv : u ≠ v := fun e => hne (by rw [e])
    rw [inflateSame]
    simp [basisVec, hv]
  · unfold lp rp inflate
    rw [dotProduct, pEdge _ _ hs, zero_mul]

lemma inflateDiag (x : Letter) (s t : Slots x) :
    dot (lp x s) (rp x t) = basisVec s t := by
  obtain ⟨g,u⟩ := x
  rw [inflateSame]
  simp [basisVec]

lemma rankBound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (u v : X → Y → ℝ) (h : ∀ i j, dot (u i) (v j) = basisVec i j) :
    Fintype.card X ≤ Fintype.card Y := by
  have e : Matrix.of u * (Matrix.of v).transpose = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
      dot, basisVec] using h i j
  have r := (Matrix.rank_mul_le_left (Matrix.of u) (Matrix.of v).transpose).trans
    (Matrix.rank_le_card_width (Matrix.of u))
  rwa [e, Matrix.rank_one] at r

variable {n : ℕ} {X : Type}

abbrev Expanded (w : X → Fin n → Letter) := Σ x, (i : Fin n) → Slots (w x i)

def row (w : X → Fin n → Letter) (p : (x : Letter) → Slots x → W → ℝ)
    (x : Expanded w) (z : Fin n → W) := ∏ i, p (w x.1 i) (x.2 i) (z i)

lemma rowDot (w : X → Fin n → Letter) (x y : Expanded w) :
    dot (row w lp x) (row w rp y) =
    ∏ i, dot (lp (w x.1 i) (x.2 i)) (rp (w y.1 i) (y.2 i)) := by
  unfold dot row
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

set_option maxRecDepth 5000 in
lemma expandedBound [Fintype X] (w : X → Fin n → Letter)
    (hw : ∀ i j, i ≠ j → ∃ t, w i t ≠ w j t ∧ ¬G.Adj (w i t) (w j t)) :
    (∑ i, ∏ t, mult (w i t).1) ≤ (M * den)^n := by
  classical
  have h : Fintype.card (Expanded w) ≤ Fintype.card (Fin n → W) := by
    apply rankBound (row w lp) (row w rp)
    rintro ⟨x,s⟩ ⟨y,t⟩
    rw [rowDot]
    by_cases he : x=y
    · subst y
      simp only [inflateDiag, basisVec]
      by_cases ht : s=t
      · subst t; simp
      obtain ⟨k,hk⟩ := Function.ne_iff.mp ht
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)]
      simp [ht]
    · obtain ⟨k,hk,hh⟩ := hw x y he
      have hst : (⟨x,s⟩ : Expanded w) ≠ ⟨y,t⟩ := fun e => he (congrArg Sigma.fst e)
      rw [basisVec, if_neg hst]
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      exact inflateEdge hk hh (s k) (t k)
  simpa only [Expanded, Slots, W, Fintype.card_sigma, Fintype.card_pi, Fintype.card_prod,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ] using h

lemma pbound [Fintype X] (w : X → Fin n → Letter)
    (hw : ∀ i j, i ≠ j → ∃ t, w i t ≠ w j t ∧ ¬G.Adj (w i t) (w j t)) :
    (∑ i, ∏ t, pw (w i t)) ≤ (M:ℝ)^n := by
  have hm (x : Letter) : pw x * den = mult x.1 := by
    have h := sizepos x.1
    unfold pw
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity),mul_comm (mult x.1 : ℝ)]
    exact_mod_cast (multexact x.1).symm
  apply le_of_mul_le_mul_right _ (show 0 < (den:ℝ)^n by unfold den; positivity)
  rw [← mul_pow, Finset.sum_mul]
  have h (i : X) : (∏ t, pw (w i t)) * den^n = ∏ t, (mult (w i t).1 : ℝ) := by
    simp_rw [← hm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h]
  exact_mod_cast expandedBound w hw

end
end Counter

-- Apply Cauchy-Schwarz and take positive roots.
namespace Counter
noncomputable section
open OMA.S_mo_109489

theorem length_bound {n : ℕ} {X : Type} [Fintype X] (w : X → Fin n → Letter)
    (hw : ∀ i j, i ≠ j → ∃ t, w i t ≠ w j t ∧ ¬G.Adj (w i t) (w j t)) :
    (Fintype.card X : ℝ) ≤ (M:ℝ)^n := by
  have hp (i : X) : 0 ≤ ∏ t, pw (w i t) := by
    unfold pw
    positivity
  have hq (i : X) : 0 ≤ ∏ t, qw (w i t) :=
    Finset.prod_nonneg fun _ _ => (qwpos _).le
  calc
    (Fintype.card X : ℝ) = ∑ _ : X, (1:ℝ) := by simp
    _ ≤ ∑ i, Real.sqrt (∏ t, pw (w i t)) * Real.sqrt (∏ t, qw (w i t)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.sqrt_mul (hp i), ← Finset.prod_mul_distrib]
      simpa using Real.sqrt_le_sqrt (Finset.one_le_prod (s := (Finset.univ : Finset (Fin n)))
        (fun t _ => pq (w i t)))
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ hp hq
    _ ≤ Real.sqrt ((M:ℝ)^n) * Real.sqrt ((M:ℝ)^n) := by
      exact mul_le_mul (Real.sqrt_le_sqrt (pbound w hw)) (Real.sqrt_le_sqrt (qbound w hw))
        (by positivity) (by positivity)
    _ = _ := Real.mul_self_sqrt (by unfold M; positivity)

theorem alpha_upper (n : ℕ) : ((strongPower G n).indepNum : ℝ) ≤ (M:ℝ)^n := by
  obtain ⟨s,h⟩ := (strongPower G n).exists_isNIndepSet_indepNum
  rw [← h.card_eq, ← Fintype.card_coe]
  apply length_bound (fun i : s => i.1)
  intro i j hij
  by_contra! hn
  apply h.isIndepSet i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
  refine ⟨Subtype.coe_ne_coe.mpr hij, fun t => ?_⟩
  exact or_iff_not_imp_left.mpr (hn t)

end
end Counter

-- Extend R using well-coveredness and build three families of rectangles.
namespace Counter
noncomputable section
open OMA.S_mo_109489 Gr

variable {S : Type*} {H : SimpleGraph S}

def Dist (H : SimpleGraph S) (x y : S) := x ≠ y ∧ ¬ H.Adj x y

theorem Dist.rev {x y : S} (h : Dist H x y) : Dist H y x :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

lemma codeCard [Finite S] {X : Type*} [Fintype X] (H : SimpleGraph S)
    (w : X → S) (hw : ∀ i j, i ≠ j → Dist H (w i) (w j)) :
    Fintype.card X ≤ H.indepNum := by
  classical
  have hinj : Function.Injective w := fun i j h => Classical.byContradiction fun hn => (hw i j hn).1 h
  have h : H.IsIndepSet (↑(Finset.univ.image w) : Set S) := by
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hw i j (fun e => hxy (congrArg w e))).2
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ] using h.card_le_indepNum

lemma selfGroup (g : Gr) {i j : Fin (size g)} (h : i ≠ j) : Dist G ⟨g,i⟩ ⟨g,j⟩ :=
  ⟨fun e => h (by simpa using e), fun e => e.1 rfl⟩

lemma crossGroup {g h : Gr} {i : Fin (size g)} {j : Fin (size h)}
    (e : g ≠ h) (s : sep g h) : Dist G ⟨g,i⟩ ⟨h,j⟩ :=
  ⟨fun he => e (congrArg Sigma.fst he), fun he => he.2 s⟩

abbrev Ri := I × Fin 127
def rv (x : Ri) : Letter := ⟨R x.1,x.2⟩

lemma Rclique : ∀ i j, i ≠ j → Dist G (rv i) (rv j) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  by_cases e : i=j
  · subst j
    exact selfGroup (R i) fun st => h (Prod.ext rfl st)
  · exact crossGroup (by simp [e]) (show sep (R i) (R j) from e)

def Preserves (f : Letter → S) (H : SimpleGraph S) :=
  ∀ ⦃x y⦄, Dist G x y → Dist H (f x) (f y)

lemma newLetters [Finite S] (f : Letter → S) (hf : Preserves f H)
    (hw : WellCovered H) (hn : M ≤ H.indepNum) :
    ∃ w : Fin 54 → S, (∀ i j, i ≠ j → Dist H (w i) (w j)) ∧
      ∀ i j, Dist H (w i) (f (rv j)) := by
  classical
  let r := fun i => f (rv i)
  have hr : Function.Injective r := fun i j he => Classical.byContradiction
    fun hij => (hf (Rclique i j hij)).1 he
  have hr' : H.IsIndepSet (Set.range r) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact (hf (Rclique i j fun eq => hij (congrArg r eq))).2
  obtain ⟨T,ht,htm⟩ := Finite.exists_le_maximal (p := H.IsIndepSet) hr'
  let A := T \ Set.range r
  let := Fintype.ofFinite A
  have hA : Fintype.card (Fin 54) ≤ Fintype.card A := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_sdiff ht, hw _ htm, Set.ncard_range_of_injective hr]
    simp only [Ri, I, Nat.card_prod, Nat.card_fin, M] at *
    omega
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le hA
  refine ⟨fun i => (w i).1, ?_, ?_⟩
  · intro i j h
    have he : (w i).1 ≠ (w j).1 := fun eq => h (w.injective (Subtype.ext eq))
    exact ⟨he, htm.1 (w i).2.1 (w j).2.1 he⟩
  · intro i j
    have he : (w i).1 ≠ r j := fun eq => (w i).2.2 ⟨j,eq.symm⟩
    exact ⟨he, htm.1 (w i).2.1 (ht (Set.mem_range_self j)) he⟩

abbrev Ubox := I × Fin 144 × Fin 294
abbrev Rbox := Ri × Fin 3189
abbrev Wbox := Fin 54 × Fin 1092
abbrev Msg := Ubox ⊕ Rbox ⊕ Wbox

def rect (f : Letter → S) (w : Fin 54 → S) : Msg → S × S
 | .inl (i,s,t) => (f ⟨U i,s⟩, f ⟨V i,t⟩)
 | .inr (.inl (x,t)) => (f (rv x), f ⟨Z x.1,t⟩)
 | .inr (.inr (s,t)) => (w s, f ⟨Y,t⟩)

def Apart (H : SimpleGraph S) (a b : S × S) : Prop :=
  Dist H a.1 b.1 ∨ Dist H a.2 b.2

lemma Apart.rev {x y : S × S} (h : Apart H x y) : Apart H y x :=
  h.imp Dist.rev Dist.rev

lemma rectApart (f : Letter → S) (w : Fin 54 → S) (hf : Preserves f H)
    (hw : ∀ i j, i ≠ j → Dist H (w i) (w j))
    (hwr : ∀ i j, Dist H (w i) (f (rv j))) :
    ∀ x y, x ≠ y → Apart H (rect f w x) (rect f w y) := by
  have hUR (i : I) (s : Fin 144) (t : Fin 294) (x : Ri) (v : Fin 3189) :
      Apart H (f ⟨U i,s⟩, f ⟨V i,t⟩) (f (rv x), f ⟨Z x.1,v⟩) := by
    by_cases e : x.1=i
    · right
      exact hf (crossGroup (by simp) e)
    · left
      exact hf (crossGroup (by simp) e)
  have hUW (i : I) (s : Fin 144) (t : Fin 294) (u : Fin 54) (v : Fin 1092) :
      Apart H (f ⟨U i,s⟩, f ⟨V i,t⟩) (w u,f ⟨Y,v⟩) := by
    right
    exact hf (crossGroup (by simp) trivial)
  rintro (⟨i,s,t⟩|⟨x,u⟩|⟨a,b⟩) (⟨j,p,q⟩|⟨y,v⟩|⟨c,d⟩) h
  · by_cases hij : i=j
    · subst j
      by_cases hsp : s=p
      · subst p
        right
        apply hf
        exact selfGroup (V i) (show t ≠ q by rintro rfl; exact h rfl)
      · left
        exact hf (selfGroup (U i) hsp)
    · by_cases hae : adj i j
      · right
        exact hf (crossGroup (by simp [hij]) hae)
      · left
        exact hf (crossGroup (by simp [hij]) ⟨hij,hae⟩)
  · exact hUR i s t y v
  · exact hUW i s t c d
  · exact (hUR j p q x u).rev
  · by_cases e : x=y
    · subst y
      right
      exact hf (selfGroup (Z x.1) (show u ≠ v by rintro rfl; exact h rfl))
    · left
      exact hf (Rclique _ _ e)
  · left
    exact (hwr c x).rev
  · exact (hUW j p q a b).rev
  · left
    exact hwr a y
  · by_cases e : a=c
    · subst c
      right
      exact hf (selfGroup Y (show b ≠ d by rintro rfl; exact h rfl))
    · left
      exact hw _ _ e

lemma squareLower [Finite S] (f : Letter → S) (hf : Preserves f H)
    (hw : WellCovered H) (hn : M ≤ H.indepNum) :
    M^2 < (strongPower H 2).indepNum := by
  obtain ⟨w,hww,hwr⟩ := newLetters f hf hw hn
  let u (i : Msg) : Fin 2 → S := ![(rect f w i).1, (rect f w i).2]
  have h : M^2 < Fintype.card Msg := by
    simp only [Msg,Ubox,Rbox,Wbox,Ri,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    decide
  refine h.trans_le (codeCard _ u ?_)
  intro i j hij
  rcases rectApart f w hf hww hwr i j hij with hd|hd
  · exact ⟨fun e => hd.1 (congrFun e 0), fun h => (h.2 0).elim hd.1 hd.2⟩
  · exact ⟨fun e => hd.1 (congrFun e 1), fun h => (h.2 1).elim hd.1 hd.2⟩
end
end Counter

-- Bound the supremum from below by the square root and permit arbitrary universes.
namespace Counter
noncomputable section
open OMA.S_mo_109489

lemma square_lt_cap {n : ℕ} (H : SimpleGraph (Fin n))
    (h : M^2 < (strongPower H 2).indepNum) : (M:ℝ) < shannonCapacity H := by
  let r (m : ℕ) := ((strongPower H (m+1)).indepNum : ℝ) ^ (1 / ((m+1:ℕ):ℝ))
  have hb : BddAbove (Set.range r) := by
    refine ⟨(n:ℝ), ?_⟩
    rintro _ ⟨m,rfl⟩
    obtain ⟨s,hs⟩ := (strongPower H (m+1)).exists_isNIndepSet_indepNum
    have hl : (strongPower H (m+1)).indepNum ≤ n^(m+1) := by
      rw [← hs.card_eq]
      simpa using s.card_le_univ
    have he : ((strongPower H (m+1)).indepNum : ℝ) ≤ (n:ℝ)^(m+1) := by exact_mod_cast hl
    refine (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ 1/((m+1:ℕ):ℝ))).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
  have ht : (M:ℝ) < r 1 := by
    have ht' : (M:ℝ) < Real.sqrt ((strongPower H 2).indepNum : ℝ) := by
      rw [Real.lt_sqrt (by unfold M; positivity)]
      exact_mod_cast h
    rw [Real.sqrt_eq_rpow] at ht'
    change (M:ℝ) < ((strongPower H 2).indepNum : ℝ) ^ (1 / ((2:ℕ):ℝ))
    simpa using ht'
  exact ht.trans_le (le_ciSup hb 1)

universe u
def lifted : SimpleGraph (ULift.{u} Letter) := SimpleGraph.comap ULift.down G

theorem liftUpper : shannonCapacity lifted.{u} ≤ M := by
  apply ciSup_le
  intro k
  have h : ((strongPower lifted.{u} (k+1)).indepNum : ℝ) ≤ (M:ℝ)^(k+1) := by
    obtain ⟨s,hs⟩ := (strongPower lifted.{u} (k+1)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← Fintype.card_coe]
    apply le_trans _ (alpha_upper (k+1))
    rw [Nat.cast_le]
    let w (x : s) (t : Fin (k+1)) := (x.1 t).down
    apply codeCard _ w
    intro i j hij
    have he : i.val ≠ j.val := Subtype.coe_ne_coe.mpr hij
    refine ⟨fun e => he (funext fun t => ULift.ext _ _ (congrFun e t)), ?_⟩
    intro ha
    apply hs.isIndepSet i.2 j.2 he
    exact ⟨he, fun t => (ha.2 t).imp (fun e => ULift.ext _ _ e) id⟩
  have hm : 0 ≤ (M : ℝ) := by unfold M; positivity
  refine (Real.rpow_le_rpow (by positivity) h
    (by positivity : 0 ≤ 1 / ((k+1 : ℕ) : ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul hm, mul_one_div_cancel (by positivity), Real.rpow_one]

theorem liftLower : M ≤ lifted.{u}.indepNum := by
  have h : ∀ i j : Fin M, i ≠ j →
      Dist lifted.{u} (ULift.up ⟨Gr.K,i⟩) (ULift.up ⟨Gr.K,j⟩) :=
    fun i j h => ⟨fun e => (selfGroup Gr.K h).1 (congrArg ULift.down e), (selfGroup Gr.K h).2⟩
  simpa using codeCard lifted.{u} (fun i : Fin M => ULift.up ⟨Gr.K,i⟩) h

theorem impossible : ¬ ∀ {T : Type u} [Finite T] (D : SimpleGraph T),
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      Nonempty (D ↪g H) ∧ WellCovered H ∧ H.indepNum = D.indepNum ∧
      shannonCapacity H = shannonCapacity D := by
  intro hyp
  obtain ⟨n,H,⟨e⟩,hw,ha,hc⟩ := hyp lifted.{u}
  let f (x : Letter) := e (ULift.up x)
  have hf : Preserves f H := by
    intro x y h
    exact ⟨fun eq => h.1 (congrArg ULift.down (e.injective eq)), fun he => h.2 (e.map_rel_iff.mp he)⟩
  have hn : M ≤ H.indepNum := ha.symm ▸ liftLower.{u}
  have hi := square_lt_cap H (squareLower f hf hw hn)
  rw [hc] at hi
  exact (liftUpper.{u}).not_gt hi
end
end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109489.main) := by
  exact Counter.impossible
