import Mathlib

/-!
Credit: @ryouiki

The MathOverflow question asks whether the normalized adjacency gap of the
generalized Rubik's cube tends to zero and, if so, at what rate.
https://mathoverflow.net/questions/438553

The proposed rate below is of order 1/n. The vertices are the reachable
permutations of individually labeled surface stickers in a fixed spatial frame.
A move chooses one axis, one allowed slice and one of the three nonidentity
quarter-turn powers, uniformly. On odd cubes the central slice is omitted on
each axis, fixing the face centers and giving the question's 18 moves at n = 3.
On even cubes all slices are allowed. The quantity is the gap below the top
eigenvalue of normalized adjacency. The bounds leave the constants unspecified.
The total-variation mixing time is a separate quantity.

An earlier contributor suggested the tagged-corner test in desk note #864657
and drafted an all-slices statement (commit c10d81300f55d46ebddb03301ccd9ba4a46f14c0).
https://lefttosolve.com/p/mo-438553
This independent implementation states a proposed answer to the open rate question.
-/

open scoped BigOperators
open Filter

namespace OMA.S_mo_438553

namespace RubikCorner

abbrev Pos (n : ℕ) := Fin n × Fin n × Fin n
abbrev Axis := Fin 3
abbrev Turn := Fin 3

def coord {n : ℕ} (a : Axis) (p : Pos n) : Fin n :=
  match a with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

/-- Rotate the entire coordinate cube by one, two or three quarter-turns respectively. -/
def rotate {n : ℕ} (a : Axis) (k : Turn) (p : Pos n) : Pos n :=
  match a, k with
  | 0, 0 => (p.1, p.2.2.rev, p.2.1)
  | 0, 1 => (p.1, p.2.1.rev, p.2.2.rev)
  | 0, 2 => (p.1, p.2.2, p.2.1.rev)
  | 1, 0 => (p.2.2, p.2.1, p.1.rev)
  | 1, 1 => (p.1.rev, p.2.1, p.2.2.rev)
  | 1, 2 => (p.2.2.rev, p.2.1, p.1)
  | 2, 0 => (p.2.1.rev, p.1, p.2.2)
  | 2, 1 => (p.1.rev, p.2.1.rev, p.2.2)
  | 2, 2 => (p.2.1, p.1.rev, p.2.2)

def positionStep {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (p : Pos n) : Pos n :=
  if coord a p = i then rotate a k p else p

abbrev Generator {n : ℕ} (layers : Finset (Fin n)) := Axis × (↥layers × Turn)

end RubikCorner

namespace RubikCube

open RubikCorner

/-- A signed outward unit normal encoded in {-1,0,1}³ shifted up by one.
    Exactly one component is noncentral. -/
def IsNormal (d : Pos 3) : Prop :=
  (d.1 ≠ 1 ∧ d.2.1 = 1 ∧ d.2.2 = 1) ∨
  (d.1 = 1 ∧ d.2.1 ≠ 1 ∧ d.2.2 = 1) ∨
  (d.1 = 1 ∧ d.2.1 = 1 ∧ d.2.2 ≠ 1)

instance (d : Pos 3) : Decidable (IsNormal d) := by unfold IsNormal; infer_instance

/-- A negative or positive normal component requires the appropriate outer layer. -/
def Fits {n : ℕ} (i : Fin n) (d : Fin 3) : Prop :=
  (d = 0 → i.val = 0) ∧ (d = 2 → i.rev.val = 0)

instance {n} (i : Fin n) (d : Fin 3) : Decidable (Fits i d) := by unfold Fits; infer_instance

def IsSticker {n : ℕ} (p : Pos n × Pos 3) : Prop :=
  IsNormal p.2 ∧ Fits p.1.1 p.2.1 ∧ Fits p.1.2.1 p.2.2.1 ∧ Fits p.1.2.2 p.2.2.2

instance {n} (p : Pos n × Pos 3) : Decidable (IsSticker p) := by unfold IsSticker; infer_instance

/-- One position per physical sticker. An edge cubie contributes two, a corner three. -/
abbrev Sticker (n : ℕ) := {p : Pos n × Pos 3 // IsSticker p}

def cubie {n : ℕ} (s : Sticker n) : Pos n := s.val.1

/-- Rigid rotation of both the cubie and the sticker's outward normal. -/
def rotateSticker {n : ℕ} (a : Axis) (k : Turn) (s : Sticker n) : Sticker n := by
  refine ⟨(rotate a k s.val.1, rotate a k s.val.2), ?_⟩
  have normal : ∀ (a : Axis) (k : Turn) (d : Pos 3),
      IsNormal d → IsNormal (rotate a k d) := by decide
  have fits (i : Fin n) (d : Fin 3) : Fits i.rev d.rev ↔ Fits i d := by
    fin_cases d <;> simp [Fits, show (0 : Fin 3).rev = 2 from rfl,
      show (1 : Fin 3).rev = 1 from rfl, show (2 : Fin 3).rev = 0 from rfl]
  obtain ⟨hn, hx, hy, hz⟩ := s.property
  refine ⟨normal a k s.val.2 hn, ?_⟩
  fin_cases a <;> fin_cases k <;> simp_all [rotate]

/-- A single layer is moved rigidly. Other stickers are fixed in the spatial frame. -/
def moveSticker {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n) : Sticker n :=
  if coord a (cubie s) = i then rotateSticker a k s else s

/-- A layer turn is a permutation, inverted by the opposite power on the same slice. -/
def turnPerm {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) : Equiv.Perm (Sticker n) := by
  have axis (j : Turn) (p : Pos n) : coord a (rotate a j p) = coord a p := by
    fin_cases a <;> fin_cases j <;> rfl
  have undoRotation {m : ℕ} (j : Turn) (p : Pos m) : rotate a j.rev (rotate a j p) = p := by
    fin_cases a <;> fin_cases j <;>
      simp [rotate, show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
        show (2 : Fin 3).rev = 0 from rfl]
  have moved (j : Turn) (s : Sticker n) :
      cubie (moveSticker a i j s) = positionStep a i j (cubie s) := by
    unfold moveSticker positionStep
    split <;> rfl
  have layer (j : Turn) (s : Sticker n) :
      coord a (cubie (moveSticker a i j s)) = coord a (cubie s) := by
    rw [moved]
    unfold positionStep
    split <;> simp [axis]
  have undo (j : Turn) (s : Sticker n) : moveSticker a i j.rev (moveSticker a i j s) = s := by
    have hs := layer j s
    unfold moveSticker at hs ⊢
    by_cases h : coord a (cubie s) = i
    · simp only [if_pos h] at hs ⊢
      rw [if_pos (hs.trans h)]
      apply Subtype.ext
      simp [rotateSticker, undoRotation]
    · simp [h]
  exact ⟨moveSticker a i k, moveSticker a i k.rev, undo k,
    fun s => by simpa only [Fin.rev_rev] using undo k.rev s⟩

/-- Omit only the unique central slice on odd cubes, fixing the six face centers. -/
def fixedFrameLayers (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 2 * i.val + 1 ≠ n

def generatorPerm {n : ℕ} {layers : Finset (Fin n)} (m : Generator layers) :
    Equiv.Perm (Sticker n) := turnPerm m.1 m.2.1.val m.2.2

/-- The finite permutation group generated by the allowed layer turns. -/
def cubeGroup {n : ℕ} (layers : Finset (Fin n)) : Subgroup (Equiv.Perm (Sticker n)) :=
  Subgroup.closure (Set.range (generatorPerm (layers := layers)))

noncomputable instance {n} (layers : Finset (Fin n)) : Fintype (cubeGroup layers) :=
  Fintype.ofFinite _

def generator {n : ℕ} {layers : Finset (Fin n)} (m : Generator layers) : cubeGroup layers :=
  ⟨generatorPerm m, Subgroup.subset_closure ⟨m, rfl⟩⟩

end RubikCube

/-- The Dirichlet quotient for the normalized random walk choosing one move
uniformly. Multiplicities in the finite move index are retained. -/
noncomputable def rayleigh {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (step : S → G) (f : G → ℝ) : ℝ :=
  (∑ g : G, ∑ i : S, (f (step i * g) - f g) ^ 2) /
    (2 * (Fintype.card S : ℝ) * ∑ g : G, f g ^ 2)

/-- For a symmetric move list, the infimum over nonzero mean-zero functions
is the normalized spectral gap 1 − λ₂ by the Rayleigh variational principle. -/
noncomputable def normalizedGap {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (step : S → G) : ℝ :=
  sInf {x : ℝ | ∃ f : G → ℝ, (∑ g, f g) = 0 ∧ (∃ g, f g ≠ 0) ∧ x = rayleigh step f}

/-- The normalized adjacency gap for the fixed-center, single-slice walk. -/
noncomputable def gap (n : ℕ) : ℝ :=
  normalizedGap (RubikCube.generator (layers := RubikCube.fixedFrameLayers n))

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c / (n : ℝ) ≤ gap n ∧ gap n ≤ C / (n : ℝ) := by sorry

end OMA.S_mo_438553
