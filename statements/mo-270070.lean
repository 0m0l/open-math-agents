import Mathlib

/-! Use the order complex of the Boolean lattice of directed graphs (loops allowed).
Its vertices are coordinate unit vectors. We represent polytopes by the
barycentric subdivision of the whole polytope, including its top face.
For an N-gon the associahedron has dimension N-3, and for N letters the
permutohedron has dimension N-1. Only the polygon model needs N ≥ 3.
-/
namespace OMA.S_mo_270070
noncomputable section
open PowerSeries
namespace SectionsMO
abbrev Graph (N : ℕ) := Set (Fin N × Fin N)
variable {N : ℕ}

/-- Standard nonempty-face model of the permutohedron: ordered set
partitions, encoded by the weak order of the blocks, ordered by merging. -/
def weakOrder (R : Graph N) : Prop :=
  (∀ i j, (i,j) ∈ R ∨ (j,i) ∈ R) ∧
  (∀ i j k, (i,j) ∈ R → (j,k) ∈ R → (i,k) ∈ R)

/-- Polygon dissection model. Inclusion reverses the nonempty face order
of the associahedron, which leaves all flags unchanged. -/
def dissection (R : Graph N) : Prop :=
  (∀ i j, (i,j) ∈ R → i.val + 1 < j.val ∧ (i.val ≠ 0 ∨ j.val + 1 ≠ N)) ∧
  (∀ a b c d, a < b → b < c → c < d → (a,c) ∈ R → (b,d) ∉ R)

def nc (R : Graph N) : Prop :=
  Equivalence (fun i j => (i,j) ∈ R) ∧
  (∀ a b c d, a < b → b < c → c < d → (a,c) ∈ R → (b,d) ∈ R → (a,b) ∈ R)

/-- Merge the first k letters, leaving the other letters single. -/
def block (N k : ℕ) : Graph N :=
  {p | p.1 = p.2 ∨ (p.1.val < k ∧ p.2.val < k)}

def spine (R : Graph N) : Prop := ∃ k, 0 < k ∧ k ≤ N ∧ R = block N k

/-- Standard geometric realization of the order complex on selected vertices. -/
def flags (P : Graph N → Prop) : Set (Graph N → ℝ) :=
  {x | (∀ R, 0 ≤ x R) ∧ (∑ R, x R) = 1 ∧
    (∀ R S, x R ≠ 0 → x S ≠ 0 → R ⊆ S ∨ S ⊆ R) ∧
    (∀ R, x R ≠ 0 → P R)}

def ambient (N : ℕ) := flags (N := N) (fun _ => True)

open Classical in
def cut (P : Graph N → Prop) : Set (Graph N → ℝ) :=
  {x ∈ ambient N | ∑ R ∈ Finset.univ.filter (fun R => ¬ P R), x R = 0}

open Classical in
/-- Signed path sum on the spine, in divided-power coordinates.
A path starts at block 1 with weight 1/a, a = f'(0). Group paths by
last edge k → n. Each edge contributes -n! [X^n] f^k / (k! a^n).
Strict paths are precisely flags with the prescribed endpoints. -/
def paths (N : ℕ) (f : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ((if n = 1 then 1 else 0) -
   ∑ k ∈ Finset.range n, if _h : k < n then
     if 0 < k ∧ block N k ⊂ block N n then
       (paths N f k / (k.factorial : ℚ)) * coeff n (f ^ k) * n.factorial
     else 0 else 0) / (coeff 1 f) ^ n
termination_by n

end SectionsMO
open SectionsMO

theorem main : ∀ N : ℕ,
    cut (weakOrder (N := N)) = flags weakOrder ∧
    cut (dissection (N := N)) = flags dissection ∧
    cut (nc (N := N)) = flags nc ∧
    cut (spine (N := N)) = flags spine ∧
    cut (spine (N := N)) ⊆ cut nc ∧
    (∀ k n : ℕ, 0 < k → k ≤ N → 0 < n → n ≤ N →
      (block N k ⊂ block N n ↔ k < n)) ∧
    ∀ f : PowerSeries ℚ, constantCoeff f = 0 → coeff 1 f ≠ 0 →
      ∃ g : PowerSeries ℚ, constantCoeff g = 0 ∧
        g.subst f = X ∧ f.subst g = X ∧
        ∀ n : ℕ, n ≤ N → (n.factorial : ℚ) * coeff n g = paths N f n := by sorry

end
end OMA.S_mo_270070
