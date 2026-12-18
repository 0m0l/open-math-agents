import Mathlib

/-!
# Counting lattice polytopes by a fixed bound on normalized volume

Source: Riccardo Pengo, https://mathoverflow.net/questions/394854 .
Credit: @seionwon (Codex).

Fix a positive integer v and let the dimension d grow. The ordinary
Lebesgue volume bound is v/d!, as in the second part of the question.
Represent a polytope by *all* lattice points in its convex hull, and take
classes modulo affine automorphisms of the integer lattice. Positive
volume enforces full dimension. The coefficient uses the number of
commutative group laws on a labeled set of cardinality v, counting all
choices of the identity. Equivalently it is the sum of 1/|Aut(H)| over
abelian groups H of order v, divided by v!.

The known character-group description of lattice simplices is due to
Batyrev and Hofscheier (arXiv:1309.5312). The dimension limit also counts
nonsimplices: marking a vertex simplex bounds the support of the
barycentric coordinates of each extra vertex independently of d.
This statement concerns the fixed-normalized-volume regime.
-/

namespace OMA.S_mo_394854

open Set MeasureTheory Filter
open scoped Topology

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Points (d : ℕ) := Finset (Lattice d)

def hull {d : ℕ} (P : Points d) : Set (Fin d → ℝ) :=
  convexHull ℝ ((fun x : Lattice d => fun i => (x i : ℝ)) '' (P : Set (Lattice d)))

noncomputable def normVolume {d : ℕ} (P : Points d) : ℝ :=
  (d.factorial : ℝ) * (volume (hull P)).toReal

/-- Integral affine equivalence of finite sets of lattice points. -/
def latticeEquiv (d : ℕ) : Setoid (Points d) where
  r P Q := ∃ e : Lattice d ≃ᵃ[ℤ] Lattice d, ∀ x, x ∈ P ↔ e x ∈ Q
  iseqv := {
    refl := fun _ => ⟨AffineEquiv.refl ℤ _, fun _ => Iff.rfl⟩
    symm := by
      rintro P Q ⟨e,h⟩
      exact ⟨e.symm, fun x => by simpa using (h (e.symm x)).symm⟩
    trans := by
      rintro P Q T ⟨e,h⟩ ⟨f,k⟩
      exact ⟨e.trans f, fun x => (h x).trans (k (e x))⟩ }

def classes (d v : ℕ) : Set (Quotient (latticeEquiv d)) :=
  {c | ∃ P : Points d, Quotient.mk (latticeEquiv d) P = c ∧
    (∀ x : Lattice d, x ∈ P ↔ (fun i => (x i : ℝ)) ∈ hull P) ∧
    0 < normVolume P ∧ normVolume P ≤ v}

/-- The binary operation determines the identity and all inverses. -/
def abelianLaw {q : ℕ} (op : Fin q → Fin q → Fin q) : Prop :=
  (∀ x y z, op (op x y) z = op x (op y z)) ∧ (∀ x y, op x y = op y x) ∧
  ∃ e, (∀ x, op e x = x) ∧ ∀ x, ∃ y, op x y = e

noncomputable def lawCount (q : ℕ) : ℕ :=
  Nat.card {op : Fin q → Fin q → Fin q // abelianLaw op}

/-- The subset with exact normalized volume v and d+1 vertices. -/
def simplexLayer (d v : ℕ) : Set (Quotient (latticeEquiv d)) :=
  {c ∈ classes d v | ∃ P T : Points d, Quotient.mk (latticeEquiv d) P = c ∧
    normVolume P = v ∧ T.card = d+1 ∧ hull T = hull P}

/-! The coordinate-character description used by the subsidiary geometric
claims. A code records the labeled abelian law and the multiplicities of
a generating zero-sum multiset, up to isomorphism of labeled groups. -/

namespace CharacterCode

abbrev Table (q : ℕ) := Fin q → Fin q → Fin q

abbrev validTable {q : ℕ} (op : Table q) := abelianLaw op

abbrev Law (q : ℕ) := {op : Table q // validTable op}

noncomputable instance lawFintype (q : ℕ) : Fintype (Law q) := Fintype.ofFinite _

noncomputable def tableZero {q : ℕ} (t : Law q) : Fin q := t.2.2.2.choose

noncomputable abbrev tableGroup {q : ℕ} (t : Law q) : AddCommGroup (Fin q) := by
  let _ : Add (Fin q) := ⟨t.1⟩
  let _ : Zero (Fin q) := ⟨tableZero t⟩
  let _ : Neg (Fin q) := ⟨fun x => (t.2.2.2.choose_spec.2 x).choose⟩
  exact { AddGroup.ofLeftAxioms t.2.1 t.2.2.2.choose_spec.1
      (fun x => (t.2.2.1 _ _).trans (t.2.2.2.choose_spec.2 x).choose_spec) with
    add_comm := t.2.2.1 }

noncomputable def weight {q : ℕ} (t : Law q) (m : Fin q → ℕ) : Fin q :=
  let _ := tableGroup t
  ∑ x, m x • x

abbrev Hist (q : ℕ) := Fin q → ℕ
abbrev ZeroHist {q : ℕ} (t : Law q) (D : ℕ) :=
  {m : Hist q // ∑ x, m x = D ∧ weight t m = tableZero t}

noncomputable instance zeroHistFinite {q : ℕ} (t : Law q) (D : ℕ) : Finite (ZeroHist t D) := by
  classical
  let f (m : ZeroHist t D) : Sym (Fin q) D :=
    (Sym.equivNatSumOfFintype (Fin q) D).symm ⟨m.1,m.2.1⟩
  apply Finite.of_injective f
  intro m n h
  have z := (Sym.equivNatSumOfFintype (Fin q) D).symm.injective h
  exact Subtype.ext (congrArg (fun u : {b : Fin q → ℕ // ∑ i, b i = D} => u.1) z)

abbrev Labeled (q D : ℕ) := Σ t : Law q, ZeroHist t D
/-- Give the character labels names in a separate type to use group homomorphisms between tables. -/
def Label {q : ℕ} (_t : Law q) := Fin q
noncomputable instance {q : ℕ} (t : Law q) : AddCommGroup (Label t) := tableGroup t
instance {q : ℕ} (t : Law q) : Fintype (Label t) := Fin.fintype q

abbrev Respects {q : ℕ} (e : Equiv.Perm (Fin q)) (t u : Law q) :=
  ∀ x y, e (t.1 x y) = u.1 (e x) (e y)

noncomputable def generates {q : ℕ} (t : Law q) (m : Hist q) : Prop :=
  AddSubgroup.closure {x : Label t | 0 < m x} = ⊤

abbrev Generating (q D : ℕ) := {p : Labeled q D // generates p.1 p.2.1}

def orbitRelation (q D : ℕ) : Setoid (Generating q D) where
  r p s := ∃ e : Equiv.Perm (Fin q), Respects e p.1.1 s.1.1 ∧ ∀ x, s.1.2.1 (e x) = p.1.2.1 x
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩
    symm := by
      rintro p s ⟨e,het,hem⟩; refine ⟨e.symm,?_,?_⟩
      · intro x y
        apply e.injective
        simpa only [Equiv.apply_symm_apply] using (het (e.symm x) (e.symm y)).symm
      · intro x; simpa only [Equiv.apply_symm_apply] using (hem (e.symm x)).symm
    trans := by
      rintro p s w ⟨e,h₁,m₁⟩ ⟨f,h₂,m₂⟩; refine ⟨e.trans f,?_,?_⟩
      · intro x y; exact (congrArg f (h₁ x y)).trans (h₂ _ _)
      · intro x; exact (m₂ _).trans (m₁ x) }

abbrev CodeClass (q D : ℕ) := Quotient (orbitRelation q D)
noncomputable def codeCount (q D : ℕ) := Nat.card (CodeClass q D)

end CharacterCode

/-- In dimension d, the number of classes with normalized volume at most v
is asymptotic to (number of labeled abelian laws)/(v!)² times d^(v-1). -/
theorem main : ∀ v : ℕ, 0 < v → (∀ d : ℕ, (classes d v).Finite) ∧
    Tendsto (fun d : ℕ => ((classes d v).ncard : ℝ) / ((d : ℝ) + 1) ^ (v-1))
      atTop (𝓝 ((lawCount v : ℝ) / (v.factorial : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_394854
