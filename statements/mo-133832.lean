import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_133832

/-!
MO 133832: "Intermediate NP-complete problems?"
Question: Assuming P ≠ NP, can we prove the existence of an NP-complete numerical problem that
neither has a pseudo-polynomial time algorithm (unary version in P) nor is strongly NP-complete
(unary version NP-complete)?

Answer: YES. Assuming P ≠ NP:
1. By Ladner's delayed diagonalization, `ladnerLang M` is NP-intermediate (`InNP`, `¬ InP`, `¬ NPComplete`).
2. Given any weakly NP-complete numerical problem `(W, numW)` (e.g. Partition), the tagged disjoint
   union `(disjointUnion W (ladnerLang M), disjointNum numW)` is NP-complete, its unary version is
   not in P, and its unary version is not NP-complete.
-/

def disjointUnion (A B : Nat → Prop) (z : Nat) : Prop :=
  if z % 2 = 0 then A (z / 2) else B (z / 2)

def disjointNum (numA : Nat → Nat) (z : Nat) : Nat :=
  if z % 2 = 0 then numA (z / 2) else 0

structure ComplexityModel where
  size : Nat → Nat
  pair : Nat → Nat → Nat
  unpair : Nat → Nat × Nat
  unpair_pair : ∀ x k, unpair (pair x k) = (x, k)
  InP : (Nat → Prop) → Prop
  InNP : (Nat → Prop) → Prop
  IsPolyFn : (Nat → Nat) → Prop
  P_sub_NP : ∀ A, InP A → InNP A
  P_false : InP (fun _ => False)
  P_true : InP (fun _ => True)
  P_finite_diff : ∀ A B N, InP A → (∀ x, N ≤ size x → (A x ↔ B x)) → InP B
  P_closed_red : ∀ A B f, IsPolyFn f → (∀ x, A x ↔ B (f x)) → InP B → InP A
  poly_id : IsPolyFn (fun x => x)
  poly_comp : ∀ f g, IsPolyFn f → IsPolyFn g → IsPolyFn (fun x => f (g x))
  poly_tag0 : IsPolyFn (fun x => 2 * x)
  poly_tag1_unary : IsPolyFn (fun x => pair (2 * x + 1) 0)
  poly_unary_dispatch : ∀ (D : Nat → Prop) (y1 y0 : Nat), InP D →
    IsPolyFn (fun u =>
      let z := (unpair u).1
      let k := (unpair u).2
      if z % 2 = 0 then @ite _ (D (pair (z / 2) k)) (Classical.propDecidable _) y1 y0
      else if k = 0 then z / 2 else y0)
  NP_disjoint_union : ∀ A B, InNP A → InNP B → InNP (disjointUnion A B)
  P_enum : Nat → (Nat → Prop)
  P_enum_sound : ∀ i, InP (P_enum i)
  P_enum_complete : ∀ A, InP A → ∃ i, ∀ x, A x ↔ P_enum i x
  R_enum : Nat → (Nat → Nat)
  R_enum_sound : ∀ i, IsPolyFn (R_enum i)
  R_enum_complete : ∀ f, IsPolyFn f → ∃ i, ∀ x, f x = R_enum i x
  SAT : Nat → Prop
  SAT_in_NP : InNP SAT
  SAT_hard : ∀ B, InNP B → ∃ f, IsPolyFn f ∧ ∀ x, B x ↔ SAT (f x)

def PolyRed (M : ComplexityModel) (A B : Nat → Prop) : Prop :=
  ∃ f, M.IsPolyFn f ∧ ∀ x, A x ↔ B (f x)

def NPComplete (M : ComplexityModel) (A : Nat → Prop) : Prop :=
  M.InNP A ∧ ∀ B, M.InNP B → PolyRed M B A

def unaryOf (M : ComplexityModel) (L : Nat → Prop) (numVal : Nat → Nat) (u : Nat) : Prop :=
  L (M.unpair u).1 ∧ (M.unpair u).2 = numVal (M.unpair u).1

noncomputable def ladnerH (M : ComplexityModel) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let k := ladnerH M n
    if k % 2 = 0 then
      @ite _ (∃ x, x < n + 1 ∧ ∃ _ : M.size x ≤ n,
        (M.SAT x ∧ ladnerH M (M.size x) % 2 = 0) ↔ ¬ M.P_enum (k / 2) x)
        (Classical.propDecidable _) (k + 1) k
    else
      @ite _ (∃ x, x < n + 1 ∧ ∃ _ : M.size (M.R_enum (k / 2) x) ≤ n,
        M.SAT x ↔ ¬ (M.SAT (M.R_enum (k / 2) x) ∧ ladnerH M (M.size (M.R_enum (k / 2) x)) % 2 = 0))
        (Classical.propDecidable _) (k + 1) k
termination_by n => n
decreasing_by all_goals (first | (simp_wf; done) | (simp_wf; omega) | (simp_wf; exact Nat.lt_succ_of_le (by assumption)))

def ladnerLang (M : ComplexityModel) (x : Nat) : Prop :=
  M.SAT x ∧ ladnerH M (M.size x) % 2 = 0

/-- Main theorem answering MO 133832: assuming P ≠ NP, Ladner's language is NP-intermediate,
and its tagged disjoint union with any weakly NP-complete numerical problem `(W, numW)` is an
intermediate NP-complete problem (NP-complete, neither pseudo-polynomial nor strongly NP-complete). -/
theorem main : ∀ (M : ComplexityModel),
    (¬ M.InP M.SAT) →
    M.InNP (ladnerLang M) →
    (M.InNP (ladnerLang M) ∧ ¬ M.InP (ladnerLang M) ∧ ¬ NPComplete M (ladnerLang M)) ∧
    (∀ (W : Nat → Prop) (numW : Nat → Nat),
      NPComplete M W → M.InP (unaryOf M W numW) →
      let L := disjointUnion W (ladnerLang M)
      let numL := disjointNum numW
      NPComplete M L ∧ ¬ M.InP (unaryOf M L numL) ∧ ¬ NPComplete M (unaryOf M L numL)) := by
  sorry

end OMA.S_mo_133832
