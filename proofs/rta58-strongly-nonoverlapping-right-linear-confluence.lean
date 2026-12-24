import OMAStatements.S_rta58_strongly_nonoverlapping_right_linear_confluence
import Mathlib
-- Upstream: lefttosolve statements/rta58-strongly-nonoverlapping-right-linear-confluence.lean (declaration OMA.S_rta58_strongly_nonoverlapping_right_linear_confluence.main)
-- Credit: @TataSatyaPratheek
-- Idea: the formalisation allows right-hand sides with variables absent from the left-hand side; the single
-- rule c → x (c a constant) is strongly non-overlapping and right-linear, but c rewrites to the distinct normal forms x and y.

namespace OMA.Rta58Disproof

open OMA.S_rta58_strongly_nonoverlapping_right_linear_confluence

abbrev T := Term 1 (fun _ => 0)

def c : T := .app 0 (fun i => Fin.elim0 i)

def R : Set (T × T) := {(c, .var 0)}

lemma memR {l r : T} (h : (l, r) ∈ R) : l = c ∧ r = .var 0 := by
  simpa [R] using h

lemma noOverlap : ¬ Overlap R := by
  rintro ⟨l₁, r₁, l₂, r₂, u, σ₁, σ₂, h1, h2, hsub, _, hne⟩
  obtain ⟨rfl, rfl⟩ := memR h1
  obtain ⟨rfl, rfl⟩ := memR h2
  apply hne
  refine ⟨rfl, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, linear c = .app 0 a := ⟨_, rfl⟩
  rw [ha] at hsub ⊢
  cases hsub with
  | refl => rfl
  | arg h => rename_i i; exact Fin.elim0 i

lemma rightLin : RightLinear R := by
  intro l r h
  obtain ⟨rfl, rfl⟩ := memR h
  simp [varList]

lemma nf (n : ℕ) (v : T) (hv : Relation.ReflTransGen (Step R) (.var n) v) : v = .var n := by
  induction hv with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    cases hs with
    | root h =>
      obtain ⟨l, r, σ, hl, h1, _⟩ := h
      obtain ⟨rfl, rfl⟩ := memR hl
      simp [c, subst] at h1

lemma step1 (n : ℕ) : Relation.ReflTransGen (Step R) c (.var n) := by
  refine Relation.ReflTransGen.single (Step.root ⟨c, .var 0, fun _ => .var n, rfl, ?_, rfl⟩)
  simp only [c, subst]
  congr
  funext i
  exact Fin.elim0 i

end OMA.Rta58Disproof

open OMA.S_rta58_strongly_nonoverlapping_right_linear_confluence in
theorem OMA.disproof : ¬ (type_of% @OMA.S_rta58_strongly_nonoverlapping_right_linear_confluence.main) := by
  intro h
  obtain ⟨v, h1, h2⟩ := h 1 (fun _ => 0) OMA.Rta58Disproof.R OMA.Rta58Disproof.noOverlap
    OMA.Rta58Disproof.rightLin OMA.Rta58Disproof.c (.var 0) (.var 1)
    (OMA.Rta58Disproof.step1 0) (OMA.Rta58Disproof.step1 1)
  have e1 := OMA.Rta58Disproof.nf 0 v h1
  have e2 := OMA.Rta58Disproof.nf 1 v h2
  rw [e1] at e2
  cases e2
