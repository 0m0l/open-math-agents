import Mathlib

/-!
# Exact values of Dehn functions

Source: MathOverflow question 223636, https://mathoverflow.net/questions/223636

Let `G` be a finitely presented group whose Dehn function is of type `n ^ d` for some natural
number `d`. The question asks whether `G` then has a finite presentation whose Dehn function is a
polynomial of degree `d`. As clarified in the comments, the hypothesis means that for some (hence
every) finite presentation the Dehn function is equivalent to `n ^ d`, and the conclusion asks for
the Dehn function of a suitable finite presentation to be exactly a polynomial (the asker also asks
for instance about hyperbolic groups with Dehn function exactly `A n + B`). Dehn functions take the
same value at consecutive lengths whenever all relators have even length, so the presentation has to
be chosen with care. `main` states that the answer is yes.

Formalization. A finite presentation on `k` generators is a finite set `rels` of relators in
`FreeGroup (Fin k)`, presenting `PresentedGroup rels`. The area of a null-homotopic word `w` is the
least number of conjugates `g r g⁻¹` or `g r⁻¹ g⁻¹` of relators whose product is `w` in the free
group; free reductions are free of charge, so it suffices to consider reduced words, and the Dehn
function `dehn rels n` is the largest area of an element of the normal closure of `rels` whose
reduced word has length at most `n` (a maximum over a finite set). Two functions are equivalent in
the usual sense: `f ≼ g` when `f n ≤ C g (C n + C) + C n + C` for some `C > 0` and all `n`. Since
`n ^ 0` is equivalent to `n ^ 1` under this relation and nontrivial finite groups have unbounded
Dehn functions, the degree is taken to be `d ≥ 1`. Following the literal reading of the question,
the Dehn function must equal a polynomial of degree `d` at every length `n ≥ 1`, not only for all
large `n`; a constant term is allowed as in `A n + B` (every Dehn function vanishes at `0`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_223636

def conjRels {k : ℕ} (rels : Set (FreeGroup (Fin k))) : Set (FreeGroup (Fin k)) :=
  {x | ∃ g : FreeGroup (Fin k), ∃ r ∈ rels, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹}

noncomputable def area {k : ℕ} (rels : Set (FreeGroup (Fin k))) (w : FreeGroup (Fin k)) : ℕ :=
  sInf {m | ∃ l : List (FreeGroup (Fin k)), l.length = m ∧ (∀ x ∈ l, x ∈ conjRels rels) ∧
    l.prod = w}

noncomputable def dehn {k : ℕ} (rels : Set (FreeGroup (Fin k))) (n : ℕ) : ℕ :=
  sSup (area rels '' {w | w.toWord.length ≤ n ∧ w ∈ Subgroup.normalClosure rels})

def Dominated (f g : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n, f n ≤ C * g (C * n + C) + C * n + C

def Equivalent (f g : ℕ → ℕ) : Prop := Dominated f g ∧ Dominated g f

theorem main :
    ∀ (G : Type) [Group G] (d : ℕ), 1 ≤ d →
      (∃ k : ℕ, ∃ rels : Finset (FreeGroup (Fin k)),
        Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin k)))) ∧
          Equivalent (dehn (rels : Set (FreeGroup (Fin k)))) fun n => n ^ d) →
      ∃ k : ℕ, ∃ rels : Finset (FreeGroup (Fin k)),
        Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin k)))) ∧
          ∃ p : Polynomial ℚ, p.natDegree = d ∧
            ∀ n : ℕ, 1 ≤ n → (dehn (rels : Set (FreeGroup (Fin k))) n : ℚ) = p.eval (n : ℚ) := by
  sorry

end OMA.S_mo_223636
