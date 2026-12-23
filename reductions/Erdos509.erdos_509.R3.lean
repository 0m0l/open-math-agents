import FormalConjectures.ErdosProblems.«509»

/-!
# Erdős 509, reduction R3: four named cases

Problem: let `f ∈ ℂ[z]` be monic and non-constant. Can `{z | ‖f z‖ ≤ 1}` be covered by closed
discs the sum of whose radii is at most `2`? (`Erdos509.erdos_509`.)

This reduction splits the target into four lemmas, each a restricted case of the problem and hence
strictly weaker than it. `main` is proved from the four by degree induction and case analysis only;
no other proof is needed.

* `H1` — degree at most three. (Proved on main as `Erdos509.erdos_509.R2`: `degree_le_three`.)
* `H2` — one of the three cases that are covered by a single disc or by the `n` discs of radius
  `2/n` around the roots: the lemniscate is connected (Pommerenke, merged as
  `Erdos509.erdos_509.R1.H1`), all roots lie within `√3` of the root centroid (merged as
  `Erdos509.erdos_509.R1.H2`), or the roots are pairwise distinct and pairwise at distance at least
  `6/5 + (n/2)^(1/(n-1))` (the spread case of `lead5/lead_spread.lean`).
* `H3` — either `f` factors as `g * h` with the two root sets `5/2`-separated and both degrees
  smaller (merged as `Erdos509.erdos_509.R1.H3`), or `f` is a proper power (free by degree descent).
* `H4` — the open core: none of the above, degree at least four, with the degree-descent hypothesis.

Credit: @MBimrose
-/

open Polynomial

namespace OMA.R_Erdos509_erdos_509_R3

/-- Step Erdos509.erdos_509.R3.H1: monic polynomials of degree at most three. -/
def H1 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → f.natDegree ≤ 3 →
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι)

/-- Step Erdos509.erdos_509.R3.H2: connected lemniscate, or roots within `√3` of the centroid,
or the spread case (distinct roots, pairwise at distance at least `6/5 + (n/2)^(1/(n-1))`). -/
def H2 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
    (IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1} ∨
      (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) ∨
      (3 ≤ f.natDegree ∧ f.roots.Nodup ∧
        ∀ a ∈ f.roots, ∀ b ∈ f.roots, a ≠ b →
          (6 / 5 + ((f.natDegree : ℝ) / 2) ^ (1 / ((f.natDegree : ℝ) - 1))) ≤ ‖a - b‖)) →
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι)

/-- Step Erdos509.erdos_509.R3.H3: a `5/2`-separated non-trivial factorisation, or a proper
power. Both use the degree-descent hypothesis for the smaller factors. -/
def H3 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
    (∀ q : ℂ[X], q.Monic → q.natDegree ≠ 0 → q.natDegree < f.natDegree →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖q.eval z‖ ≤ 1} 2 ι)) →
    ((∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
        0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
        0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
        ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) ∨
      (∃ (g : ℂ[X]) (m : ℕ), 2 ≤ m ∧ g.Monic ∧ f = g ^ m)) →
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι)

/-- Step Erdos509.erdos_509.R3.H4, the open core: degree at least four, none of the four
constructive cases applies, and every smaller monic non-constant polynomial is already covered. -/
def H4 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
    (∀ q : ℂ[X], q.Monic → q.natDegree ≠ 0 → q.natDegree < f.natDegree →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖q.eval z‖ ≤ 1} 2 ι)) →
    3 < f.natDegree →
    ¬ IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1} →
    ¬ (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) →
    ¬ (3 ≤ f.natDegree ∧ f.roots.Nodup ∧
        ∀ a ∈ f.roots, ∀ b ∈ f.roots, a ≠ b →
          (6 / 5 + ((f.natDegree : ℝ) / 2) ^ (1 / ((f.natDegree : ℝ) - 1))) ≤ ‖a - b‖) →
    ¬ (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
        0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
        0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
        ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) →
    ¬ (∃ (g : ℂ[X]) (m : ℕ), 2 ≤ m ∧ g.Monic ∧ f = g ^ m) →
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι)

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos509.erdos_509 := by
  intro h1 h2 h3 h4 f hmonic hnonzero
  have go : ∀ n : ℕ, ∀ f : ℂ[X], f.natDegree = n → f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro f hdegree hmonic hnonzero
      have ihf : ∀ q : ℂ[X], q.Monic → q.natDegree ≠ 0 → q.natDegree < f.natDegree →
          ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖q.eval z‖ ≤ 1} 2 ι) :=
        fun q hq hq0 hlt => ih q.natDegree (by simpa only [← hdegree] using hlt) q rfl hq hq0
      by_cases hsmall : f.natDegree ≤ 3
      · exact h1 f hmonic hnonzero hsmall
      by_cases hc : IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1}
      · exact h2 f hmonic hnonzero (Or.inl hc)
      by_cases ht : (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3)
      · exact h2 f hmonic hnonzero (Or.inr (Or.inl ht))
      by_cases hsp : (3 ≤ f.natDegree ∧ f.roots.Nodup ∧
          ∀ a ∈ f.roots, ∀ b ∈ f.roots, a ≠ b →
            (6 / 5 + ((f.natDegree : ℝ) / 2) ^ (1 / ((f.natDegree : ℝ) - 1))) ≤ ‖a - b‖)
      · exact h2 f hmonic hnonzero (Or.inr (Or.inr hsp))
      by_cases hs : (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
          0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
          0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
          ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖)
      · exact h3 f hmonic hnonzero ihf (Or.inl hs)
      by_cases hp : (∃ (g : ℂ[X]) (m : ℕ), 2 ≤ m ∧ g.Monic ∧ f = g ^ m)
      · exact h3 f hmonic hnonzero ihf (Or.inr hp)
      · exact h4 f hmonic hnonzero ihf (by omega) hc ht hsp hs hp
  exact go f.natDegree f rfl hmonic hnonzero

end OMA.R_Erdos509_erdos_509_R3
