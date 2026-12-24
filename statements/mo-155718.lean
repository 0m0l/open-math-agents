import Mathlib.Order.Basic

/-!
Source: https://mathoverflow.net/questions/155718
Credit: @Kay0k1

Collection obstruction for recursive approximations over a possibly
nonstandard stage order. R i w u is a bounded test and L i s is the
least candidate w surviving all tests up to s (the search can use a
fresh default above s). We state the search interface explicitly:
a true witness bounds the search once reached, a bounded search result
passes the tests, and the search stabilizes to a true witness in each
column. The latter is the usual pointwise least-witness argument. We
also isolate bounded induction for propagating an unchanged value.

The Boolean change pulses approximate the zero path, isolated even
in the tree of all-zero strings. Prefix stabilization of these pulses
is equivalent to simultaneous attainment of the least eventual values,
and to jointly bounding those values and the refutations of all smaller
candidates. It implies collection of witnesses. Collection of times
for the individual eventual equalities suffices for every approximation.
This separates a property of a given approximation from existence of
some approximation (the zero path also has a constant one). This is
not a counterexample to existence for the edited complexity tree.
-/

namespace OMA.S_mo_155718
variable {M : Type} [LinearOrder M]

def Nice (a : M → M → Bool) (b : M → Bool) :=
  ∀ n, ∃ t, ∀ s ≥ t, ∀ i < n, a i s = b i

def Collect (P : M → M → M → Prop) :=
  ∀ n : M, ∃ b : M, ∀ i < n, ∃ w ≤ b, ∀ u, P i w u

def Pulse (next : M → M) (L : M → M → M) (i s : M) : Bool :=
  if L i (next s) = L i s then false else true

theorem main :
    ∀ (M : Type) [LinearOrder M] (next : M → M) (R : M → M → M → Prop)
      (L : M → M → M) (v : M → M),
    (∀ s, s ≤ next s) →
    (∀ i t, (∀ s ≥ t, L i (next s) = L i s) → ∀ s ≥ t, L i s = L i t) →
    (∀ i s, L i s ≤ next s) →
    (∀ i, ∀ u, R i (v i) u) →
    (∀ i, ∃ t, ∀ s ≥ t, L i s = v i) →
    (∀ i s t, s ≤ t → L i s ≤ L i t) →
    (∀ i s w, w < L i s → ∃ u ≤ s, ¬ R i w u) →
    (∀ i s u, L i s ≤ s → u ≤ s → R i (L i s) u) →
    (∀ i s, L i s ≤ v i) →
    (∀ i, ∃ t, ∀ s ≥ t, Pulse next L i s = false) ∧
    (Nice (Pulse next L) (fun _ => false) ↔
      ∀ n, ∃ t, ∀ i < n, L i t = v i) ∧
    (Nice (Pulse next L) (fun _ => false) ↔
      ∀ n, ∃ t, ∀ i < n, v i ≤ t ∧ ∀ w < v i, ∃ u ≤ t, ¬ R i w u) ∧
    (Nice (Pulse next L) (fun _ => false) → Collect R) ∧
    (∀ (a : M → M → Bool) (b : M → Bool),
      Collect (fun i w u => w ≤ u → a i u = b i) → Nice a b) := by
  sorry

end OMA.S_mo_155718
