import Mathlib

/- Simplicial presentation of strict n-groupoids: Dakin's simplicial
T-complexes of rank ≤ n (Ashley, T-complexes and crossed complexes;
Strong, arXiv:2405.04780, Def. 2.5). The underlying simplicial set is
the nerve in this presentation. Grade the disjoint union of levels by
NUMBER OF VERTICES, including one formal empty simplex. Operations
outside the indicated grades are irrelevant. -/
namespace OMA.S_mo_59545

structure Ops (A : Type) where
  cell : ℕ → A → Prop
  thin : A → Prop
  d : ℕ → A → A
  s : ℕ → A → A

structure Laws {A : Type} (X : Ops A) : Prop where
  face : ∀ {k x}, X.cell k x → ∀ i, i < k → X.cell (k-1) (X.d i x)
  degen : ∀ {k x}, X.cell k x → ∀ i, i < k →
    X.cell (k+1) (X.s i x) ∧ X.thin (X.s i x)
  dd : ∀ {k x}, X.cell k x → ∀ i j, i < j → j < k →
    X.d i (X.d j x) = X.d (j-1) (X.d i x)
  dsL : ∀ {k x}, X.cell k x → ∀ i j, i < j → j < k →
    X.d i (X.s j x) = X.s (j-1) (X.d i x)
  ds : ∀ {k x}, X.cell k x → ∀ j, j < k →
    X.d j (X.s j x) = x ∧ X.d (j+1) (X.s j x) = x
  dsR : ∀ {k x}, X.cell k x → ∀ i j, j < i → i < k →
    X.d (i+1) (X.s j x) = X.s j (X.d i x)
  ss : ∀ {k x}, X.cell k x → ∀ i j, i ≤ j → j < k →
    X.s i (X.s j x) = X.s (j+1) (X.s i x)
  horn : ∀ k, 2 ≤ k → ∀ r, r < k → ∀ f : ℕ → A,
    (∀ i, i < k → i ≠ r → X.cell (k-1) (f i)) →
    (∀ i j, i < j → j < k → i ≠ r → j ≠ r →
      X.d i (f j) = X.d (j-1) (f i)) →
    ∃! x, X.cell k x ∧ X.thin x ∧ ∀ i, i < k → i ≠ r → X.d i x = f i
  close : ∀ {k x}, X.cell k x → 2 ≤ k → X.thin x → ∀ r, r < k →
    (∀ i, i < k → i ≠ r → X.thin (X.d i x)) → X.thin (X.d r x)

structure Strict {A : Type} (n : ℕ) (X : Ops A) : Prop extends Laws X where
  empty : ∃! x, X.cell 0 x
  graded : ∀ {i j x}, X.cell i x → X.cell j x → i = j
  vertices : ∀ {x}, X.cell 1 x → ¬ X.thin x
  rank : ∀ {k x}, X.cell k x → n+1 < k → X.thin x

/- A list l of distinct natural-number labels presents an ordered finite set.
A word w ⊆ l is an arbitrary vertex map into l, in source order.
R l x w is its pullback. Identity, substitution, deletion and duplication
express extension to all finite-set maps agreeing with every simplicial
generator. Bijective words give the symmetric actions. For ΔS and ΔH
take the underlying vertex map (forget fibre orders and signs); composition
projects to substitution, so signs can act trivially. -/
def Extension {A : Type} (X : Ops A) (R : List ℕ → A → List ℕ → A) : Prop :=
  ∀ (l : List ℕ), l.Nodup → ∀ x, X.cell l.length x →
    R l x l = x ∧
    ∀ w : List ℕ, w ⊆ l →
      X.cell w.length (R l x w) ∧
      (∀ i, i < w.length → R l x (w.eraseIdx i) = X.d i (R l x w)) ∧
      (∀ (p q : List ℕ) a, w = p ++ a :: q →
        R l x (p ++ a :: a :: q) = X.s p.length (R l x w)) ∧
      (∀ (m : List ℕ), m.Nodup → ∀ f : ℕ → ℕ, m.map f = w →
        ∀ v : List ℕ, v ⊆ m → R m (R l x w) v = R l x (v.map f))


theorem main : ∀ (n : ℕ) (A : Type) (X : Ops A), Strict n X →
    ∃ R, Extension X R := by sorry
end OMA.S_mo_59545
