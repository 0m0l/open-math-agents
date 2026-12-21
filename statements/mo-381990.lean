import Mathlib

/-!
# Dimension of signed root-to-leaf sums

Source: https://mathoverflow.net/questions/381990

A rooted tree is encoded by its parent map, which fixes the root and whose
iterations take each vertex to the root. Labels are signed basis letters.
The term `r` in the question is the maximal size of an admissible packing.
For positive `k`, the proposed bound means that some packing has size at
least `m/k - dim`; below we multiply this inequality by `k`.
-/
namespace OMA.S_mo_381990

structure Tree (n s : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  label : Fin n → Fin s
  plus : Fin n → Bool

def up {n s : ℕ} (T : Tree n s) : ℕ → Fin n → Fin n
  | 0, v => v
  | i+1, v => T.parent (up T i v)

def valid {n s : ℕ} (T : Tree n s) : Prop :=
  T.parent T.root = T.root ∧ ∀ v, up T n v = T.root

def leaf {n s : ℕ} (T : Tree n s) (v : Fin n) : Prop :=
  ∀ x, x ≠ T.root → T.parent x ≠ v

instance {n s : ℕ} (T : Tree n s) (v : Fin n) : Decidable (leaf T v) := by
  unfold leaf
  infer_instance

def leafCount {n s : ℕ} (T : Tree n s) : ℕ := (Finset.univ.filter (leaf T)).card

def uses {n s : ℕ} (T : Tree n s) (j : Fin s) : ℕ :=
  (Finset.univ.filter (fun x => x ≠ T.root ∧ T.label x = j)).card

def entry {n s : ℕ} (T : Tree n s) (v : Fin n) (j : Fin s) : ℚ :=
  ∑ i ∈ Finset.range n,
    let x := up T i v
    if x ≠ T.root ∧ T.label x = j then (if T.plus x then 1 else -1) else 0

noncomputable def dimension {n s : ℕ} (T : Tree n s) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ {f : Fin s → ℚ | ∃ v, leaf T v ∧ f = entry T v})

def adj {n s : ℕ} (T : Tree n s) (a b : Fin n) : Prop :=
  (a ≠ T.root ∧ T.parent a = b) ∨ (b ≠ T.root ∧ T.parent b = a)

def edgeLabel {n s : ℕ} (T : Tree n s) (a b : Fin n) : Fin s :=
  if T.parent a = b then T.label a else T.label b

structure Path (n : ℕ) where
  length : ℕ
  atVertex : Fin (length+1) → Fin n

def interior {n : ℕ} (P : Path n) (i : Fin (P.length+1)) : Prop :=
  0 < i.val ∧ i.val < P.length

def repeated {n s : ℕ} (T : Tree n s) (P : Path n) : Prop :=
  Function.Injective P.atVertex ∧
  (∀ i : Fin P.length, adj T (P.atVertex i.castSucc) (P.atVertex i.succ)) ∧
  ∃ i j : Fin P.length, i ≠ j ∧
    edgeLabel T (P.atVertex i.castSucc) (P.atVertex i.succ) =
      edgeLabel T (P.atVertex j.castSucc) (P.atVertex j.succ)

def ancestor {n s : ℕ} (T : Tree n s) (a b : Fin n) : Prop :=
  ∃ k : Fin (n+1), up T k.val b = a

def apart {n s : ℕ} (T : Tree n s) (P Q : Path n) : Prop :=
  ∀ i j, P.atVertex i ≠ Q.atVertex j ∧
    (interior P i → ¬ ancestor T (P.atVertex i) (Q.atVertex j)) ∧
    (interior Q j → ¬ ancestor T (Q.atVertex j) (P.atVertex i))

theorem main : ∀ (n s k : ℕ) (T : Tree n s), 0 < k → valid T →
    (∀ j, uses T j ≤ k) → ∃ P : List (Path n),
      (∀ p ∈ P, repeated T p) ∧ P.Pairwise (apart T) ∧
      leafCount T ≤ k * (dimension T + P.length) := by
  sorry

end OMA.S_mo_381990
