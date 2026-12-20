import Mathlib

/-!
Source: https://mathoverflow.net/questions/469530

In the complex type A degenerate affine Hecke algebra, let (T,S,R) be
standard Young tableaux whose shapes form two successive covers in dominance
order. For all polynomials (P,Q) in the dots, does there exist a polynomial
(F) in the dots such that (e_T P e_S Q e_R = e_T F e_R)?

We state the identity in all complex algebras equipped with elements satisfying
the defining presentation. This is equivalent to the assertion in the presented
algebra itself, by its universal property. The use of the subalgebra generated
by the commuting dots represents exactly their complex polynomials. The Young
idempotents are the joint Jucys–Murphy spectral projectors. Dot and box indices
start at zero. The presentation with (n+1) dots includes every positive rank.
-/

namespace OMA.S_mo_469530

abbrev Shape (n : ℕ) := Fin (n + 1) → Fin (n + 2)
abbrev Tableau (n : ℕ) := Fin (n + 1) → Fin (n + 1) × Fin (n + 1)

def IsPartition {n : ℕ} (lam : Shape n) : Prop :=
  (∀ i j, i ≤ j → lam j ≤ lam i) ∧ (∑ i, (lam i).val) = n + 1

def IsTableau {n : ℕ} (lam : Shape n) (T : Tableau n) : Prop :=
  (∀ i, (T i).2.val < (lam (T i).1).val) ∧
  (∀ r c : Fin (n + 1), c.val < (lam r).val → ∃ i, T i = (r, c)) ∧
  (∀ i j, (T i).1 ≤ (T j).1 → (T i).2 ≤ (T j).2 → i ≤ j)

def rowSum {n : ℕ} (lam : Shape n) (k : Fin (n + 1)) : ℕ :=
  ∑ i : Fin (n + 1), if i ≤ k then (lam i).val else 0

def DomLT {n : ℕ} (lam μ : Shape n) : Prop :=
  (∀ k, rowSum lam k ≤ rowSum μ k) ∧ ∃ k, rowSum lam k < rowSum μ k

def Covers {n : ℕ} (lam μ : Shape n) : Prop :=
  DomLT lam μ ∧ ∀ ν : Shape n, IsPartition ν → DomLT lam ν → DomLT ν μ → False

def nextDot {n : ℕ} (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

def crossTerm {n : ℕ} {A : Type} [Ring A] (i : Fin n) (j : Fin (n + 1)) : A :=
  if j = i.castSucc then 1 else if j = i.succ then -1 else 0

structure IsHecke {n : ℕ} {A : Type} [Ring A]
    (s : Fin n → A) (x : Fin (n + 1) → A) : Prop where
  dots : ∀ i j, x i * x j = x j * x i
  square : ∀ i, s i * s i = 1
  braid : ∀ i j, j.val = i.val + 1 → s i * s j * s i = s j * s i * s j
  distant : ∀ i j, i.val + 1 < j.val → s i * s j = s j * s i
  cross : ∀ i j, s i * x j = x (nextDot i j) * s i + crossTerm i j

def jucys {n : ℕ} {A : Type} [Ring A] (s : Fin n → A) : ℕ → A
  | 0 => 0
  | i + 1 => if hi : i < n then
      s ⟨i, hi⟩ * jucys s i * s ⟨i, hi⟩ + s ⟨i, hi⟩
    else 0

def content {n : ℕ} (T : Tableau n) (i : Fin (n + 1)) : ℤ :=
  (↑(T i).2.val : ℤ) - ↑(T i).1.val

def priorLength {n : ℕ} (T : Tableau n) (i r : Fin (n + 1)) : ℕ :=
  (List.finRange (n + 1)).countP fun j => j < i && (T j).1 == r

def otherContents {n : ℕ} (T : Tableau n) (i : Fin (n + 1)) : List ℤ :=
  let rows := (List.finRange (n + 1)).filter fun r =>
    r.val == 0 || priorLength T i (r - 1) > priorLength T i r
  (rows.map fun r => (priorLength T i r : ℤ) - r.val).filter (· != content T i)

noncomputable def young {n : ℕ} {K A : Type} [Field K] [Ring A] [Algebra K A]
    (s : Fin n → A) (T : Tableau n) : A :=
  ((List.finRange (n + 1)).map fun i =>
    ((otherContents T i).map fun d =>
      algebraMap K A ((↑(content T i - d) : K)⁻¹) *
        (jucys s i.val - (d : A))).prod).prod

theorem main :
    ∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A]
      (s : Fin n → A) (x : Fin (n + 1) → A), IsHecke s x →
    ∀ (lam μ ν : Shape n) (T S R : Tableau n),
      IsPartition lam → IsPartition μ → IsPartition ν →
      IsTableau lam T → IsTableau μ S → IsTableau ν R →
      Covers lam μ → Covers μ ν →
    ∀ (P Q : Algebra.adjoin ℂ (Set.range x)),
    ∃ F : Algebra.adjoin ℂ (Set.range x),
      young (K := ℂ) s T * (P : A) * young (K := ℂ) s S * (Q : A) * young (K := ℂ) s R =
      young (K := ℂ) s T * (F : A) * young (K := ℂ) s R := by
  sorry

end OMA.S_mo_469530
