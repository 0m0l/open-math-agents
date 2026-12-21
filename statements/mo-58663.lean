import Mathlib

/-!
# Sparse integration with dependent and independent coordinates
Source: https://mathoverflow.net/questions/58663
Credit: @seionwon

For an unknown joint law, a coordinate bijection with the test function
transported preserves the empirical estimate pointwise. Universal unbiasedness
forces the mean over sample orderings to equal the ordinary estimate, giving
an exact squared-error comparison. For a list of q prescribed observables,
at most q+1 weighted original observations reproduce every empirical integral.

When two coordinate blocks are independent, conditional on their two
unordered sample lists the pairing is uniform. The matrix H evaluates the
test on all cross pairs. The last identity quantifies exactly the gain from
using the product of the empirical marginals. It includes general test
functions, including interactions between the blocks.

For arbitrary dependent block pairs the final formula gives the exact bias
and risk of mixing the ordinary estimate with off-diagonal recombinations.
The finite population model allows arbitrary tables and sample size.
-/

open Finset
namespace OMA.S_mo_58663

abbrev Point (d : ℕ) := Fin d → ℝ

noncomputable def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i)/(Fintype.card I:ℝ)

def finiteUnbiased {X : Type} {n : ℕ} (φ : X → ℝ) (T : (Fin (n+1) → X) → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J] (v : J → X),
    avg (fun a : Fin (n+1) → J => T (fun i => v (a i))) = avg (fun j => φ (v j))

noncomputable def crossMean {m : ℕ} (H : Fin m → Fin m → ℝ) : ℝ :=
  avg fun i => avg fun j => H i j

noncomputable def paired {m : ℕ} (H : Fin m → Fin m → ℝ) (p : Equiv.Perm (Fin m)) : ℝ :=
  avg fun i => H i (p i)

noncomputable def interaction {m : ℕ} (H : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  H i j - avg (H i) - avg (fun k => H k j) + crossMean H

/-- Uniform finite population of genuinely paired observations. H i j is the
test on the first block from observation i and the second from j. -/
abbrev PairTable (b : ℕ) := Fin (b+1) → Fin (b+1) → ℝ
abbrev DistinctPositions (m : ℕ) := {s : Fin m × Fin m // s.1 ≠ s.2}

noncomputable def jointMean {b : ℕ} (H : PairTable b) := avg (fun i => H i i)
noncomputable def symTest {b : ℕ} (H : PairTable b) (i j : Fin (b+1)) := (H i j+H j i)/2
noncomputable def projection {b : ℕ} (H : PairTable b) (i : Fin (b+1)) :=
  avg (symTest H i)-crossMean H
noncomputable def residual {b : ℕ} (H : PairTable b) (i j : Fin (b+1)) :=
  symTest H i j-crossMean H-projection H i-projection H j
noncomputable def linearTerm {b : ℕ} (H : PairTable b) (η : ℝ) (i : Fin (b+1)) :=
  (1-η)*(H i i-jointMean H)+2*η*projection H i
noncomputable def blend {b m : ℕ} (H : PairTable b) (η : ℝ) (x : Fin m → Fin (b+1)) :=
  (1-η)*avg (fun i => H (x i) (x i))+
    η*avg (fun s : DistinctPositions m => symTest H (x s.val.1) (x s.val.2))

theorem main :
    (∀ d n (M : Point d ≃ Point d) (φ : Point d → ℝ) (x : Fin (n+1) → Point d),
      avg (fun i => (φ ∘ M.symm) (M (x i)))=avg (fun i => φ (x i))) ∧
    (∀ d n q (x : Fin (n+1) → Point d) (φ : Point d → Fin q → ℝ),
      ∃ k : ℕ, k ≤ q+1 ∧ ∃ (s : Fin k → Fin (n+1)) (w : Fin k → ℝ),
        (∀ j, 0 < w j) ∧ (∑ j, w j)=1 ∧
        ∀ t, (∑ j, w j*φ (x (s j)) t)=avg (fun i => φ (x i) t)) ∧
    (∀ d n (φ : Point d → ℝ) (T : (Fin (n+1) → Point d) → ℝ), finiteUnbiased φ T →
      ∀ (x : Fin (n+1) → Point d) (a : ℝ),
      let v := avg (fun i => φ (x i))
      avg (fun p : Equiv.Perm (Fin (n+1)) => (T (x ∘ p)-a)^2) =
        (v-a)^2 + avg (fun p : Equiv.Perm (Fin (n+1)) => (T (x ∘ p)-v)^2)) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ (H : Fin m → Fin m → ℝ) (a : ℝ),
      avg (fun p : Equiv.Perm (Fin m) => (paired H p-a)^2) =
        (crossMean H-a)^2 +
        (∑ i, ∑ j, (interaction H i j)^2)/((m:ℝ)^2*((m:ℝ)-1))) ∧
    (∀ b m : ℕ, 2 ≤ m → ∀ (H : PairTable b) (η : ℝ),
      avg (fun x : Fin m → Fin (b+1) => blend H η x)=
        jointMean H + η*(crossMean H-jointMean H) ∧
      avg (fun x : Fin m → Fin (b+1) => (blend H η x-jointMean H)^2)=
        (η*(crossMean H-jointMean H))^2 +
        avg (fun i => (linearTerm H η i)^2)/(m:ℝ) +
        2*η^2*avg (fun i => avg (fun j => (residual H i j)^2))/
          ((m:ℝ)*((m:ℝ)-1))) := by
  sorry

end OMA.S_mo_58663
