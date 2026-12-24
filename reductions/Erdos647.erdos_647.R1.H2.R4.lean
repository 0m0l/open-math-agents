import OMAReductions.R_Erdos647_erdos_647_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! A tree bound for the union of failures. Rank the shifts after
the tested prefix and give each a parent of lower rank or the tested
shift 1. Count only centers failing the child and passing its parent.
This subtracts the intersection from the child population. A center
with any failure contributes on the edge into its first failing shift
by rank. The edge costs use signed joint residue counts. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R4
open Finset ArithmeticFunction.sigma

def H1 : Prop :=
  let w (f : ℕ → ℤ) (d : ℕ) := ∑ z ∈ d.divisorsAntidiagonal, ArithmeticFunction.moebius z.1 * f z.2
  let edge (S : Finset ℕ) (U k j : ℕ) := ∑ d ∈ Icc 1 (U-k), ∑ e ∈ Icc 1 (U-j),
    w (fun m => if k+2 < m.divisors.card then 1 else 0) d *
    w (fun m => if m.divisors.card ≤ j+2 then 1 else 0) e *
    ((S.filter (fun n => n%d=k%d ∧ n%e=j%e)).card : ℤ)
  ∀ (S : Finset ℕ) (U k j : ℕ), (∀ n ∈ S, k < n ∧ j < n ∧ n ≤ U) →
    edge S U k j = ((S.filter (fun n => k+2 < (n-k).divisors.card ∧ (n-j).divisors.card ≤ j+2)).card : ℤ)

def H2 : Prop :=
  let w (f : ℕ → ℤ) (d : ℕ) := ∑ z ∈ d.divisorsAntidiagonal, ArithmeticFunction.moebius z.1 * f z.2
  let edge (S : Finset ℕ) (U k j : ℕ) := ∑ d ∈ Icc 1 (U-k), ∑ e ∈ Icc 1 (U-j),
    w (fun m => if k+2 < m.divisors.card then 1 else 0) d *
    w (fun m => if m.divisors.card ≤ j+2 then 1 else 0) e *
    ((S.filter (fun n => n%d=k%d ∧ n%e=j%e)).card : ℤ)
  ∃ (U K : ℕ) (S T : Finset ℕ) (parent rank : ℕ → ℕ),
    1 ≤ K ∧ (∀ n ∈ S, 24 < n ∧ n ≤ U) ∧
    (∀ n ∈ S, ∀ k : ℕ, 0 < k → k ≤ K → k ≤ n → σ 0 (n-k) ≤ k+2) ∧
    (∀ n ∈ S, ∀ k : ℕ, K < k → k < n → (k+3)^6 ≤ 139^6*(n-k) → k ∈ T) ∧
    (∀ k ∈ T, (∀ n ∈ S, k < n) ∧
      (parent k = 1 ∨ (parent k ∈ T ∧ rank (parent k) < rank k))) ∧
    (∑ k ∈ T, edge S U k (parent k)) < (S.card : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1.H2 := by
  rintro formula ⟨U,K,S,T,parent,rank,kp,hs,pref,cover,tree,margin⟩
  let bad := fun k : ℕ => S.filter (fun n =>
    k+2 < (n-k).divisors.card ∧ (n-parent k).divisors.card ≤ parent k+2)
  have scope (k) (km : k ∈ T) (n) (nm : n ∈ S) : k < n ∧ parent k < n ∧ n ≤ U := by
    refine ⟨(tree k km).1 n nm,?_,(hs n nm).2⟩
    rcases (tree k km).2 with p|p
    · have := (hs n nm).1
      omega
    · exact (tree _ p.1).1 n nm
  have totals := sum_congr rfl (fun k km => formula S U k (parent k) (scope k km))
  rw [totals,← Nat.cast_sum] at margin
  have bound : (∑ k ∈ T, (bad k).card) < S.card := by exact_mod_cast margin
  have small : (T.biUnion bad).card < S.card := card_biUnion_le.trans_lt bound
  obtain ⟨n,hn,safe⟩ := Finset.not_subset.mp (show ¬ S ⊆ T.biUnion bad from
    fun h => (not_le_of_gt small) (card_le_card h))
  have big := (hs n hn).1
  have one := pref n hn 1 (by decide) kp (by omega)
  rw [ArithmeticFunction.sigma_zero_apply] at one
  have pass (t : ℕ) (k : ℕ) (km : k ∈ T) (eq : rank k = t) : (n-k).divisors.card ≤ k+2 := by
    induction t using Nat.strong_induction_on generalizing k with
    | h t ih =>
      have prev : (n-parent k).divisors.card ≤ parent k+2 := by
        rcases (tree k km).2 with p|p
        · rwa [p]
        · exact ih _ (eq ▸ p.2) _ p.1 rfl
      by_contra! fail
      exact safe (mem_biUnion.mpr ⟨k,km,mem_filter.mpr ⟨hn,fail,prev⟩⟩)
  refine ⟨n,big,?_⟩
  intro k pos le cut
  by_cases early : k ≤ K
  · exact pref n hn k pos early le
  by_cases eq : k=n
  · simp [eq]
  rw [ArithmeticFunction.sigma_zero_apply]
  exact pass _ k (cover n hn k (by omega) (by omega) cut) rfl
end OMA.R_Erdos647_erdos_647_R1_H2_R4
