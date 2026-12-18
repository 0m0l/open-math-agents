import OMAStatements.S_mo_106746

/-! Four inputs isolate the ten-vertex example, the Euler face bound, the
gluing construction on the common-subset cliques, and the classical complete
graph theorem. The last theorem only needs its upper-bound direction. -/
namespace OMA.R_mo_106746_R1
open OMA.S_mo_106746

/-- The first Johnson graph where the triangular face bound alone is insufficient. -/
def H1 : Prop := genus 5 2 = 2

/-- Counting ordered exchanges gives the dart count. Minimum degree two
excludes faces of length one or two and gives the stated Euler bound. -/
def H2 : Prop := ∀ n k : ℕ,
  Nat.card (johnson n k).Dart = n.choose k * (k*(n-k)) ∧
  (2 ≤ k*(n-k) →
    12 + Nat.card (johnson n k).Dart ≤ 12*genus n k + 6*n.choose k)

/-- Glue complete graphs on common subsets, taking complements when k is large. -/
def H3 : Prop := ∀ n k : ℕ, k ≤ n →
  let t := min k (n-k)
  0 < t → genus n k + n.choose (t-1) ≤
    n.choose (t-1) * orientableGenus (⊤ : SimpleGraph (Fin (n-t+1))) + (t-1)*n.choose t + 1

/-- The upper bound of Ringel and Youngs for complete graphs. -/
def H4 : Prop := ∀ s : ℕ, 2 ≤ s →
  orientableGenus (⊤ : SimpleGraph (Fin s)) ≤ completeGenus s

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106746.main := by
  intro five euler glue complete
  refine ⟨five,?_⟩
  intro n k hk
  let t := min k (n-k)
  have ht1 : t ≤ k := min_le_left ..
  have ht2 : t ≤ n-k := min_le_right ..
  have hv : n.choose t = n.choose k := by
    rcases le_total k (n-k) with h|h
    · simp [t,Nat.min_eq_left h]
    · simp [t,Nat.min_eq_right h,Nat.choose_symm hk]
  have hd : t*(n-t) = k*(n-k) := by
    rcases le_total k (n-k) with h|h
    · simp [t,Nat.min_eq_left h]
    · simp [t,Nat.min_eq_right h,Nat.sub_sub_self hk,Nat.mul_comm]
  obtain ⟨card,lower⟩ := euler n k
  refine ⟨?_,?_,?_⟩
  · intro hz
    change t = 0 at hz
    rw [hz,zero_mul] at hd
    exact if_pos (show Nat.card (johnson n k).Dart = 0 by rw [card,← hd,Nat.mul_zero])
  · intro hn ht
    change 0 < t at ht
    have hdeg : 2 ≤ k*(n-k) := by
      by_cases h : k=1
      · subst k; omega
      · exact le_trans (show 2 ≤ k by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have h := lower hdeg
    rw [card] at h
    change 12 + n.choose t*t*(n-t) ≤ _ + 6*n.choose t
    rwa [hv,Nat.mul_assoc,hd]
  · intro ht
    have h := glue n k hk ht
    have hs : 2 ≤ n-t+1 := by change 0 < t at ht; omega
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (complete _ hs)) _) _)

end OMA.R_mo_106746_R1
