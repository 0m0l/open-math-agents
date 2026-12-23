import OMAStatements.S_mo_325358

/-!
Reduction for MathOverflow 325358. Credit: @bigdegenenergy.

If all covering subgroups lie in the distinguished subgroup, enlarge the
cosets to cosets of that subgroup and count them. In the remaining case,
translate a point unique to the distinguished coset to the identity. The
other cosets then cover the complement of the distinguished subgroup while
avoiding the identity.
-/

namespace OMA.R_mo_325358_R2

open Pointwise
open scoped BigOperators

/-- A common overgroup of the covering subgroups has positive index at most the
number of cosets. No irredundancy is needed. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (a : Fin k → G) (H : Fin k → Subgroup G)
    (B : Subgroup G), (∀ s, H s ≤ B) →
    (⋃ s, a s • (H s : Set G)) = Set.univ → 0 < B.index ∧ B.index ≤ k

/-- Open remainder, normalized at a point witnessing irredundancy: cover the
complement by cosets that avoid `1`, with at least one subgroup not contained
in the distinguished subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (B : Subgroup G) (a : Fin k → G)
    (H : Fin k → Subgroup G) (S : Finset (Fin k)),
    (B : Set G)ᶜ ⊆ ⋃ s ∈ S, a s • (H s : Set G) →
    (∀ s ∈ S, (1 : G) ∉ a s • (H s : Set G)) →
    (∃ s ∈ S, ¬ H s ≤ B) →
    OMA.S_mo_325358.mycielski B.index ≤ S.card

theorem h1_proof : H1 := by
  intro G _ k a H B hin hcov
  have hbig : (⋃ s ∈ (Finset.univ : Finset (Fin k)), a s • (B : Set G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ s, a s • (H s : Set G) := by rw [hcov]; exact Set.mem_univ x
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ s, Set.smul_set_mono (hin s) hs⟩⟩
  have hfin : B.FiniteIndex := Subgroup.finiteIndex_of_leftCoset_cover_const hbig
  exact ⟨Nat.pos_of_ne_zero hfin.index_ne_zero,
    by simpa using Subgroup.index_le_of_leftCoset_cover_const hbig⟩

private theorem one_add_sum_le_prod (S : Finset ℕ) (c : ℕ → ℕ) :
    1 + ∑ p ∈ S, c p ≤ ∏ p ∈ S, (1 + c p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      1 + (c p + ∑ i ∈ S, c i) ≤ (1 + c p) * (1 + ∑ i ∈ S, c i) := by
        nlinarith [Nat.zero_le (c p * ∑ i ∈ S, c i)]
      _ ≤ (1 + c p) * ∏ i ∈ S, (1 + c i) := Nat.mul_le_mul_left _ ih

private theorem one_add_mycielski_le {n : ℕ} (hn : n ≠ 0) :
    1 + OMA.S_mo_325358.mycielski n ≤ n := by
  unfold OMA.S_mo_325358.mycielski
  calc
    1 + ∑ p ∈ n.primeFactors, n.factorization p * (p - 1) ≤
        ∏ p ∈ n.primeFactors, (1 + n.factorization p * (p - 1)) :=
      one_add_sum_le_prod _ _
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      have he : 1 + (p - 1) = p := by omega
      have h := one_add_mul_le_pow_of_sq_nonneg
        (Nat.zero_le ((p - 1) ^ 2)) (Nat.zero_le ((1 + (p - 1)) ^ 2))
        (Nat.zero_le (2 + (p - 1))) (n.factorization p)
      simpa [he] using h
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_325358.main := by
  classical
  intro h1 h2 G _ k a H t hcov hirr
  by_cases hin : ∀ s, H s ≤ H t
  · obtain ⟨hpos, hle⟩ := h1 G k a H (H t) hin hcov
    exact (one_add_mycielski_le (Nat.ne_of_gt hpos)).trans hle
  · obtain ⟨j, hj⟩ := not_forall.mp hin
    let S : Finset (Fin k) := Finset.univ.erase t
    have hS (s : Fin k) : s ∈ S ↔ s ≠ t := by simp [S]
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hirr
    have havoid (s : Fin k) (hs : s ≠ t) : x ∉ a s • (H s : Set G) := by
      intro hsx
      exact hx (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hsx⟩⟩)
    have hall (y : G) : ∃ s, y ∈ a s • (H s : Set G) := by
      apply Set.mem_iUnion.mp
      rw [hcov]
      exact Set.mem_univ y
    have hxt : x ∈ a t • (H t : Set G) := by
      obtain ⟨s, hs⟩ := hall x
      by_cases e : s = t
      · simpa [e] using hs
      · exact (havoid s e hs).elim
    let b (s : Fin k) : G := x⁻¹ * a s
    have htranslate (s : Fin k) (y : G) :
        y ∈ b s • (H s : Set G) ↔ x * y ∈ a s • (H s : Set G) := by
      simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, b, mul_inv_rev,
        inv_inv, mul_assoc]
    have hcomp : (H t : Set G)ᶜ ⊆ ⋃ s ∈ S, b s • (H s : Set G) := by
      intro y hy
      obtain ⟨s, hs⟩ := hall (x * y)
      have hst : s ≠ t := by
        intro e
        rw [e] at hs
        apply hy
        have hx' : (a t)⁻¹ * x ∈ H t := Set.mem_smul_set_iff_inv_smul_mem.mp hxt
        have hy' : ((a t)⁻¹ * x) * y ∈ H t := by
          have h : (a t)⁻¹ * (x * y) ∈ H t := Set.mem_smul_set_iff_inv_smul_mem.mp hs
          simpa only [mul_assoc] using h
        have hmem := (H t).mul_mem ((H t).inv_mem hx') hy'
        rw [inv_mul_cancel_left] at hmem
        exact hmem
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
        ⟨(hS s).mpr hst, (htranslate s y).mpr hs⟩⟩
    have hone (s : Fin k) (hs : s ∈ S) : (1 : G) ∉ b s • (H s : Set G) := by
      intro h
      exact havoid s ((hS s).mp hs) (by simpa using (htranslate s 1).mp h)
    have hjS : j ∈ S := (hS j).mpr (fun e => hj (e ▸ le_refl (H t)))
    have hbound := h2 G k (H t) b H S hcomp hone ⟨j, hjS, hj⟩
    have hcard : S.card < k := by
      simpa [S] using Finset.card_erase_lt_of_mem (Finset.mem_univ t)
    omega

end OMA.R_mo_325358_R2
