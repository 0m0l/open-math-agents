import OMAReductions.R_Erdos711_erdos_711_parts_i_R3
import Mathlib.Combinatorics.Hall.Finite

/-!
A modular arithmetic-progression expansion estimate and a finite disjoint-block
selection theorem imply the integer-power formulation of Erdős 711(i).

Chen–Korsky, arXiv:2607.26450, Appendix A, used disjoint Hall blocks for
fixed-length progression expansion. Upstream PR #116464 already isolated
small Hall families for the smooth-divisor step. This reduction uses
progressions modulo one integer p>n, with k and the expansion bound chosen
separately for each n and natural-power budget.

Credit: @tharunekam.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-- A block of n*k slots contains k consecutive multiples of every 1≤d≤n. -/
private theorem blockAP (m n k d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    ∃ a : ℕ, ∀ t : ℕ, t < k →
      m < a+t*d ∧ a+t*d ≤ m+n*k ∧ d ∣ a+t*d := by
  refine ⟨d*(m/d+1), ?_⟩
  intro t ht
  have decomp := Nat.div_add_mod m d
  have hmod := Nat.mod_lt m hd
  have hlo : m < d*(m/d+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hprod : (t+1)*d ≤ k*n := Nat.mul_le_mul (Nat.succ_le_of_lt ht) hn
  have halg : d*(m/d+1)+t*d = d*(m/d)+(t+1)*d := by
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨Nat.lt_of_lt_of_le hlo (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [halg, Nat.mul_comm n k]
    exact Nat.add_le_add (by omega) hprod
  · exact ⟨m/d+1+t, by rw [Nat.mul_add d (m/d+1) t, Nat.mul_comm t d]⟩

/-- Finite selection from disjoint blocks of neighborhoods. -/
def H1 : Prop :=
  ∀ n b : ℕ, 0 < b →
  ∀ (N : Fin n → Finset ℕ) (J : Fin b → Finset ℕ),
    (∀ u v : Fin b, u ≠ v → Disjoint (J u) (J v)) →
    (∀ D : Finset (Fin n), ∀ v : Fin b, D.card ≤ b * ((D.biUnion N) ∩ J v).card) →
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ N i

/-- For each power budget, one modulus and one progression length suffice.
The finite scalar b measures the maximum ratio of the number of distinct
directions from [1,n] to the number of occupied residues. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∃ p k b : ℕ,
    n < p ∧ 0 < k ∧ 0 < b ∧ (n*k*b+1)^j ≤ n^(j+1) ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ), (∀ z ∈ A, z < p) →
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A) →
      D.card ≤ b*A.card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  classical
  intro select expand j hj
  obtain ⟨N₀, quantitative⟩ := expand j hj
  refine ⟨N₀, ?_⟩
  intro n hn m
  obtain ⟨p, k, b, hnp, _hk, hb, budget, modular⟩ := quantitative n hn
  let w := n*k
  let slots := Finset.range (m+w*b+1)
  let row (i : Fin n) := slots.filter (fun x => m < x ∧ (i.val+1) ∣ x)
  let block (v : Fin b) := slots.filter
    (fun x => m+w*v.val < x ∧ x ≤ m+w*(v.val+1))
  have apart : ∀ u v : Fin b, u ≠ v → Disjoint (block u) (block v) := by
    intro u v huv
    apply Finset.disjoint_left.mpr
    intro x hu hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have edge : m+w*(u.val+1) ≤ m+w*v.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)) m
      exact Nat.not_lt_of_ge (Nat.le_trans hu'.2 edge) hv'.1
    · have edge : m+w*(v.val+1) ≤ m+w*u.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)) m
      exact Nat.not_lt_of_ge (Nat.le_trans hv'.2 edge) hu'.1
  have mass : ∀ D : Finset (Fin n), ∀ v : Fin b,
      D.card ≤ b * ((D.biUnion row) ∩ block v).card := by
    intro D v
    let U := (D.biUnion row) ∩ block v
    let A := U.image (fun x => x % p)
    have bounded : ∀ z ∈ A, z < p := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.mod_lt _ (by omega)
    have aps : ∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A := by
      intro i hi
      obtain ⟨a, h⟩ := blockAP (m+w*v.val) n k (i.val+1) (Nat.succ_pos _) i.isLt
      refine ⟨a, ?_⟩
      intro t ht
      obtain ⟨lower, upper, divides⟩ := h t ht
      have top : m+w*v.val+n*k = m+w*(v.val+1) := by
        simp [w, Nat.mul_add, Nat.add_assoc]
      rw [top] at upper
      have endBound : m+w*(v.val+1) ≤ m+w*b :=
        Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.succ_le_of_lt v.isLt)) m
      have below : a+t*(i.val+1) ∈ slots :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans upper endBound))
      apply Finset.mem_image.mpr
      refine ⟨a+t*(i.val+1), Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨below, by omega, divides⟩⟩
      · exact Finset.mem_filter.mpr ⟨below, lower, upper⟩
    have size : A.card ≤ U.card := Finset.card_image_le
    exact (modular D A bounded aps).trans (Nat.mul_le_mul_left b size)
  obtain ⟨f, inj, mem⟩ := select n b hb row block apart mass
  refine ⟨n*k*b+1, ⟨f, inj, ?_⟩, budget⟩
  intro i
  obtain ⟨hslot, hlo, hdvd⟩ := Finset.mem_filter.mp (mem i)
  have upper := Finset.mem_range.mp hslot
  exact ⟨hlo, by simpa [w, Nat.add_assoc] using upper, hdvd⟩

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1
