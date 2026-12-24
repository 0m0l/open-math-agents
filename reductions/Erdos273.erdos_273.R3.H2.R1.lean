import OMAReductions.R_Erdos273_erdos_273_R3

namespace OMA.R_Erdos273_erdos_273_R3_H2_R1

/-- Finite allocation with two exceptions. Keep r tokens in reserve and
label the remaining tokens so their labels miss at most two elements of X. -/
def H1 : Prop :=
  ∀ (X T : Finset ℕ) (r : ℕ), r ≤ T.card → X.card + r ≤ T.card + 2 →
    ∃ (R : Finset ℕ) (u v : ℕ) (b : ℕ → ℕ), R ⊆ T ∧ R.card = r ∧
      ∀ x ∈ X, x = u ∨ x = v ∨ ∃ p ∈ T \ R, b p = x

/-- A finite sieve score. At period L project the survivors to a divisor D.
Each unused prime with predecessor dividing D pays for one projected class.
The score depends only on the number of distinct projections. -/
def H2 : Prop :=
  ∃ (L D : ℕ) (S : Finset ℕ) (a : ℕ → ℕ),
    0 < L ∧ D ∣ L ∧
    (∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p - 1 ∣ L) ∧
    let T := (D.divisors.image Nat.succ).filter
      fun p => p ∉ S ∧ Nat.Prime p ∧ 5 ≤ p
    let X := ((Finset.range L).filter fun t =>
      ∀ p ∈ S, t % (p-1) ≠ a p % (p-1)).image fun t => t % D
    31 ≤ T.card ∧ X.card + 29 ≤ T.card

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R3.H2 := by
  intro alloc sieve
  obtain ⟨L,D,S,a,hL,hD,hs,score⟩ := sieve
  let T := (D.divisors.image Nat.succ).filter
    fun p => p ∉ S ∧ Nat.Prime p ∧ 5 ≤ p
  let X := ((Finset.range L).filter fun t =>
    ∀ p ∈ S, t % (p-1) ≠ a p % (p-1)).image fun t => t % D
  change 31 ≤ T.card ∧ X.card + 29 ≤ T.card at score
  obtain ⟨R,u,v,b,hr,cr,hb⟩ := alloc X T 31 score.1 (by omega)
  have dp := Nat.pos_of_dvd_of_pos hD hL
  have spec (p : ℕ) (hp : p ∈ T) :
      p ∉ S ∧ Nat.Prime p ∧ 5 ≤ p ∧ p-1 ∣ D := by
    obtain ⟨hm,hn,hh,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨hn,hh,he, (Nat.mem_divisors.mp hd).1⟩
  unfold OMA.R_Erdos273_erdos_273_R3.H2
  intro A B e
  have size : (A ∪ B).card = 31 := by decide +kernel
  have ep : ∀ q ∈ A ∪ B, 0 < e q := by decide +kernel
  refine ⟨D,D,u,v,S ∪ (T \ R),fun p => if p ∈ S then a p else b p,
    fun _ => 1,dp,dp,?_,?_,fun _ _ => Nat.one_pos,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨(hs p h).1,(hs p h).2.1⟩
    · have hh := spec p (Finset.mem_sdiff.mp h).1
      exact ⟨hh.2.1,hh.2.2.1⟩
  · intro n
    by_cases hit : ∃ p ∈ S, n % (p-1) = a p % (p-1)
    · obtain ⟨p,hp,he⟩ := hit
      exact Or.inr (Or.inr ⟨p,Finset.mem_union_left _ hp,by simp only [if_pos hp]; exact he⟩)
    have hx : n % D ∈ X := by
      refine Finset.mem_image.mpr ⟨n % L,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt n hL),?_⟩,Nat.mod_mod_of_dvd n hD⟩
      intro p hp he
      rw [Nat.mod_mod_of_dvd n (hs p hp).2.2] at he
      exact hit ⟨p,hp,he⟩
    rcases hb _ hx with h | h | ⟨p,hp,he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    have hh := spec p (Finset.mem_sdiff.mp hp).1
    refine Or.inr (Or.inr ⟨p,Finset.mem_union_right _ hp,?_⟩)
    simp only [if_neg hh.1,he]
    exact (Nat.mod_mod_of_dvd n hh.2.2.2).symm
  · intro U hu
    simp only [Finset.sum_const, smul_eq_mul, mul_one, ite_self]
    rcases U.eq_empty_or_nonempty with h | ⟨q,hq⟩
    · simp [h]
    have le : U.card ≤ R.card := by rw [cr,← size]; exact Finset.card_le_card hu
    refine le.trans (Finset.card_le_card ?_)
    intro p hp
    have hh := spec p (hr hp)
    refine Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨?_,?_,hh.2.1,hh.2.2.1⟩⟩
    · refine Finset.mem_image.mpr ⟨p-1,Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left hh.2.2.2 _, (Nat.mul_pos dp (ep q (hu hq))).ne'⟩,?_⟩
      have := hh.2.2.1
      omega
    · intro hm
      rcases Finset.mem_union.mp hm with h | h
      · exact hh.1 h
      · exact (Finset.mem_sdiff.mp h).2 hp

end OMA.R_Erdos273_erdos_273_R3_H2_R1
