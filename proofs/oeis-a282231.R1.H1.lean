import OMAReductions.R_oeis_a282231_R1

open OMA.S_oeis_a282231

private theorem recover {n : ℕ} (hn : 0 < n) :
    n.divisors.card = ((signature n).map Nat.succ).prod := by
  rw [Nat.card_divisors hn.ne', Finset.prod_eq_multiset_prod, signature, Multiset.map_map]
  rfl

theorem OMA.solution : OMA.R_oeis_a282231_R1.H1 := by
  classical
  intro large finite
  obtain ⟨N,hN⟩ := (finite.image (fun m : ℕ => m.divisors.card)).bddAbove
  obtain ⟨n,hn,gt⟩ := large N
  have ex : ∃ k, Eligible k ∧ signature k = signature n := ⟨n,hn,rfl⟩
  let k := Nat.find ex
  have hk : Eligible k ∧ signature k = signature n := Nat.find_spec ex
  have first : ∀ m < k, Eligible m → signature m ≠ signature k := by
    intro m lt hm eq
    exact Nat.find_min ex lt ⟨hm,eq.trans hk.2⟩
  have le : k.divisors.card ≤ N := hN ⟨k,⟨hk.1,first⟩,rfl⟩
  rw [recover hk.1.1,hk.2,← recover hn.1] at le
  exact gt.not_ge le
