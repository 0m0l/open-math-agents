import OMAReductions.R_oeis_a023193_R1
import Mathlib

namespace OMA.Aux_oeis_a023193_R1_H2

open OMA.S_oeis_a023193

/-- The number of primes in the window `x+1, ..., x+n`, as a filter on offsets. -/
lemma window_count (x n : ℕ) :
    Nat.primeCounting (x + n) - Nat.primeCounting x =
      ((Finset.range n).filter (fun j => (x + 1 + j).Prime)).card := by
  have h1 : Nat.primeCounting (x + n) = Nat.count Nat.Prime (x + 1 + n) := by
    unfold Nat.primeCounting Nat.primeCounting'
    congr 1
    omega
  have h2 : Nat.primeCounting x = Nat.count Nat.Prime (x + 1) := rfl
  have h3 := Nat.count_add (p := Nat.Prime) (x + 1) n
  have h4 := Nat.count_eq_card_filter_range (fun k => Nat.Prime (x + 1 + k)) n
  rw [h1, h2, h3, h4]
  omega

/-- Offsets of primes above `n`, shifted to start at `0`, form an admissible set. -/
lemma shifted_admissible (x n : ℕ) (hx : n ≤ x) (T : Finset ℕ)
    (hT : ∀ j ∈ T, j < n ∧ (x + 1 + j).Prime) (j0 : ℕ) (hj0 : ∀ j ∈ T, j0 ≤ j) :
    Admissible (T.image (fun j => j - j0)) := by
  intro p hp
  by_cases hpx : p ≤ x
  · refine ⟨p - (x + 1 + j0) % p, ?_⟩
    intro b hb hmod
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hjj := hj0 j hj
    obtain ⟨_, hprime⟩ := hT j hj
    have hlt : (x + 1 + j0) % p < p := Nat.mod_lt _ hp.pos
    have hdiv : (x + 1 + j0) = p * ((x + 1 + j0) / p) + (x + 1 + j0) % p :=
      (Nat.div_add_mod _ _).symm
    have h2 : (j - j0) + (x + 1 + j0) ≡ (p - (x + 1 + j0) % p) + (x + 1 + j0) [MOD p] :=
      hmod.add_right _
    have h3 : (p - (x + 1 + j0) % p) + (x + 1 + j0) = p * ((x + 1 + j0) / p + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h4 : (j - j0) + (x + 1 + j0) = x + 1 + j := by omega
    rw [h3, h4] at h2
    have h5 : p ∣ x + 1 + j := by
      have : (x + 1 + j) % p = 0 := by
        rw [h2]
        exact Nat.mul_mod_right _ _
      exact Nat.dvd_of_mod_eq_zero this
    have h6 : p = x + 1 + j := (Nat.prime_dvd_prime_iff_eq hp hprime).mp h5
    omega
  · refine ⟨n, ?_⟩
    intro b hb hmod
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hjn, _⟩ := hT j hj
    have hpn : n < p := by omega
    have h1 : (j - j0) % p = n % p := hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpn] at h1
    omega

end OMA.Aux_oeis_a023193_R1_H2

open OMA.S_oeis_a023193 OMA.Aux_oeis_a023193_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a023193_R1.H2 := by
  intro n hn k hk
  have hk' : {x : ℕ | k ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite := hk
  obtain ⟨x, hxmem, hxn⟩ := hk'.exists_gt n
  have hxk : k ≤ Nat.primeCounting (x + n) - Nat.primeCounting x := hxmem
  rw [window_count] at hxk
  set T := (Finset.range n).filter (fun j => (x + 1 + j).Prime) with hTdef
  have hbdd : BddAbove {k : ℕ | ∃ B : Finset ℕ, B ⊆ Finset.range n ∧ 0 ∈ B ∧ B.card = k ∧
      Admissible B} := by
    refine ⟨n, ?_⟩
    rintro m ⟨B, hB, _, rfl, _⟩
    simpa using Finset.card_le_card hB
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · omega
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTmem : ∀ j ∈ T, j < n ∧ (x + 1 + j).Prime := by
    intro j hj
    rw [hTdef, Finset.mem_filter, Finset.mem_range] at hj
    exact hj
  have hmin : ∀ j ∈ T, T.min' hne ≤ j := fun j hj => Finset.min'_le T j hj
  have hcard : (T.image (fun j => j - T.min' hne)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have hi' := hmin i hi
    have hj' := hmin j hj
    simp only at hij
    omega
  have hmem : (T.image (fun j => j - T.min' hne)).card ∈
      {k : ℕ | ∃ B : Finset ℕ, B ⊆ Finset.range n ∧ 0 ∈ B ∧ B.card = k ∧ Admissible B} := by
    refine ⟨T.image (fun j => j - T.min' hne), ?_, ?_, rfl, ?_⟩
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have := (hTmem j hj).1
      rw [Finset.mem_range]
      omega
    · exact Finset.mem_image.mpr ⟨T.min' hne, Finset.min'_mem T hne, Nat.sub_self _⟩
    · exact shifted_admissible x n (le_of_lt hxn) T hTmem (T.min' hne) hmin
  have hle := le_csSup hbdd hmem
  rw [hcard] at hle
  exact le_trans hxk hle
