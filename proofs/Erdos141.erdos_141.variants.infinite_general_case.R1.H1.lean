-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R1
/-! Bound the starting primes of a finite family and construct a progression beyond them. -/

open Erdos141

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1.H1 := by
  classical
  intro h k hk hfin
  obtain ⟨N, hN⟩ := (hfin.image (sInf : Set ℕ → ℕ)).bddAbove
  obtain ⟨p, m, hp, _, hm, primes, gaps⟩ := h k hk (N + 1)
  let d := m * ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q
  have hd : 0 < d := Nat.mul_pos hm (Finset.prod_pos fun q hq =>
    (Finset.mem_filter.mp hq).2.pos)
  let f (i : ℕ) := p + i * d
  have hmono : StrictMono f := fun i j hij => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) p
  let F := (Finset.range k).image f
  let S : Set ℕ := ↑F
  have memS (x : ℕ) : x ∈ S ↔ ∃ i < k, f i = x := by simp [S, F]
  have hc : ENat.card S = k := by
    simp [S, F, Finset.card_image_of_injective _ hmono.injective]
  let a := Nat.count Nat.Prime p
  have indexed (i : ℕ) (hi : i < k) : Nat.nth Nat.Prime (a + i) = f i := by
    induction i with
    | zero =>
      simpa [a, f] using Nat.nth_count (show Nat.Prime p by simpa using primes 0 hi)
    | succ i ih =>
      have prev := ih (by omega)
      let q := Nat.nth Nat.Prime (a + i + 1)
      have hq : Nat.Prime q := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      have hgt : f i < q := prev ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
      have hlo : f (i+1) ≤ q := by
        by_contra! hlt
        exact gaps i (by omega) q hgt hlt hq
      have hup : q ≤ f (i+1) := by
        by_contra! hlt
        have hh := Nat.le_nth_of_lt_nth_succ hlt (primes (i+1) hi)
        rw [prev] at hh
        exact (hmono (Nat.lt_succ_self i)).not_ge hh
      exact hup.antisymm hlo
  have hS : S ∈ consecutivePrimeArithmeticProgressions k := by
    refine ⟨⟨p, d, hc, ?_⟩, ⟨a, hc, ?_⟩⟩
    · ext x
      simpa [f] using memS x
    · ext x
      rw [memS]
      simp only [Set.mem_ofPred_eq, ENat.natCast_lt_natCast]
      exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, (indexed i hi).trans hx⟩,
        fun ⟨i, hi, hx⟩ => ⟨i, hi, (indexed i hi).symm.trans hx⟩⟩
  have hmin : p ≤ sInf S := by
    apply le_csInf
    · exact ⟨p, (memS p).2 ⟨0, by omega, by simp [f]⟩⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := (memS x).1 hx
      exact Nat.le_add_right _ _
  have := hN (Set.mem_image_of_mem sInf hS)
  omega
