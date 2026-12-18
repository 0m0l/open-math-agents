import OMAStatements.S_mo_402827
import Mathlib

open OMA.S_mo_402827 in
theorem OMA.solution : type_of% @OMA.S_mo_402827.main := by
  intro s B hB
  have hcap : s < cap s := Nat.lt_pow_succ_log_self (by norm_num) s
  have hprime : ∀ p : P B, (p : ℕ).Prime := fun p => (Finset.mem_filter.mp p.2).2
  have hcard : Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by
    rw [Fintype.card_pi]; simp [Fintype.card_fin]
  have hmem := Finset.min'_mem (search s B) ⟨cap s, Finset.mem_insert_self _ _⟩
  refine ⟨?_, ?_, fun a ha => ?_, hcard, ?_⟩
  · show s < (search s B).min' _
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; exact hcap
    · exact (Finset.mem_filter.mp h).2
  · rcases Finset.mem_insert.mp hmem with h | h
    · have h2 : 2 ∈ primes B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
      refine ⟨fun p => if (p : ℕ) = 2 then Nat.log 2 s + 1 else 0, ?_⟩
      show value _ = (search s B).min' _
      rw [h, value, Finset.prod_eq_single (⟨2, h2⟩ : P B)]
      · simp [cap]
      · intro p _ hp
        have : (p : ℕ) ≠ 2 := fun h' => hp (Subtype.ext h')
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨fun p => (b p : ℕ), hb.trans rfl⟩
  · by_cases hle : ∀ p, a p ≤ Nat.log (p : ℕ) (cap s)
    · let box : Box s B := fun p => ⟨a p, Nat.lt_succ_of_le (hle p)⟩
      have hc : value a ∈ candidates s B := Finset.mem_image.mpr ⟨box, Finset.mem_univ _, rfl⟩
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, ha⟩))
    · push Not at hle
      obtain ⟨p, hp⟩ := hle
      have h1 : next s B ≤ cap s := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hp1 : 1 < (p : ℕ) := (hprime p).one_lt
      have h2 : cap s < (p : ℕ) ^ a p :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp1 _) (Nat.pow_le_pow_right (by omega) hp)
      have h3 : (p : ℕ) ^ a p ≤ value a := by
        unfold value
        exact Finset.single_le_prod' (fun q _ => Nat.one_le_pow _ _ (hprime q).pos) (Finset.mem_univ p)
      omega
  · calc (candidates s B).card ≤ (Finset.univ : Finset (Box s B)).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_univ, hcard]
