import FormalConjectures.ErdosProblems.«338»

-- Problem: Erdős Problem 338 — bateman
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/338.lean:165 (declaration Erdos338.erdos_338.variants.bateman)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Bateman's example `{1} ∪ hℕ⁺` (h ≥ 3): order exactly `h` (`h * (N + 1) + (h - 1)` needs `h`
summands, by `Q`), and no restricted order (a sum of distinct elements is `0` or `1` mod `h`,
by `F`, so `h * N + 2` is never one). -/

namespace OMA.E338

/-- A multiset of ones and positive multiples of `h` has sum at most its size (only ones), or
sum modulo `h` below its size (the ones are fewer than all summands). -/
lemma Q (h : ℕ) (S : Multiset ℕ) (hS : ∀ x ∈ S, x = 1 ∨ (0 < x ∧ h ∣ x)) :
    S.sum ≤ S.card ∨ S.sum % h < S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    have := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
    have := Nat.mod_le S.sum h
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rcases hS x (Multiset.mem_cons_self x S) with rfl | ⟨-, j, rfl⟩
    · have := Nat.add_mod 1 S.sum h
      have := Nat.mod_le (1 % h + S.sum % h) h
      have := Nat.mod_le 1 h
      omega
    · rw [Nat.mul_add_mod]
      omega

/-- A set of distinct ones and multiples of `h` has sum `0` or `1` modulo `h`. -/
lemma F (h : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, x = 1 ∨ (0 < x ∧ h ∣ x)) :
    (∑ x ∈ S, x) % h ≤ 1 := by
  have (T : Finset ℕ) (hT : T ⊆ S) (h1 : 1 ∉ T) : h ∣ ∑ x ∈ T, x :=
    Finset.dvd_sum fun x hx => by rcases hS x (hT hx) with rfl | ⟨-, hd⟩; exacts [absurd hx h1, hd]
  by_cases h1 : 1 ∈ S
  · rw [← Finset.add_sum_erase S _ h1, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (this _ (Finset.erase_subset ..) (Finset.notMem_erase 1 S))]
    simpa using Nat.mod_le 1 h
  · rw [Nat.mod_eq_zero_of_dvd (this S subset_rfl h1)]
    omega

end OMA.E338

open Filter OMA.E338 in
theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.bateman := by
  intro h hh
  refine ⟨le_antisymm (iInf₂_le h (eventually_atTop.2 ⟨h, fun m hm =>
    ⟨(m / h * h) ::ₘ .replicate (m % h) 1, fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      exacts [.inr ⟨Nat.mul_pos (Nat.div_pos hm (by omega)) (by omega), Nat.dvd_mul_left _ _⟩,
        .inl (Multiset.eq_of_mem_replicate hx)], by simp; exact Nat.mod_lt m (by omega), by simpa using Nat.div_add_mod' m h⟩⟩))
    (le_iInf₂ fun h' hh' => ?_), fun ⟨t, ht⟩ => ?_⟩
  · by_contra hlt
    have hlt' : h' < h := by exact_mod_cast not_le.mp hlt
    obtain ⟨N, hN⟩ := eventually_atTop.1 hh'
    obtain ⟨S, hS, hc, hsum⟩ := hN (h * (N + 1) + (h - 1)) (by nlinarith)
    have := Q h S hS
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this
    rcases this with h1 | h1 <;> first | omega | nlinarith
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    obtain ⟨S, hS, -, hsum⟩ := hN (h * N + 2) (by nlinarith)
    have h4 := F h S hS
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h4
    omega
