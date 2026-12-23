import OMAStatements.S_oeis_a195354
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_oeis_a195354

private theorem search_spec (n k q : ℕ) :
    search n k = some q ↔ Valid n q ∧ q ≤ k ∧ ∀ z, Valid n z → z ≤ k → z ≤ q := by
  induction k with
  | zero =>
    have h : ¬ Valid n 0 := fun h => Nat.not_prime_zero h.1
    simp [search, h]
    grind
  | succ k ih =>
    by_cases h : Valid n (k+1)
    · simp only [search, if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨h, le_rfl, fun _ _ hz => hz⟩
      · rintro ⟨_, hq, greatest⟩
        exact le_antisymm (greatest _ h le_rfl) hq
    · rw [search, if_neg h, ih]
      grind

private theorem selected_spec (n p : ℕ) : selected n = some p ↔ Best n p := by
  by_cases hn : 5 < n ∧ n % 2 = 1
  · rw [selected, if_pos hn, Option.map_eq_some_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨⟨primeQ, primeP, formula⟩, _, greatest⟩ := (search_spec n n q).mp hq
      refine ⟨hn.1, hn.2, primeP, q, primeQ, formula, ?_⟩
      intro r s hr hs eqn
      have div : (n-s)/2 = r := by omega
      apply greatest s _ (by omega)
      exact ⟨hs, div ▸ hr, by omega⟩
    · rintro ⟨_, _, hp, q, hq, eqn, greatest⟩
      have div : (n-q)/2 = p := by omega
      refine ⟨q, (search_spec n n q).mpr ⟨⟨hq, div ▸ hp, by omega⟩, by omega, ?_⟩, div⟩
      intro s valid _
      exact greatest _ _ valid.2.1 valid.1 valid.2.2
  · simp [selected, hn, Best]
    grind

private theorem max_spec (N t : ℕ) (ht : 0 < t) :
    (run N).1 < t ↔ ∀ m r, m ≤ N → selected m = some r → r < t := by
  induction N with
  | zero =>
    simp [run, selected, ht]
    grind
  | succ N ih =>
    have step : (∀ m r, m ≤ N + 1 → selected m = some r → r < t) ↔
        (∀ m r, m ≤ N → selected m = some r → r < t) ∧
        ∀ r, selected (N+1) = some r → r < t := by
      constructor
      · intro h
        exact ⟨fun m r hm => h m r (by omega), fun r => h _ r le_rfl⟩
      · rintro ⟨old, last⟩ m r hm h
        rcases Nat.lt_or_eq_of_le hm with hm | rfl
        · exact old m r (by omega) h
        · exact last r h
    rw [step, ← ih]
    cases hs : selected (N+1) with
    | none => simp [run, hs]
    | some p =>
      by_cases h : (run N).1 < p <;> simp [run, hs, h] <;> omega

private theorem records (N n p : ℕ) :
    (n,p) ∈ (run N).2 ↔ n ≤ N ∧ selected n = some p ∧
      ∀ m r, m < n → selected m = some r → r < p := by
  induction N with
  | zero =>
    simp [run, selected]
    grind
  | succ N ih =>
    cases hs : selected (N+1) with
    | none =>
      simp only [run, hs, ih]
      grind
    | some q =>
      have hq := ((selected_spec _ _).mp hs).2.2.1.pos
      have maxQ := max_spec N q hq
      by_cases h : (run N).1 < q
      · simp only [run, hs, if_pos h, List.mem_append, List.mem_singleton, Prod.mk.injEq, ih]
        grind
      · simp only [run, hs, if_neg h, ih]
        grind

theorem OMA.solution : type_of% @OMA.S_oeis_a195354.main := by
  refine ⟨selected_spec, ?_⟩
  intro N n p
  simpa only [selected_spec] using records N n p
