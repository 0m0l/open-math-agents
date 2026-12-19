import OMAStatements.S_mo_254676
import Mathlib

open Classical in
noncomputable def OMA.P254676.G (d : ℤ) (N : ℕ) (t : Fin (N + 1) → Bool) : ℕ → Bool :=
  fun n => if h : n ≤ N then t ⟨n, Nat.lt_succ_of_le h⟩ else
    decide (n.Prime ∧ IsSquare ((d : ZMod n)))

open Classical in
noncomputable def OMA.P254676.sA (A : Set ℕ) : ℕ → Bool :=
  fun n => decide (n.Prime ∧ Nat.count Nat.Prime n ∈ A)

lemma OMA.P254676.sA_inj : Function.Injective OMA.P254676.sA := by
  intro A B h
  ext k
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have := congrFun h (Nat.nth Nat.Prime k)
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k := Nat.count_nth_of_infinite hinf k
  simpa [OMA.P254676.sA, hp, hc] using this

theorem OMA.solution : type_of% @OMA.S_mo_254676.main := by
  classical
  by_contra hcon
  push Not at hcon
  -- every s is eventually given by some d
  let U : Set (ℕ → Bool) := ⋃ d : ℤ, ⋃ N : ℕ, Set.range (OMA.P254676.G d N)
  have hU : U.Countable := by
    refine Set.countable_iUnion fun d => Set.countable_iUnion fun N => ?_
    exact (Set.finite_range _).countable
  have hsub : ∀ A : Set ℕ, OMA.P254676.sA A ∈ U := by
    intro A
    obtain ⟨d, N, hdN⟩ := hcon (OMA.P254676.sA A)
    refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨N, ⟨fun i => OMA.P254676.sA A i, ?_⟩⟩⟩
    funext n
    simp only [OMA.P254676.G]
    split_ifs with h
    · rfl
    · have hn : N < n := by omega
      by_cases hp : n.Prime
      · have := hdN n hn hp
        cases hs : OMA.P254676.sA A n
        · simp [hs] at this; simp [hp, this]
        · simp [hs] at this; simp [hp, this]
      · simp [OMA.P254676.sA, hp]
  have hcount : (Set.univ : Set (Set ℕ)).Countable := by
    have : (Set.univ : Set (Set ℕ)) ⊆ OMA.P254676.sA ⁻¹' U := fun A _ => hsub A
    exact ((hU.preimage OMA.P254676.sA_inj)).mono this
  have := Set.countable_univ_iff.mp hcount
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf
