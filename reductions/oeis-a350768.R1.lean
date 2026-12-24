import OMAStatements.S_oeis_a350768

-- Credit: @TheBeems
-- Histogram and emission: OEIS A350768, desk #657054, #1801948, #2413402.
-- Historical peaks also occur in desk #2486808.
namespace OMA.R_oeis_a350768_R1

open OMA.S_oeis_a350768

def H1 : Prop :=
  ∀ t : ℕ, ∃ k : ℕ, 0 < k ∧ a (t + 2) =
    k * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ s : ℕ,
    B < ((terms s).toFinset.filter fun x => (terms s).count x = k).card

def H3 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a350768.main := by
  intro h1 h2 h3 v hv
  let q := fun k t : ℕ => ((terms t).toFinset.filter fun x => (terms t).count x = k).card
  have single : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ t : ℕ, N ≤ t → v < q k t := by
    intro k hk
    obtain ⟨C, N, hc⟩ := h3 k hk
    obtain ⟨s, hs⟩ := h2 k hk (C * v)
    refine ⟨N + s, ?_⟩
    intro t ht
    by_contra! h
    exact (not_le_of_gt hs) ((hc t (by omega) s (by omega)).trans (Nat.mul_le_mul_left C h))
  have allK : ∀ m : ℕ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      ∀ k : ℕ, 0 < k → k ≤ m → v < q k t := by
    intro m
    induction m with
    | zero => exact ⟨0, by intros; omega⟩
    | succ m ih =>
      obtain ⟨A, ha⟩ := ih
      obtain ⟨B, hb⟩ := single (m + 1) (by omega)
      refine ⟨A + B, ?_⟩
      intro t ht k hk hm
      by_cases he : k = m + 1
      · subst k
        exact hb t (by omega)
      · exact ha t (by omega) k hk (by omega)
  obtain ⟨N, hn⟩ := allK v
  apply (Set.finite_Iic (N + 1)).subset
  intro n h
  change n ≤ N + 1
  by_contra! hlarge
  obtain ⟨k, hk, he⟩ := h1 (n - 2)
  rw [show n - 2 + 2 = n by omega, h.2] at he
  have hd : k ∣ v := ⟨q k (n - 2), he⟩
  have hq : q k (n - 2) ∣ v := ⟨k, he.trans (Nat.mul_comm _ _)⟩
  exact (not_le_of_gt (hn (n - 2) (by omega) k hk (Nat.le_of_dvd hv hd)))
    (Nat.le_of_dvd hv hq)

end OMA.R_oeis_a350768_R1
