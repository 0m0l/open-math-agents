import OMAStatements.S_oeis_a221218

namespace OMA.R_oeis_a221218_R3

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 570 ≤ OMA.S_oeis_a221218.b n m

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, OMA.S_oeis_a221218.b n (m + p) = OMA.S_oeis_a221218.b n m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221218.main := by
  intro h1 h2 n hn
  obtain ⟨N, p, hp, hper⟩ := h2 n hn
  have hmod : ∀ m : ℕ, ∃ k < N + p, OMA.S_oeis_a221218.b n m = OMA.S_oeis_a221218.b n k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < N + p
      · exact ⟨m, hm, rfl⟩
      · have hmp : m - p < m := Nat.sub_lt (by omega) hp
        have hN : N ≤ m - p := by omega
        obtain ⟨k, hk, heq⟩ := ih (m - p) hmp
        refine ⟨k, hk, ?_⟩
        rw [← heq, ← hper (m - p) hN, Nat.sub_add_cancel (by omega)]
  have hb : BddAbove (Set.range (OMA.S_oeis_a221218.b n)) := by
    refine ⟨(Finset.range (N + p)).sup (OMA.S_oeis_a221218.b n), ?_⟩
    rintro y ⟨m, rfl⟩
    obtain ⟨k, hk, heq⟩ := hmod m
    rw [heq]
    exact Finset.le_sup (Finset.mem_range.mpr hk)
  obtain ⟨m, hm⟩ := h1 n hn
  refine ⟨?_, N, p, hp, hper⟩
  rw [OMA.S_oeis_a221218.a, if_pos hb]
  exact hm.trans (le_csSup hb (Set.mem_range_self m))

end OMA.R_oeis_a221218_R3
