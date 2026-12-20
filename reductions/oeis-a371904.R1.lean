import OMAStatements.S_oeis_a371904

-- Credit: @TheBeems
-- Well-definedness and forced omissions: desk #671121 and #2392772.
namespace OMA.R_oeis_a371904_R1

open OMA.S_oeis_a371904

def H1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 ^ m ∈ terms n → ∃ t : ℕ, m ∈ terms t

def H2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m ∉ terms (n + 1) → ∀ T : Finset ℕ,
    (∀ x ∈ T, 1 ≤ x ∧ IsSubstring x (2 ^ m) ∧ x ∈ terms n) → T.card < m

def H3 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ S : Finset ℕ, 2 * m ≤ S.card ∧
    ∀ x ∈ S, 1 ≤ x ∧ x ≤ 10 ^ 9 * m ∧ IsSubstring x (2 ^ m)

def H4 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ n : ℕ, ∃ E : Finset ℕ, E.card ≤ m ∧
    ∀ x : ℕ, 1 ≤ x → x ≤ 10 ^ 9 * m → x ∈ terms n ∨ x ∈ E

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a371904.main := by
  intro h1 h2 h3 h4 x hx
  by_contra miss
  have grow : ∀ t : ℕ, t < 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  have gaps : ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ B ≤ m ∧ ∀ n : ℕ, m ∉ terms n := by
    intro B
    induction B with
    | zero => exact ⟨x, hx, Nat.zero_le _, fun n hn => miss ⟨n, hn⟩⟩
    | succ B ih =>
      obtain ⟨m, hm, hb, h⟩ := ih
      have hg := grow m
      refine ⟨2 ^ m, by omega, by omega, ?_⟩
      intro n hn
      obtain ⟨t, ht⟩ := h1 m n hm hn
      exact h t ht
  obtain ⟨A, ha⟩ := h3
  obtain ⟨B, hb⟩ := h4
  obtain ⟨m, hm, hlarge, h⟩ := gaps (A + B)
  obtain ⟨S, hs, hsx⟩ := ha m (by omega)
  obtain ⟨n, E, he, hex⟩ := hb m (by omega)
  have ht := h2 m n hm (h (n + 1)) (S \ E) (by
    intro y hy
    obtain ⟨hyS, hyE⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hp, hl, hi⟩ := hsx y hyS
    exact ⟨hp, hi, (hex y hp hl).resolve_right hyE⟩)
  have sub : S ⊆ (S \ E) ∪ E := by
    intro y hy
    by_cases hye : y ∈ E
    · exact Finset.mem_union.mpr (Or.inr hye)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, hye⟩))
  have hu := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

end OMA.R_oeis_a371904_R1
