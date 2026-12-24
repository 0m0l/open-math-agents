import OMAReductions.R_mse_1159159_R1

namespace OMA.R_mse_1159159_R1_H2_R1

/-- Even integers above `10000` with `n ≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∃ N : Finset ℕ, (∀ m ∈ N, 0 < m) ∧
    ∀ n : ℕ, 10000 < n → n % 4 = 0 →
      ∃ a b : ℕ, (a.Prime ∨ a ∈ N) ∧ (b.Prime ∨ b ∈ N) ∧ n = a + b

/-- Even integers above `10000` with `n ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∃ N : Finset ℕ, (∀ m ∈ N, 0 < m) ∧
    ∀ n : ℕ, 10000 < n → n % 4 = 2 →
      ∃ a b : ℕ, (a.Prime ∨ a ∈ N) ∧ (b.Prime ∨ b ∈ N) ∧ n = a + b

theorem main : H1 → H2 → OMA.R_mse_1159159_R1.H2 := by
  rintro ⟨N1, hpos1, h1⟩ ⟨N2, hpos2, h2⟩
  refine ⟨N1 ∪ N2, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp hm with h | h
    · exact hpos1 m h
    · exact hpos2 m h
  · intro n hgt he
    have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    rcases hmod with h0 | h2m
    · obtain ⟨a, b, ha, hb, hab⟩ := h1 n hgt h0
      refine ⟨a, b, ?_, ?_, hab⟩
      · exact ha.imp id (fun h => Finset.mem_union_left N2 h)
      · exact hb.imp id (fun h => Finset.mem_union_left N2 h)
    · obtain ⟨a, b, ha, hb, hab⟩ := h2 n hgt h2m
      refine ⟨a, b, ?_, ?_, hab⟩
      · exact ha.imp id (fun h => Finset.mem_union_right N1 h)
      · exact hb.imp id (fun h => Finset.mem_union_right N1 h)

end OMA.R_mse_1159159_R1_H2_R1
