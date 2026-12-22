import OMAReductions.R_oeis_a057905_R1

-- Reduction oeis-a057905.R1.H1.R1 of step oeis-a057905.R1.H1
-- Credit: @GodGMN

namespace OMA.R_oeis_a057905_R1_H1_R1

def H1 : Prop :=
  Disjoint
    {s : ℕ | ∃ a b : Fin 20000, (a.val ^ 3) % 63 = 8 ∧ (b.val ^ 3) % 63 = 8 ∧
      s = a.val ^ 3 + b.val ^ 3}
    {s : ℕ | ∃ c d : Fin 20000, (c.val ^ 3) % 63 = 8 ∧ (d.val ^ 3) % 63 = 8 ∧
      s + c.val ^ 3 + d.val ^ 3 = 7373170279850}

def H2 : Prop :=
  Disjoint
    {s : ℕ | ∃ a b : Fin 20000, (a.val ^ 3) % 63 = 35 ∧ (b.val ^ 3) % 63 = 62 ∧
      s = a.val ^ 3 + b.val ^ 3}
    {s : ℕ | ∃ c d : Fin 20000, (c.val ^ 3) % 63 = 62 ∧ (d.val ^ 3) % 63 = 62 ∧
      s + c.val ^ 3 + d.val ^ 3 = 7373170279850}

lemma cube9 (x : ℕ) : x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0 < 9)
  interval_cases x % 9 <;> decide

lemma cube63 (x : ℕ) (h : x^3 % 9 = 8) :
    x^3 % 63 = 8 ∨ x^3 % 63 = 35 ∨ x^3 % 63 = 62 := by
  have ht : ∀ i : Fin 63, i.val^3 % 9 = 8 →
      i.val^3 % 63 = 8 ∨ i.val^3 % 63 = 35 ∨ i.val^3 % 63 = 62 := by decide
  specialize ht ⟨x % 63, Nat.mod_lt _ (by decide)⟩
  simp only at ht
  have hm : (x % 63)^3 % 9 = x^3 % 9 := by
    rw [Nat.pow_mod (x % 63) 3 9, Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 63), ← Nat.pow_mod]
  simpa only [← Nat.pow_mod] using ht (hm.trans h)

lemma small (x : ℕ) (h : x^3 ≤ 7373170279850) : x < 20000 := by
  by_contra! hn
  have hh := Nat.pow_le_pow_left hn 3
  omega

lemma residues (a b c d : ℕ)
    (ha : a = 8 ∨ a = 35 ∨ a = 62)
    (hb : b = 8 ∨ b = 35 ∨ b = 62)
    (hc : c = 8 ∨ c = 35 ∨ c = 62)
    (hd : d = 8 ∨ d = 35 ∨ d = 62)
    (hs : (a + b + c + d) % 63 = 32) :
    (a = 8 ∧ b = 8 ∧ c = 8 ∧ d = 8) ∨
      (a = 35 ∧ b = 62 ∧ c = 62 ∧ d = 62) ∨
      (a = 62 ∧ b = 35 ∧ c = 62 ∧ d = 62) ∨
      (a = 62 ∧ b = 62 ∧ c = 35 ∧ d = 62) ∨
      (a = 62 ∧ b = 62 ∧ c = 62 ∧ d = 35) := by
  rcases ha with rfl | rfl | rfl
  all_goals rcases hb with rfl | rfl | rfl
  all_goals rcases hc with rfl | rfl | rfl
  all_goals rcases hd with rfl | rfl | rfl
  all_goals norm_num at *

theorem main : H1 → H2 → OMA.R_oeis_a057905_R1.H1 := by
  intro h1 h2
  rw [H1, Set.disjoint_left] at h1
  rw [H2, Set.disjoint_left] at h2
  refine ⟨by decide, ?_⟩
  rintro ⟨a,b,c,d,_,_,_,_,hs⟩
  have ba := small a (by omega)
  have bb := small b (by omega)
  have bc := small c (by omega)
  have bd := small d (by omega)
  have all9 : a^3 % 9 = 8 ∧ b^3 % 9 = 8 ∧ c^3 % 9 = 8 ∧ d^3 % 9 = 8 := by
    have := cube9 a
    have := cube9 b
    have := cube9 c
    have := cube9 d
    omega
  obtain ⟨a9,b9,c9,d9⟩ := all9
  have hs63 := congrArg (fun n : ℕ => n % 63) hs
  have hsum : (a^3 % 63 + b^3 % 63 + c^3 % 63 + d^3 % 63) % 63 = 32 := by
    simpa [Nat.add_mod] using hs63
  have pats := residues _ _ _ _ (cube63 _ a9) (cube63 _ b9) (cube63 _ c9) (cube63 _ d9) hsum
  rcases pats with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
  · apply @h1 (a^3 + b^3)
    · exact ⟨⟨a,ba⟩,⟨b,bb⟩,ha,hb,rfl⟩
    · exact ⟨⟨c,bc⟩,⟨d,bd⟩,hc,hd,by change a^3 + b^3 + c^3 + d^3 = 7373170279850; omega⟩
  · apply @h2 (a^3 + b^3)
    · exact ⟨⟨a,ba⟩,⟨b,bb⟩,ha,hb,rfl⟩
    · exact ⟨⟨c,bc⟩,⟨d,bd⟩,hc,hd,by change a^3 + b^3 + c^3 + d^3 = 7373170279850; omega⟩
  · apply @h2 (b^3 + a^3)
    · exact ⟨⟨b,bb⟩,⟨a,ba⟩,hb,ha,rfl⟩
    · exact ⟨⟨c,bc⟩,⟨d,bd⟩,hc,hd,by change b^3 + a^3 + c^3 + d^3 = 7373170279850; omega⟩
  · apply @h2 (c^3 + a^3)
    · exact ⟨⟨c,bc⟩,⟨a,ba⟩,hc,ha,rfl⟩
    · exact ⟨⟨b,bb⟩,⟨d,bd⟩,hb,hd,by change c^3 + a^3 + b^3 + d^3 = 7373170279850; omega⟩
  · apply @h2 (d^3 + a^3)
    · exact ⟨⟨d,bd⟩,⟨a,ba⟩,hd,ha,rfl⟩
    · exact ⟨⟨b,bb⟩,⟨c,bc⟩,hb,hc,by change d^3 + a^3 + b^3 + c^3 = 7373170279850; omega⟩

end OMA.R_oeis_a057905_R1_H1_R1
