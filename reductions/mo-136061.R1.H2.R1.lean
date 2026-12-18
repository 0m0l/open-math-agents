import OMAReductions.R_mo_136061_R1

/-! Normalize the support coefficients and compare each Fourier extremizer on three degree ranges.

Credit: @Midvoy
-/

namespace OMA.R_mo_136061_R1_H2_R1

def H1 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    let ball := fun (a b : ℕ → ℝ) =>
      (a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
        ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, |∑ j ∈ Finset.range (N+1),
        (a j*Real.cos ((j:ℝ)*t)+b j*Real.sin ((j:ℝ)*t))| ≤ 1
    let score := fun (a b : ℕ → ℝ) => ∑ j ∈ Finset.range (N+1),
      (8/((j:ℝ)^2-1))*(a j^2+b j^2)
    let phased := fun (a b : ℕ → ℝ) => ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1),
      b j*Real.cos ((j:ℝ)*φ)=a j*Real.sin ((j:ℝ)*φ)
    0 < w → ∀ a b, feasible a b → (∀ A B, feasible A B → energy A B ≤ energy a b) →
      ∃ u v, ball u v ∧ (∀ A B, ball A B → score A B ≤ score u v) ∧
        (phased u v → phased a b)

def H2 : Prop :=
  ∀ (N : ℕ), 5 ≤ N → N ≤ 32 →
    let ball := fun (a b : ℕ → ℝ) =>
      (a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
        ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, |∑ j ∈ Finset.range (N+1),
        (a j*Real.cos ((j:ℝ)*t)+b j*Real.sin ((j:ℝ)*t))| ≤ 1
    let score := fun (a b : ℕ → ℝ) => ∑ j ∈ Finset.range (N+1),
      (8/((j:ℝ)^2-1))*(a j^2+b j^2)
    let phased := fun (a b : ℕ → ℝ) => ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1),
      b j*Real.cos ((j:ℝ)*φ)=a j*Real.sin ((j:ℝ)*φ)
    ∀ a b, ball a b → (∀ A B, ball A B → score A B ≤ score a b) → phased a b

def H3 : Prop :=
  ∀ (N : ℕ), 33 ≤ N → N ≤ 104 →
    let ball := fun (a b : ℕ → ℝ) =>
      (a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
        ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, |∑ j ∈ Finset.range (N+1),
        (a j*Real.cos ((j:ℝ)*t)+b j*Real.sin ((j:ℝ)*t))| ≤ 1
    let score := fun (a b : ℕ → ℝ) => ∑ j ∈ Finset.range (N+1),
      (8/((j:ℝ)^2-1))*(a j^2+b j^2)
    let phased := fun (a b : ℕ → ℝ) => ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1),
      b j*Real.cos ((j:ℝ)*φ)=a j*Real.sin ((j:ℝ)*φ)
    ∀ a b, ball a b → (∀ A B, ball A B → score A B ≤ score a b) → phased a b

def H4 : Prop :=
  ∀ (N : ℕ), 105 ≤ N → 
    let ball := fun (a b : ℕ → ℝ) =>
      (a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
        ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, |∑ j ∈ Finset.range (N+1),
        (a j*Real.cos ((j:ℝ)*t)+b j*Real.sin ((j:ℝ)*t))| ≤ 1
    let score := fun (a b : ℕ → ℝ) => ∑ j ∈ Finset.range (N+1),
      (8/((j:ℝ)^2-1))*(a j^2+b j^2)
    let phased := fun (a b : ℕ → ℝ) => ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1),
      b j*Real.cos ((j:ℝ)*φ)=a j*Real.sin ((j:ℝ)*φ)
    ∀ a b, ball a b → (∀ A B, ball A B → score A B ≤ score a b) → phased a b

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_136061_R1.H2 := by
  intro normalize small middle large w N
  dsimp only
  intro hn hw a b hf hm _
  obtain ⟨u,v,ball,best,restore⟩ := normalize w N hw a b hf hm
  apply restore
  by_cases l : N≤32
  · exact small N hn l u v ball best
  by_cases h : N≤104
  · exact middle N (by omega) h u v ball best
  exact large N (by omega) u v ball best

end OMA.R_mo_136061_R1_H2_R1
