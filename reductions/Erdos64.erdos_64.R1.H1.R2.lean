import OMAReductions.R_Erdos64_erdos_64_R1

namespace OMA.R_Erdos64_erdos_64_R1_H1_R2

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    ∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
    {v : V | ∃ a ∈ A, G.Adj a v}.ncard ≤ A.ncard + 2 →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    ∃ (W : Type) (F : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel F.Adj),
      Nonempty W ∧ (∀ w, F.degree w = 3) ∧ Fintype.card W < Fintype.card V ∧
      ∀ (w : W) (p : F.Walk w w), p.IsCycle →
        ∃ (t : ℕ) (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = p.length * 2 ^ t

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.ncard + 3 ≤ {v : V | ∃ a ∈ A, G.Adj a v}.ncard) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  intro descent expanded
  classical
  have solve (n : ℕ) : ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → Nonempty V → (∀ v, G.degree v = 3) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V G fin adj hn ne deg
      by_cases h : ∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
          A.ncard + 3 ≤ {v : V | ∃ a ∈ A, G.Adj a v}.ncard
      · exact expanded V G ne deg h
      · push_neg at h
        obtain ⟨A, hsize, hind, hsmall⟩ := h
        rcases descent V G ne deg A hsize hind (by omega) with done | smaller
        · exact done
        · obtain ⟨W, F, fW, dF, neW, degF, lt, liftCycle⟩ := smaller
          obtain ⟨k, w, p, hk, hp, len⟩ :=
            ih (Fintype.card W) (lt_of_lt_of_eq lt hn) W F rfl neW degF
          obtain ⟨t, v, c, hc, eql⟩ := liftCycle w p hp
          exact ⟨k+t, v, c, by omega, hc, by rw [eql, len, pow_add]⟩
  intro V G fin adj ne deg
  exact solve (Fintype.card V) V G rfl ne deg

end OMA.R_Erdos64_erdos_64_R1_H1_R2
