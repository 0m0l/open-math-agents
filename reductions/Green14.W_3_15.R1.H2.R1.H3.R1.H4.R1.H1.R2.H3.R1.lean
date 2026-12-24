import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2

/-!
An exhaustive refinement of colour-pattern family 3 of the 108/121 endpoint proof.
All four smaller families have complete certificates in the accompanying batch.
Credit: @Egor-971 with Codex. The original target reduction is by @minimumnz;
the generic endpoint verifier is adapted from @Genbox, merged PR #37885.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = true ∧ c 122 = false)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H3 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H4 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2.H3 := by
  exact fun h1 h2 h3 h4 c a r e b patterns => patterns.elim (fun pattern => h1 c a r e b (pattern)) (fun rest => rest.elim (fun pattern => h2 c a r e b (pattern)) (fun rest => rest.elim (fun pattern => h3 c a r e b (Or.inl (pattern))) (fun rest => rest.elim (fun pattern => h4 c a r e b (Or.inl (pattern))) (fun rest => rest.elim (fun pattern => h4 c a r e b (Or.inr (pattern))) (fun rest => (fun pattern => h3 c a r e b (Or.inr (pattern))) rest)))))

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1
