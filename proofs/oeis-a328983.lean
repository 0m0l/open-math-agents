import OMAStatements.S_oeis_a328983

open OMA.S_oeis_a328983

namespace A328983Proof

def seq (n : ℕ) : ℕ :=
  if n % 3 = 0 then n + 1 else if n % 3 = 1 then n + 2 else n + 3

lemma seq_pos (n : ℕ) : 0 < seq n := by
  unfold seq
  split <;> (try split) <;> omega

lemma seq_ne_two (n : ℕ) : seq n ≠ 2 := by
  unfold seq
  split <;> (try split) <;> omega

lemma seq_inj : Function.Injective seq := by
  intro i j h
  unfold seq at h
  (repeat' split at h) <;> omega

lemma seq_diff (i : ℕ) :
    (seq (i + 1) : ℤ) - seq i = 2 ∨ (seq (i + 1) : ℤ) - seq i = -1 := by
  unfold seq
  (repeat' split) <;> omega

lemma seq_valid : Valid seq := by
  refine ⟨seq_pos, seq_inj, ?_⟩
  intro i j h
  have hp := seq_pos j
  have hn := seq_ne_two j
  rcases seq_diff i with hd | hd <;> omega

lemma seq_lex : IsLexEarliest seq := by
  intro n
  have hn : seq n ∈ {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = seq i) ∧ f n = v} :=
    ⟨seq, seq_valid, fun _ _ => rfl, rfl⟩
  apply le_antisymm
  · apply le_csInf ⟨seq n, hn⟩
    intro v hv
    obtain ⟨f, hf, he, hv⟩ := hv
    have hp : 0 < v := hv ▸ hf.1 n
    by_cases hz : n = 0
    · subst n
      change 1 ≤ v
      omega
    have h0 : f 0 = 1 := he 0 (by omega)
    have htwo : v ≠ 2 := by
      intro ht
      by_cases h : n = 1
      · have hb := hf.2.2 0 0
        rw [show 0 + 1 = 1 by rfl, ← h, hv, ht, h0] at hb
        exact hb (by decide)
      · have h1 : f 1 = 3 := he 1 (by omega)
        have hb := hf.2.2 0 n
        rw [show 0 + 1 = 1 by rfl, h1, h0, hv, ht] at hb
        exact hb (by decide)
    have hstep : v ≠ seq (n - 1) + 1 := by
      intro ht
      have hb := hf.2.2 (n - 1) 0
      rw [show n - 1 + 1 = n by omega, he (n - 1) (by omega), h0, hv, ht] at hb
      exact hb (by omega)
    have hused : ∀ j < n, seq j ≠ v := by
      intro j hj h
      have h' : f j = f n := by rw [he j hj, h, hv]
      have := hf.2.1 h'
      omega
    by_contra! hlt
    by_cases hmod0 : v % 3 = 0
    · have hval : seq (v - 2) = v := by
        unfold seq
        split <;> (try split) <;> omega
      apply hused (v - 2) _ hval
      unfold seq at hlt
      split at hlt <;> (try split at hlt) <;> omega
    · by_cases hmod1 : v % 3 = 1
      · have hval : seq (v - 1) = v := by
          unfold seq
          split <;> (try split) <;> omega
        have hprev : seq (n - 1) ≠ v - 1 := by omega
        have hnot : ¬ v - 1 < n := fun h => hused (v - 1) h hval
        unfold seq at hlt hprev
        split at hlt <;> (try split at hlt) <;>
          split at hprev <;> (try split at hprev) <;> omega
      · have hval : seq (v - 3) = v := by
          unfold seq
          split <;> (try split) <;> omega
        apply hused (v - 3) _ hval
        unfold seq at hlt
        split at hlt <;> (try split at hlt) <;> omega
  · exact Nat.sInf_le hn

end A328983Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328983.main) := by
  intro h
  have he := h A328983Proof.seq A328983Proof.seq_lex 2 (by decide)
  have hn : ¬ InA328982 2 := he.mpr (by
    intro i
    rcases A328983Proof.seq_diff i with hd | hd <;> omega)
  exact hn (Or.inl ⟨0, rfl⟩)
