import OMAStatements.S_mo_152248

open OMA.S_mo_152248

private lemma iter_preserves {α : Type*} {f : α → α} {g : α → ℤ}
    (hf : ∀ x, g (f x) = g x) : ∀ n x, g (f^[n] x) = g x
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply, iter_preserves hf n (f x), hf x]

private lemma iter_inv {α : Type*} {f g : α → α}
    (hfg : ∀ x, g (f x) = x) : ∀ n x, g^[n] (f^[n] x) = x
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iter_inv hfg n (f x), hfg x]

private lemma evalPair_preserves {k : ℕ} (i : Fin k) :
    ∀ (P : SRL k), modifies i P = false →
      (∀ r : Fin k → ℤ, (evalPair P).1 r i = r i) ∧
      (∀ r : Fin k → ℤ, (evalPair P).2 r i = r i)
  | .inc j, h => by
    have hne : i ≠ j := by
      intro heq; subst heq; simp [modifies] at h
    exact ⟨fun r => if_neg hne, fun r => if_neg hne⟩
  | .dec j, h => by
    have hne : i ≠ j := by
      intro heq; subst heq; simp [modifies] at h
    exact ⟨fun r => if_neg hne, fun r => if_neg hne⟩
  | .seq P Q, h => by
    simp only [modifies, Bool.or_eq_false_iff] at h
    have ⟨hp1, hp2⟩ := evalPair_preserves i P h.1
    have ⟨hq1, hq2⟩ := evalPair_preserves i Q h.2
    exact ⟨fun r => by simp [evalPair, hq1, hp1], fun r => by simp [evalPair, hp2, hq2]⟩
  | .loop j P, h => by
    simp only [modifies] at h
    have ⟨hp1, hp2⟩ := evalPair_preserves i P h
    constructor
    · intro r
      dsimp only [evalPair]
      split_ifs
      · exact iter_preserves (g := fun s => s i) hp1 _ r
      · exact iter_preserves (g := fun s => s i) hp2 _ r
    · intro r
      dsimp only [evalPair]
      split_ifs
      · exact iter_preserves (g := fun s => s i) hp2 _ r
      · exact iter_preserves (g := fun s => s i) hp1 _ r

private lemma evalPair_inv {k : ℕ} :
    ∀ (P : SRL k), WellFormed P →
      (∀ r : Fin k → ℤ, (evalPair P).2 ((evalPair P).1 r) = r) ∧
      (∀ r : Fin k → ℤ, (evalPair P).1 ((evalPair P).2 r) = r)
  | .inc i, _ => by
    constructor <;> intro r <;> funext j <;> dsimp [evalPair] <;> split_ifs <;> omega
  | .dec i, _ => by
    constructor <;> intro r <;> funext j <;> dsimp [evalPair] <;> split_ifs <;> omega
  | .seq P Q, ⟨hP, hQ⟩ => by
    have ⟨hp1, hp2⟩ := evalPair_inv P hP
    have ⟨hq1, hq2⟩ := evalPair_inv Q hQ
    exact ⟨fun r => by simp [evalPair, hq1, hp1], fun r => by simp [evalPair, hp2, hq2]⟩
  | .loop i P, ⟨hP, hmod⟩ => by
    have ⟨hp1, hp2⟩ := evalPair_inv P hP
    have ⟨hpres1, hpres2⟩ := evalPair_preserves i P hmod
    constructor
    · intro r
      dsimp only [evalPair]
      by_cases h0 : 0 ≤ r i
      · rw [if_pos h0]
        have hri : ((evalPair P).1^[(r i).toNat] r) i = r i :=
          iter_preserves (g := fun s => s i) hpres1 _ r
        rw [if_pos (hri.symm ▸ h0), hri]
        exact iter_inv hp1 _ r
      · rw [if_neg h0]
        have hri : ((evalPair P).2^[(-r i).toNat] r) i = r i :=
          iter_preserves (g := fun s => s i) hpres2 _ r
        rw [if_neg (hri.symm ▸ h0), hri]
        exact iter_inv hp2 _ r
    · intro r
      dsimp only [evalPair]
      by_cases h0 : 0 ≤ r i
      · rw [if_pos h0]
        have hri : ((evalPair P).2^[(r i).toNat] r) i = r i :=
          iter_preserves (g := fun s => s i) hpres2 _ r
        rw [if_pos (hri.symm ▸ h0), hri]
        exact iter_inv hp2 _ r
      · rw [if_neg h0]
        have hri : ((evalPair P).1^[(-r i).toNat] r) i = r i :=
          iter_preserves (g := fun s => s i) hpres1 _ r
        rw [if_neg (hri.symm ▸ h0), hri]
        exact iter_inv hp1 _ r

private lemma iter_inc1 (n : ℕ) (r : Fin 2 → ℤ) :
    ((evalPair (SRL.inc (1 : Fin 2))).1^[n] r) 0 = r 0 ∧
    ((evalPair (SRL.inc (1 : Fin 2))).1^[n] r) 1 = r 1 + (n : ℤ) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih ((evalPair (SRL.inc (1 : Fin 2))).1 r)
    change _ = (if (0 : Fin 2) = 1 then r 0 + 1 else r 0) at h1
    change _ = (if (1 : Fin 2) = 1 then r 1 + 1 else r 1) + (n : ℤ) at h2
    simp only [↓reduceIte, if_neg (by decide : (0 : Fin 2) ≠ 1)] at h1 h2
    exact ⟨h1, by omega⟩

private lemma iter_dec1 (n : ℕ) (r : Fin 2 → ℤ) :
    ((evalPair (SRL.inc (1 : Fin 2))).2^[n] r) 0 = r 0 ∧
    ((evalPair (SRL.inc (1 : Fin 2))).2^[n] r) 1 = r 1 - (n : ℤ) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih ((evalPair (SRL.inc (1 : Fin 2))).2 r)
    change _ = (if (0 : Fin 2) = 1 then r 0 - 1 else r 0) at h1
    change _ = (if (1 : Fin 2) = 1 then r 1 - 1 else r 1) - (n : ℤ) at h2
    simp only [↓reduceIte, if_neg (by decide : (0 : Fin 2) ≠ 1)] at h1 h2
    exact ⟨h1, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_152248.main := by
  refine ⟨fun k P hP => evalPair_inv P hP, ⟨⟨⟨trivial, rfl⟩, trivial⟩, fun r => ?_⟩⟩
  let r' : Fin 2 → ℤ := (evalPair (SRL.loop (0 : Fin 2) (SRL.inc 1))).1 r
  have hr0 : (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 0 = r' 0 + 1 := by
    change (if (0 : Fin 2) = 0 then r' 0 + 1 else r' 0) = r' 0 + 1
    exact if_pos rfl
  have hr1 : (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 1 = r' 1 := by
    change (if (1 : Fin 2) = 0 then r' 1 + 1 else r' 1) = r' 1
    exact if_neg (by decide : (1 : Fin 2) ≠ 0)
  rw [hr0, hr1]
  have hr' : r' 0 = r 0 ∧ r' 1 = r 1 + r 0 := by
    dsimp only [r', evalPair]
    by_cases h0 : 0 ≤ r 0
    · rw [if_pos h0]
      obtain ⟨h1, h2⟩ := iter_inc1 (r 0).toNat r
      dsimp only [evalPair] at h1 h2
      exact ⟨h1, by omega⟩
    · rw [if_neg h0]
      obtain ⟨h1, h2⟩ := iter_dec1 (-r 0).toNat r
      dsimp only [evalPair] at h1 h2
      exact ⟨h1, by omega⟩
  exact ⟨by omega, hr'.2⟩
