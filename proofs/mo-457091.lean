import OMAStatements.S_mo_457091
import Mathlib

open OMA.S_mo_457091

private def st : ℕ → ℕ × ℚ
  | 0 => (0, 0)
  | n+1 =>
    let s := (st n).2
    let a : ℚ := (-1)^n
    let m : ℕ := if 0 ≤ a*s + 1/(n+1 : ℚ) then 1 else 2
    (m, s + a*m/(n+1 : ℚ))

private def v (n : ℕ) : ℕ := (st n).1

private theorem good : ∀ i : Fin 200, 0 ≤ (-1 : ℚ)^(i.val) * (st i.val).2 + (v (i.val+1) : ℚ)/(i.val+1 : ℚ) := by
  decide +kernel

private def blocks : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | k+1, i =>
    if v i = 2 then 0 :: blocks k (i+10)
    else if v (i+10) = 1 then 1 :: blocks k (i+11)
    else 2 :: blocks k (i+11)

private theorem cert : (blocks 14 51).IsChain Next ∧
    (List.range' 51 150).map v = (((blocks 14 51).map word).flatten).take 150 := by
  decide +kernel

private theorem sum_st (n : ℕ) : S v (n+1) = (st n).2 := by
  induction n with
  | zero => simp [S, st]
  | succ n ih =>
    unfold S at ih ⊢
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp [v, st]

theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u hu h
  have agree : ∀ n, 1 ≤ n → n ≤ 200 → u n = v n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hb
      by_cases he : n = 1
      · subst n; simpa [v, st] using hu
      have hs : S u n = S v n := by
        unfold S
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        rw [ih k (by omega) (by omega) (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
      have hc (m : ℕ) : Cond u (i+1) m ↔ 0 ≤ (-1 : ℚ)^i * (st i).2 + (m : ℚ)/(i+1 : ℚ) := by
        simp [Cond, hs, sum_st]
      have hg := good ⟨i, by omega⟩
      have hv : v (i+1) = (if 0 ≤ (-1 : ℚ)^i * (st i).2 + 1/(i+1 : ℚ) then 1 else 2) := by rfl
      have hpos : 0 < v (i+1) := by rw [hv]; split <;> omega
      have hl := h (i+1) (by omega)
      have hle : u (i+1) ≤ v (i+1) := hl.2 ⟨hpos, (hc _).2 hg⟩
      have hum : 0 < u (i+1) := hl.1.1
      by_cases hf : 0 ≤ (-1 : ℚ)^i * (st i).2 + 1/(i+1 : ℚ)
      · rw [hv, if_pos hf] at hle ⊢
        omega
      · rw [hv, if_neg hf] at hle ⊢
        have ht := (hc _).1 hl.1.2
        by_contra hne
        have hh : u (i+1) = 1 := by omega
        rw [hh, Nat.cast_one] at ht
        exact hf ht
  refine ⟨blocks 14 51, cert.1, ?_⟩
  rw [← cert.2]
  apply List.map_congr_left
  intro n hn
  have hn' := List.mem_range'.mp hn
  apply agree <;> omega
