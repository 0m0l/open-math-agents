import OMAReductions.R_oeis_a357432_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a357432

namespace A357432Extend

private def value : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 10 ^ (Nat.digits 10 x).length * value l

private theorem decStr_append (x v : ℕ) :
    decStr (x + 10 ^ (Nat.digits 10 x).length * v) = decStr v ++ decStr x := by
  unfold decStr
  rw [← Nat.digits_append_digits (by decide : 0 < 10), List.reverse_append]

private theorem concatStr_cons (x : ℕ) (l : List ℕ) :
    concatStr (x :: l) = concatStr l ++ decStr x := by
  simp [concatStr, List.reverse_cons]

private theorem value_digits (k : ℕ) : decStr (value (terms k)) = concatStr (terms k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, value, decStr_append, ih]
    exact (concatStr_cons _ _).symm

private theorem value_bound (k : ℕ) : 2 * (terms k).sum < value (terms k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let x := next (terms k)
    let s := (terms k).sum
    let v := value (terms k)
    let B := 10 ^ (Nat.digits 10 x).length
    have hxs : x < B := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
    have hv : 2 * s < v := ih
    have hB : 1 ≤ B := by
      dsimp [B]
      exact Nat.one_le_pow _ _ (by decide)
    have hmul : B * (2 * s + 1) ≤ B * v := Nat.mul_le_mul_left B (by omega)
    have hmul' : 1 * (2 * s) ≤ B * (2 * s) := Nat.mul_le_mul_right _ hB
    change 2 * (x + s) < x + B * v
    rw [Nat.mul_add] at hmul
    omega

private theorem next_pos (k : ℕ) : 0 < next (terms k) := by
  let l := terms k
  let v := value l
  have hb : 2 * l.sum < v := value_bound k
  have hm : l.sum < v - l.sum := by omega
  have hex : ∃ m : ℕ, 0 < m ∧ m ∉ l ∧ decStr (l.sum + m) <:+: concatStr l := by
    refine ⟨v - l.sum, by omega, ?_, ?_⟩
    · intro hx
      have hx' : v - l.sum ≤ l.sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ hx
      omega
    · have he : l.sum + (v - l.sum) = v := by omega
      rw [he]
      change decStr (value (terms k)) <:+: concatStr (terms k)
      rw [value_digits]
  change 0 < sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ decStr (l.sum + m) <:+: concatStr l}
  exact (Nat.sInf_mem hex).1

private theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero =>
    intro x hx
    simp [terms] at hx
    omega
  | succ k ih =>
    intro x hx
    rw [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact next_pos k
    · exact ih _ hx

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_cons, ih]

end A357432Extend

theorem OMA.solution : OMA.R_oeis_a357432_R1.H1 := by
  intro n hn
  change 1 ≤ (terms n).reverse.getD (n - 1) 0
  have hlen : n - 1 < (terms n).reverse.length := by
    simp only [List.length_reverse, A357432Extend.terms_length]
    omega
  have hm : (terms n).reverse.getD (n - 1) 0 ∈ (terms n).reverse := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact List.getElem_mem hlen
  exact A357432Extend.terms_pos n _ (List.mem_reverse.mp hm)
