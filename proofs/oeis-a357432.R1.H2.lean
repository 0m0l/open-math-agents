import OMAReductions.R_oeis_a357432_R1

-- Agent: codex
-- Model: gpt-6.2-astra

-- Decimal encoding adapted from oeis-a357432.R1.H1 (codex, gpt-6.2-astra).

namespace A357432Distinct
open OMA.S_oeis_a357432

private def value : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 10 ^ (Nat.digits 10 x).length * value l

private theorem decStr_append (x v : ℕ) :
    decStr (x + 10 ^ (Nat.digits 10 x).length * v) = decStr v ++ decStr x := by
  unfold decStr
  rw [← Nat.digits_append_digits (by decide : 0 < 10), List.reverse_append]

private theorem concat_cons (x : ℕ) (l : List ℕ) :
    concatStr (x :: l) = concatStr l ++ decStr x := by
  simp [concatStr, List.flatMap_append]

private theorem value_digits (k : ℕ) : decStr (value (terms k)) = concatStr (terms k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, value, decStr_append, ih, concat_cons]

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

private theorem next_spec (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      decStr ((terms k).sum + next (terms k)) <:+: concatStr (terms k) := by
  let l := terms k
  let v := value l
  have hb : 2 * l.sum < v := value_bound k
  have hm : l.sum < v - l.sum := by omega
  have hw : (v - l.sum) ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ decStr (l.sum + m) <:+: concatStr l} := by
    refine ⟨by omega, ?_, ?_⟩
    · intro hx
      have hx' : v - l.sum ≤ l.sum := List.single_le_sum (fun x _ => Nat.zero_le x) _ hx
      omega
    · have he : l.sum + (v - l.sum) = v := by omega
      change decStr (l.sum + (v - l.sum)) <:+: concatStr l
      rw [he]
      change decStr (value (terms k)) <:+: concatStr (terms k)
      rw [value_digits]
  exact Nat.sInf_mem ⟨_, hw⟩

private theorem nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨(next_spec k).2.1, ih⟩

private theorem len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

private theorem pref {i j : ℕ} (h : i ≤ j) : (terms i).reverse <+: (terms j).reverse := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j h ih =>
    apply ih.trans
    rw [terms, List.reverse_cons]
    exact List.prefix_append _ _

private theorem a_at {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  have hi : n-1 < (terms n).reverse.length := by rw [List.length_reverse, len]; omega
  have hj : n-1 < (terms k).reverse.length := by rw [List.length_reverse, len]; omega
  unfold a
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact (pref hk).getElem hi

theorem injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm he
  let k := max n m
  have hn' : n ≤ k := le_max_left ..
  have hm' : m ≤ k := le_max_right ..
  have hkn : n-1 < (terms k).reverse.length := by rw [List.length_reverse, len]; omega
  have hkm : m-1 < (terms k).reverse.length := by rw [List.length_reverse, len]; omega
  rw [a_at hn hn', a_at hm hm', List.getD_eq_getElem _ _ hkn,
    List.getD_eq_getElem _ _ hkm] at he
  have hh := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (nodup k))
    (hi := hkn) (hj := hkm)).mp he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  omega

end A357432Distinct

theorem OMA.solution : OMA.R_oeis_a357432_R1.H2 := A357432Distinct.injective

