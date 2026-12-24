import OMAReductions.R_Erdos261_erdos_261_parts_iii_R1

namespace OMA.R_Erdos261_erdos_261_parts_iii_R1_H1_R1

/-- Open finite concentration problem. The central window for the signed weights
1·2^(n-1), 2·2^(n-2), ..., n contains unboundedly many sign words.
Only the terminal sum is tested. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (w : Fin (2^k + 1) → ℕ → Bool),
    (∀ a b, a ≠ b → ∃ i < n, w a i ≠ w b i) ∧
    ∀ a, |∑ i ∈ Finset.range n, (if w a i then (1 : ℤ) else -1) *
      (↑i + 1) * 2^(n-1-i)| < (n : ℤ) + 2

/-- Finite arithmetic lemma. Expand the recurrence to obtain the terminal sum,
then propagate the strict bound backwards using 2|x i| ≤ |x (i+1)| + i+1. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : ℕ → Bool),
    |∑ i ∈ Finset.range n, (if w i then (1 : ℤ) else -1) *
      (↑i + 1) * 2^(n-1-i)| < (n : ℤ) + 2 →
    ∃ x : ℕ → ℤ, x 0 = 0 ∧ (∀ i < n,
      x (i+1) = 2 * x i + (if w i then (↑i + 1 : ℤ) else -(↑i + 1))) ∧
      ∀ i ≤ n, |x i| < (i : ℤ) + 2

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_iii_R1.H1 := by
  intro count liftWord
  let T := fun p : ℕ × ℕ =>
    (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)
  let r := fun i : ℕ => T^[i] (1, 2)
  have step (i : ℕ) : r (i+1) = T (r i) := Function.iterate_succ_apply' T i _
  have level (i : ℕ) : (r i).1 = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step]; exact congrArg Nat.succ ih
  change {i : ℕ | (r i).2 = i + 2}.Infinite
  intro fin
  obtain ⟨m, hm⟩ := fin.bddAbove
  obtain ⟨n, w, distinct, small⟩ := count (m+1)
  obtain ⟨a, b, hab, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => fun i : Fin (m+1) => w a i.val) (by simp)
  obtain ⟨x, x0, xs, xb⟩ := liftWord n (w a) (small a)
  obtain ⟨y, y0, ys, yb⟩ := liftWord n (w b) (small b)
  -- The magnitude is independent of the signs, including at ties.
  have track (i : ℕ) (hi : i ≤ n) :
      x i = ((r i).2 : ℤ) - (i + 2 : ℕ) ∨
      x i = (↑(i + 2) : ℤ) - (r i).2 := by
    induction i with
    | zero => left; rw [x0]; rfl
    | succ i ih =>
      have h := ih (by omega)
      have d := abs_lt.mp (xb (i+1) hi)
      rw [step, xs i hi]
      rw [xs i hi] at d
      simp only [T, level]
      cases hw : w a i <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at d ⊢ <;> split <;> omega
  have agree (i : ℕ) (hi : i < n) (eq : x i = y i) : w a i = w b i := by
    by_cases h : i ≤ m
    · exact congrFun same ⟨i, by omega⟩
    have nz : (r i).2 ≠ i + 2 := fun e => h (hm (show i ∈ {j | (r j).2 = j+2} from e))
    have tr := track i hi.le
    have u := abs_lt.mp (xb (i+1) hi)
    have v := abs_lt.mp (yb (i+1) hi)
    rw [xs i hi] at u
    rw [ys i hi, ← eq] at v
    cases ha : w a i <;> cases hb : w b i <;> simp [ha, hb] at u v ⊢ <;> omega
  obtain ⟨i, hi, diff⟩ := distinct a b hab
  apply diff
  apply agree i hi
  clear diff
  induction i with
  | zero => exact x0.trans y0.symm
  | succ i ih =>
    have e := ih (by omega)
    rw [xs i (by omega), ys i (by omega), agree i (by omega) e, e]

end OMA.R_Erdos261_erdos_261_parts_iii_R1_H1_R1
