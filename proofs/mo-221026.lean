import OMAStatements.S_mo_221026
import Mathlib.Tactic

open OMA.S_mo_221026

namespace OMA.P_mo_221026

theorem copies_sum (d m : Nat) (l : List Nat) :
    (copies d m l).sum = m * d + l.sum := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    simp only [copies, List.sum_cons, ih, Nat.succ_mul]
    omega

theorem copies_pos (d m : Nat) (l : List Nat) (hd : 0 < d)
    (hl : ∀ e ∈ l, 0 < e) : ∀ e ∈ copies d m l, 0 < e := by
  induction m with
  | zero => exact hl
  | succ m ih =>
    intro e he
    simp only [copies, List.mem_cons] at he
    rcases he with rfl | he
    · exact hd
    · exact ih e he

theorem copies_score (b : List Nat → Nat)
    (hb : ∀ d l, 0 < d → b (d :: l) = (d + 1) * b l)
    (w : Nat → Nat) (d e : Nat) (hd : 0 < d)
    (hw : ∀ t, 0 < t → w ((d + 1) * t) = w t + e)
    (l : List Nat) (hl : 0 < b l) (m : Nat) :
    0 < b (copies d m l) ∧ w (b (copies d m l)) = w (b l) + m * e := by
  induction m with
  | zero => simpa [copies] using hl
  | succ m ih =>
    rw [copies, hb d _ hd, hw _ ih.1, ih.2]
    refine ⟨Nat.mul_pos (by omega) ih.1, ?_⟩
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem raw_sum_le (p a : Nat → Nat) (q : Nat) (k : Nat)
    (ha : ∀ j < k, a j ≤ q) :
    (raw p a k).sum ≤ q * budget p k := by
  induction k with
  | zero => simp [raw, budget]
  | succ k ih =>
    rw [raw, copies_sum, budget, Nat.mul_add]
    have h₁ := ih (fun j hj => ha j (by omega))
    have h₂ := Nat.mul_le_mul_right (p k - 1) (ha k (by omega))
    omega

theorem raw_pos (p a : Nat → Nat) (hp : ∀ j, 2 < p j) (k : Nat) :
    ∀ d ∈ raw p a k, 0 < d := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [raw]
    exact copies_pos _ _ _ (by have := hp k; omega) ih

theorem raw_score (b : List Nat → Nat) (p a : Nat → Nat)
    (v : Nat → Nat → Nat) (hb₀ : b [] = 1)
    (hb : ∀ d l, 0 < d → b (d :: l) = (d + 1) * b l)
    (hp : ∀ j, 2 < p j) (hv₀ : ∀ i, v i 1 = 0)
    (hv : ∀ i j t, 0 < t → v i (p j * t) = v i t + if i = j then 1 else 0)
    (i k : Nat) :
    0 < b (raw p a k) ∧ v i (b (raw p a k)) = if i < k then a i else 0 := by
  induction k with
  | zero => simp [raw, hb₀, hv₀]
  | succ k ih =>
    have hdim : 0 < p k - 1 := by have := hp k; omega
    have hfactor : p k - 1 + 1 = p k := by omega
    have hstep := copies_score b hb (v i) (p k - 1) (if i = k then 1 else 0)
      hdim (by simpa only [hfactor] using hv i k) (raw p a k) ih.1 (a k)
    rw [raw]
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    rw [ih.2]
    by_cases he : i = k
    · subst i
      simp
    · have hlt : i < k + 1 ↔ i < k := by omega
      simp [he, hlt]

end OMA.P_mo_221026

open OMA.P_mo_221026

theorem OMA.solution : type_of% @OMA.S_mo_221026.main := by
  intro T cls betti p v hb₀ hb hp hv₀ hv₂ hv k
  let b := betti ∘ cls
  let C := budget p k + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro n
  let a (x : Fin k → Fin (n / C + 1)) (j : Nat) :=
    if hj : j < k then (x ⟨j, hj⟩).val else 0
  let L (x : Fin k → Fin (n / C + 1)) := raw p (a x) k
  have hsum (x : Fin k → Fin (n / C + 1)) : (L x).sum ≤ n := by
    have hbound := raw_sum_le p (a x) (n / C) k (by
      intro j hj
      have hx := (x ⟨j, hj⟩).isLt
      simpa only [a, dif_pos hj] using (show (x ⟨j, hj⟩).val ≤ n / C by omega))
    exact hbound.trans ((Nat.mul_le_mul_left _ (show budget p k ≤ C by
      dsimp [C]; omega)).trans (Nat.div_mul_le_self n C))
  let F (x : Fin k → Fin (n / C + 1)) := copies 1 (n - (L x).sum) (L x)
  refine ⟨F, ?_, ?_⟩
  · intro x
    refine ⟨?_, copies_pos _ _ _ (by decide) (raw_pos p (a x) hp k)⟩
    dsimp only [F]
    rw [copies_sum, Nat.mul_one]
    exact Nat.sub_add_cancel (hsum x)
  · have hscore (x : Fin k → Fin (n / C + 1)) (i : Fin k) :
        v i.val (b (F x)) = (x i).val := by
      have hr := raw_score b p (a x) v hb₀ hb hp hv₀ hv i.val k
      have hpad := copies_score b hb (v i.val) 1 0 (by decide)
        (by simpa using hv₂ i.val) (L x) hr.1 (n - (L x).sum)
      dsimp only [F]
      rw [hpad.2, Nat.mul_zero, Nat.add_zero, show L x = raw p (a x) k by rfl,
        hr.2, if_pos i.isLt]
      simp [a, i.isLt]
    intro x y hxy
    funext i
    apply Fin.ext
    rw [← hscore x i, ← hscore y i]
    exact congrArg (fun t => v i.val (betti t)) hxy
