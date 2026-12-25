import OMAStatements.S_mo_221026
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_221026

lemma copies_sum (d m : Nat) (l : List Nat) : (copies d m l).sum = d*m + l.sum := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp [copies, ih]; ring

lemma copies_pos (d m : Nat) (l : List Nat) (hd : 0 < d) (hl : ∀ e ∈ l, 0 < e) :
    ∀ e ∈ copies d m l, 0 < e := by
  induction m with
  | zero => simpa [copies] using hl
  | succ m ih =>
    intro e he
    simp only [copies, List.mem_cons] at he
    rcases he with rfl | he
    · exact hd
    · exact ih e he

lemma raw_sum (p a : Nat → Nat) (M : Nat) (ha : ∀ i, a i ≤ M) (j : Nat) :
    (raw p a j).sum ≤ M * budget p j := by
  induction j with
  | zero => simp [raw, budget]
  | succ j ih =>
    simp only [raw, budget, copies_sum]
    have := Nat.mul_le_mul_left (p j - 1) (ha j)
    nlinarith

lemma raw_pos (p a : Nat → Nat) (hp : ∀ i, 2 < p i) (j : Nat) :
    ∀ e ∈ raw p a j, 0 < e := by
  induction j with
  | zero => simp [raw]
  | succ j ih =>
    simp only [raw]
    exact copies_pos _ _ _ (by have := hp j; omega) ih

end OMA_Helpers

open OMA.S_mo_221026 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_221026.main := by
  intro T cls betti p v h0 h1 hp hv1 hv2 hvp k
  have hc : ∀ d m l, 0 < d → betti (cls (copies d m l)) = (d+1)^m * betti (cls l) := by
    intro d m l hd
    induction m with
    | zero => simp [copies]
    | succ m ih => simp only [copies]; rw [h1 _ _ hd, ih, pow_succ]; ring
  have hpos : ∀ a j, 0 < betti (cls (raw p a j)) := by
    intro a j
    induction j with
    | zero => simp [raw, h0]
    | succ j ih =>
      simp only [raw]
      rw [hc _ _ _ (by have := hp j; omega)]
      positivity
  have h2 : ∀ i m N, 0 < N → v i (2^m * N) = v i N := by
    intro i m N hN
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_comm (2^m) 2, mul_assoc, hv2 _ _ (by positivity), ih]
  have h3 : ∀ i j m N, 0 < N → v i (p j ^ m * N) = v i N + if i = j then m else 0 := by
    intro i j m N hN
    induction m with
    | zero => simp
    | succ m ih =>
      have := hp j
      rw [pow_succ, mul_comm (p j ^ m) (p j), mul_assoc, hvp _ _ _ (by positivity), ih]
      split_ifs <;> omega
  have hraw : ∀ a i j, v i (betti (cls (raw p a j))) = if i < j then a i else 0 := by
    intro a i j
    induction j with
    | zero => simp [raw, h0, hv1]
    | succ j ih =>
      simp only [raw]
      rw [hc _ _ _ (by have := hp j; omega)]
      have : p j - 1 + 1 = p j := by have := hp j; omega
      rw [this, h3 _ _ _ _ (hpos a j), ih]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, if_false]
        split_ifs <;> omega
  refine ⟨budget p k + 1, by omega, fun n => ?_⟩
  let A : (Fin k → Fin (n / (budget p k + 1) + 1)) → Nat → Nat :=
    fun x i => if h : i < k then (x ⟨i, h⟩ : Nat) else 0
  refine ⟨fun x => copies 1 (n - (raw p (A x) k).sum) (raw p (A x) k), ?_, ?_⟩
  · intro x
    have hb : (raw p (A x) k).sum ≤ n := by
      have := raw_sum p (A x) (n / (budget p k + 1)) (by
        intro i; simp only [A]; split_ifs with h
        · have := (x ⟨i, h⟩).isLt; omega
        · exact Nat.zero_le _) k
      have h4 := Nat.div_mul_le_self n (budget p k + 1)
      nlinarith
    refine ⟨?_, copies_pos _ _ _ (by omega) (raw_pos p _ hp k)⟩
    rw [copies_sum]; omega
  · intro x y hxy
    have hb := congrArg betti hxy
    rw [hc _ _ _ (by omega), hc _ _ _ (by omega)] at hb
    funext i
    apply Fin.ext
    have e1 := hraw (A x) i k
    have e2 := hraw (A y) i k
    rw [← h2 i (n - (raw p (A x) k).sum) _ (hpos _ _)] at e1
    rw [← h2 i (n - (raw p (A y) k).sum) _ (hpos _ _)] at e2
    norm_num at hb
    rw [hb] at e1
    rw [e1] at e2
    simpa [A, i.isLt] using e2
