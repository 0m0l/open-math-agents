import OMAStatements.S_mo_104870
import Mathlib

-- Problem: mo-104870
-- Upstream: https://mathoverflow.net/questions/104870
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_104870 Finset
namespace OMA.Aux_mo_104870

variable {n d : ℕ}

lemma fs (f : Fin n → ℚ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma fc (p : Fin n → Bool) :
    (finCount p : ℚ) = ∑ i, if p i then (1 : ℚ) else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    simp [Fin.last, apply_ite Nat.cast]

lemma constAdj (G : RegGraph n d) (i : Fin n) :
    adjMul G (fun _ => 1) i = (d : ℚ) := by
  rw [adjMul, fs, ← fc, G.deg_eq]

lemma symAdj (G : RegGraph n d) (u v : Fin n → ℚ) :
    innerProd (adjMul G u) v = innerProd u (adjMul G v) := by
  simp only [innerProd, adjMul, fs, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [G.symm j i]
  split <;> simp

lemma radius (G : RegGraph n d) (l : ℚ) (v : Fin n → ℚ)
    (h : IsEigenvector G l v) : l * l ≤ (d : ℚ) * d := by
  obtain ⟨k,hk⟩ := h.1
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) ⟨k,mem_univ _⟩
  have hp := lt_of_lt_of_le (abs_pos.mpr hk) (hi k (mem_univ _))
  have hl : |l| ≤ (d : ℚ) := by
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, ← h.2, ← constAdj G i]
    simp only [adjMul, fs, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    split
    · simpa using hi j hj
    · simp
  simpa [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg l) hl 2

lemma meanZero (G : RegGraph n d) (l : ℚ) (v : Fin n → ℚ)
    (h : IsEigenvector G l v) (hne : l ≠ (d : ℚ)) : finSum v = 0 := by
  have e := symAdj G v (fun _ => 1)
  simp only [innerProd, h.2, constAdj, mul_one, fs, ← mul_sum, ← sum_mul] at e
  rw [fs]
  apply (mul_eq_zero.mp (show (l - (d : ℚ)) * (∑ i, v i) = 0 by
    rw [sub_mul, e, mul_comm, sub_self])).resolve_left (sub_ne_zero.mpr hne)

lemma cs (s : Finset (Fin n)) (v : Fin n → ℚ) :
    (∑ i ∈ s, v i) * (∑ i ∈ s, v i) ≤ (s.card : ℚ) * ∑ i ∈ s, v i * v i := by
  simpa [sq] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℚ)) v

lemma ceiling (v : Fin n → ℚ) (hv : finSum v = 0) (hn : 1 ≤ n) (i : Fin n) :
    (n : ℚ) * (v i * v i) ≤ ((n - 1 : ℕ) : ℚ) * normSq v := by
  rw [fs] at hv
  have h := cs (univ.erase i) v
  rw [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), hv,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub hn] at h
  rw [normSq, fs, Nat.cast_sub hn]
  push_cast at *
  linarith

lemma clique (d : ℕ) (v : Fin (d+1) → ℚ) (hne : ∃ i, v i ≠ 0) (hv : finSum v = 0) :
    IsEigenvector (completeRegGraph d) (-1) v := by
  refine ⟨hne, fun i => ?_⟩
  rw [fs] at hv
  rw [adjMul, fs]
  simp only [completeRegGraph, decide_eq_true_eq, ne_eq, ← Fin.ext_iff, ite_not]
  have e : ∀ x, (if i = x then 0 else v x) = v x - (if i = x then v x else 0) := by
    intro x
    split <;> simp
  simp_rw [e]
  simp [sum_sub_distrib, hv]

lemma flat (d : ℕ) :
    ∃ v, IsEigenvector (twoCliqueGraph d) (d : ℚ) v ∧ finSum v = 0 ∧
      ((((d+1)+(d+1) : ℕ) : ℚ)) * fourthSum v = normSq v * normSq v := by
  let v : Fin ((d+1)+(d+1)) → ℚ := fun i => if i.val < d+1 then 1 else -1
  refine ⟨v, ⟨⟨0, by simp [v]⟩, ?_⟩, ?_, ?_⟩
  · intro i
    rw [← constAdj (twoCliqueGraph d) i]
    simp only [adjMul, fs, sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases h : (twoCliqueGraph d).adj i j = true
    · simp only [h, if_true, one_mul]
      simp only [twoCliqueGraph, decide_eq_true_eq] at h
      rcases h.2 with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · simp only [v, if_pos hi, if_pos hj]
      · simp only [v, if_neg (not_lt.mpr hi), if_neg (not_lt.mpr hj)]
    · simp [h]
  · rw [fs, Fin.sum_univ_add]
    have left (i : Fin (d+1)) : v (i.castAdd (d+1)) = 1 := if_pos i.isLt
    have right (i : Fin (d+1)) : v (i.natAdd (d+1)) = -1 := by
      apply if_neg
      change ¬ d+1+i.val < d+1
      omega
    simp only [left, right]
    simp
  · have e : ∀ i, v i * v i = 1 := by
      intro i
      unfold v
      split <;> simp
    simp [fourthSum, normSq, fs, e]

lemma sparse (d : ℕ) (hd : 3 ≤ d) :
    ∃ v, IsEigenvector (twoCliqueGraph d) (-1) v ∧ normSq v = 2 ∧ fourthSum v = 2 := by
  let a : Fin ((d+1)+(d+1)) := ⟨0, by omega⟩
  let b : Fin ((d+1)+(d+1)) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let v := fun i => (if a = i then (1 : ℚ) else 0) - (if b = i then 1 else 0)
  have e (i) : v i * v i = (if a = i then (1 : ℚ) else 0) + (if b = i then 1 else 0) := by
    by_cases ha : a = i
    · subst i
      simp [v, Ne.symm hab]
    by_cases hb : b = i <;> simp [v, ha, hb]
  have e' (i) : (v i * v i) * (v i * v i) = v i * v i := by
    unfold v
    split <;> split <;> norm_num
  refine ⟨v, ⟨⟨a, by simp [v, Ne.symm hab]⟩, ?_⟩, ?_, ?_⟩
  · intro i
    let G := twoCliqueGraph d
    have t (j) : (if G.adj i j then v j else 0) =
        (if a = j then (if G.adj i a then (1 : ℚ) else 0) else 0) -
        (if b = j then (if G.adj i b then (1 : ℚ) else 0) else 0) := by
      by_cases ha : a = j
      · subst j
        simp [v, Ne.symm hab]
      by_cases hb : b = j
      · subst j
        simp [v, hab]
        split <;> simp
      simp [v, ha, hb]
    change adjMul G v i = _
    rw [adjMul, fs]
    simp_rw [t]
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    simp only [G, twoCliqueGraph, decide_eq_true_eq, v, Fin.ext_iff, a, b]
    split_ifs <;> first | norm_num; done | omega
  · rw [normSq, fs]
    simp_rw [e]
    norm_num [sum_add_distrib]
  · rw [fourthSum, fs]
    simp_rw [e', e]
    norm_num [sum_add_distrib]

end OMA.Aux_mo_104870

open OMA.Aux_mo_104870

theorem OMA.solution : type_of% @OMA.S_mo_104870.main := by
  refine ⟨fun _ _ G => ⟨symAdj G, constAdj G, radius G, meanZero G⟩, ?_,
    clique, ?_, ?_, ?_, fun d hd => ⟨flat d, sparse d hd⟩⟩
  · intro n v hv
    refine ⟨?_, ceiling v hv, ?_⟩
    · intro hn
      obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => v j * v j)
        ⟨⟨0,hn⟩,mem_univ _⟩
      refine ⟨i, ?_⟩
      rw [normSq, fs]
      exact (sum_le_sum hi).trans_eq (by simp)
    · simpa [normSq, fourthSum, fs] using cs univ (fun i => v i * v i)
  · refine ⟨fun i => if i.val < 2 then 1 else -1, ?_⟩
    unfold IsEigenvector
    simp only [adjMul, normSq, fourthSum, fs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide +kernel
  · refine ⟨fun i => if i.val = 0 then 3 else -1, ?_⟩
    unfold IsEigenvector
    simp only [adjMul, normSq, fs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide +kernel
  · refine ⟨fun i => if i.val < 4 then 1 else -1, ?_⟩
    unfold IsEigenvector
    simp only [adjMul, normSq, fourthSum, fs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide +kernel
