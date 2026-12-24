import OMAReductions.R_Erdos287_erdos_287_R1_H2_R2

/-! A kernel-checked search for reciprocal sums with gaps at most two. -/

namespace Small287

def D : ℕ := 1663200

-- Common divisor of the weights with denominators at most n.
def factor (n : ℕ) : ℕ :=
  if n < 7 then 27720 else if n < 9 then 1980 else if n < 11 then 660
  else if n < 16 then 60 else if n < 25 then 30 else if n < 27 then 6
  else if n < 32 then 2 else 1

set_option maxHeartbeats 2000000 in
theorem factors : ∀ n x : Fin 38, x.val ≤ n.val → 2 ≤ x.val →
    x.val ∣ D → factor n.val ∣ D / x.val := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem sieve : ∀ x : Fin 38, 2 ≤ x.val → x.val ∣ D ∨
    ∃ p : Fin 38, Nat.Prime p.val ∧ 11 < p.val ∧ 37 < 4 * p.val ∧ p.val ∣ x.val := by
  decide +kernel

-- Search backwards from the last denominator, with remaining scaled sum r.
def possible : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | t+1, n, r =>
    decide (2 ≤ n ∧ n ∣ D ∧ factor n ∣ r ∧ D / n ≤ r) &&
      (decide (r = D / n) || possible t (n-1) (r-D/n) || possible t (n-2) (r-D/n))

set_option maxHeartbeats 2000000 in
theorem empty : ∀ n : Fin 38, possible 38 n.val D = false := by decide +kernel

end Small287

open Small287

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R2.H2 := by
  intro k hk s hs h0 h gap eq
  have lo (i : Fin k) : 2 ≤ s i :=
    le_trans h0 (hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have dv (i : Fin k) : s i ∣ D := by
    rcases sieve ⟨s i, Nat.lt_succ_of_le (h i).1⟩ (lo i) with d | ⟨p, hp⟩
    · exact d
    · exact ((h i).2 ⟨p.val, hp⟩).elim
  let w (i : Fin k) := D / s i
  have total : ∑ i, w i = D := by
    have realEq : ∑ i, (w i : ℝ) = (D : ℝ) := calc
      _ = ∑ i, (D : ℝ) * (1 / (s i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        have pos : (0 : ℝ) < s i := by exact_mod_cast (show 0 < s i from lt_of_lt_of_le (by decide) (lo i))
        rw [← mul_div_assoc, mul_one, eq_div_iff pos.ne']
        exact_mod_cast Nat.div_mul_cancel (dv i)
      _ = _ := by rw [← Finset.mul_sum, eq, mul_one]
    exact_mod_cast realEq
  let pref (i : Fin k) := ∑ j ∈ Finset.Iic i, w j
  have found (t : ℕ) (i : Fin k) (ht : s i < t) :
      possible t (s i) (pref i) = true := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      have fd : factor (s i) ∣ pref i := by
        apply Finset.dvd_sum
        intro j hj
        exact factors ⟨s i, Nat.lt_succ_of_le (h i).1⟩
          ⟨s j, Nat.lt_succ_of_le (h j).1⟩ (hs.monotone (Finset.mem_Iic.mp hj)) (lo j) (dv j)
      have le : D / s i ≤ pref i :=
        Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
      rw [possible, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨lo i, dv i, fd, le⟩, ?_⟩
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hi : i.val = 0
      · have e : Finset.Iic i = {i} := by
          ext j
          simp only [Finset.mem_Iic, Finset.mem_singleton]
          omega
        exact Or.inl (Or.inl (by simp [pref, e, w]))
      let j : Fin k := ⟨i.val - 1, by omega⟩
      have ji : j.val + 1 = i.val := by dsimp [j]; omega
      have lt : j < i := by omega
      have inc := hs lt
      have e : Finset.Iic i = insert i (Finset.Iic j) := by
        ext a
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      have sub : pref i - D / s i = pref j := by
        unfold pref
        rw [e, Finset.sum_insert (by simp [lt])]
        exact Nat.add_sub_cancel_left _ _
      have d : s i - s j ≤ 2 := by
        have u := Finset.le_sup (s := Finset.univ) (f := fun a : Fin (k-1) =>
          s ⟨a.val+1, by omega⟩ - s ⟨a.val, by omega⟩)
          (Finset.mem_univ (⟨j.val, by omega⟩ : Fin (k-1)))
        have v : (⟨j.val+1, by omega⟩ : Fin k) = i := Fin.ext ji
        rw [← gap, ← v]
        exact u
      rw [sub]
      have prev := ih j (by omega)
      rcases show s i - 1 = s j ∨ s i - 2 = s j by omega with a | a
      · exact Or.inl (Or.inr (by rw [a]; exact prev))
      · exact Or.inr (by rw [a]; exact prev)
  let b : Fin k := ⟨k-1, by omega⟩
  have top : Finset.Iic b = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    change i.val ≤ k-1
    omega
  have hb : s b < 38 := Nat.lt_succ_of_le (h b).1
  have hit := found 38 b hb
  unfold pref at hit
  rw [top, total] at hit
  exact Bool.false_ne_true ((Small287.empty ⟨s b, hb⟩).symm.trans hit)
