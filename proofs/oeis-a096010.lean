import OMAStatements.S_oeis_a096010

namespace OMA.P_oeis_a096010

open OMA.S_oeis_a096010

/-- The good region: positive, and either at most `q = 2^n + 1` or even and at most `2q`. -/
def Good (n s : ℕ) : Prop := 0 < s ∧ (s ≤ 2 ^ n + 1 ∨ (2 ∣ s ∧ s ≤ 2 * (2 ^ n + 1)))

lemma q_odd {n : ℕ} (hn : 1 ≤ n) : ¬ 2 ∣ 2 ^ n + 1 := by
  have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  omega

lemma step_even {n s : ℕ} (h : 2 ∣ s) : step n s = s / 2 := if_pos h

lemma step_odd {n s : ℕ} (h : ¬ 2 ∣ s) : step n s = s + (2 ^ n + 1) := if_neg h

lemma step_pos {n s : ℕ} (hs : 0 < s) : 0 < step n s := by
  by_cases h : 2 ∣ s
  · rw [step_even h]; omega
  · rw [step_odd h]; positivity

lemma iter_pos {n s : ℕ} (hs : 0 < s) (k : ℕ) : 0 < (step n)^[k] s := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_pos ih

lemma good_step {n s : ℕ} (hn : 1 ≤ n) (h : Good n s) : Good n (step n s) := by
  have hq := q_odd hn
  unfold Good step at *
  generalize 2 ^ n + 1 = q at *
  split_ifs with he <;> omega

lemma good_iter {n s : ℕ} (hn : 1 ≤ n) (h : Good n s) (k : ℕ) : Good n ((step n)^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact good_step hn ih

/-- Every positive start comes down to at most `q`. -/
lemma reach {n : ℕ} (hn : 1 ≤ n) : ∀ s, 0 < s → ∃ k, (step n)^[k] s ≤ 2 ^ n + 1 := by
  have hq := q_odd hn
  have h2n : 0 < 2 ^ n := by positivity
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    by_cases hsq : s ≤ 2 ^ n + 1
    · exact ⟨0, hsq⟩
    by_cases he : 2 ∣ s
    · obtain ⟨k, hk⟩ := ih (s / 2) (by omega) (by omega)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, step_even he]; exact hk⟩
    · have he' : 2 ∣ s + (2 ^ n + 1) := by omega
      obtain ⟨k, hk⟩ := ih ((s + (2 ^ n + 1)) / 2) (by omega) (by omega)
      refine ⟨k + 2, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_odd he, step_even he']
      exact hk

lemma good_of_reach {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) : ∃ k, Good n ((step n)^[k] s) := by
  obtain ⟨k, hk⟩ := reach hn s hs
  exact ⟨k, iter_pos hs k, Or.inl hk⟩

/-- A positive periodic point lies in the good region. -/
lemma good_of_periodic {n x p : ℕ} (hn : 1 ≤ n) (hx : 0 < x) (hp : 0 < p)
    (hper : (step n)^[p] x = x) : Good n x := by
  obtain ⟨k, hk⟩ := good_of_reach hn hx
  have hm : (step n)^[p * k] x = x := Function.IsPeriodicPt.mul_const hper k
  have hle : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  have e : (step n)^[p * k - k] ((step n)^[k] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hm]
  rw [← e]
  exact good_iter hn hk _

lemma not_dvd_iter {n r : ℕ} (hr : ¬ (2 ^ n + 1) ∣ r) (j : ℕ) : ¬ (2 ^ n + 1) ∣ (step n)^[j] r := by
  induction j with
  | zero => exact hr
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    unfold step
    split_ifs with he
    · intro h
      exact ih ((Nat.div_mul_cancel he) ▸ Dvd.dvd.mul_right h 2)
    · intro h
      exact ih ((Nat.dvd_add_left (dvd_refl _)).1 h)

end OMA.P_oeis_a096010

open OMA.S_oeis_a096010 OMA.P_oeis_a096010 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096010.main := by
  intro n hn
  have hq := q_odd hn
  refine ⟨?_, ?_, ?_⟩
  · -- every positive start reaches a periodic point
    intro s hs
    obtain ⟨k₀, hk₀⟩ := good_of_reach hn hs
    obtain ⟨i, j, hij, he⟩ := (Set.finite_Icc 1 (2 * (2 ^ n + 1))).exists_lt_map_eq_of_forall_mem
      (f := fun i => (step n)^[i] ((step n)^[k₀] s)) (fun i => by
        have g := good_iter hn hk₀ i
        unfold Good at g
        simp only [Set.mem_Icc]
        omega)
    refine ⟨i + k₀, j - i, by omega, ?_⟩
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, he]
  · -- finitely many periodic points
    refine (Set.finite_Icc 0 (2 * (2 ^ n + 1))).subset ?_
    rintro x ⟨hx, p, hp, hper⟩
    have g := good_of_periodic hn hx hp hper
    unfold Good at g
    simp only [Set.mem_Icc]
    omega
  · refine ⟨⟨by positivity, 2 ^ n + 1, 0, 2, by norm_num, ?_, rfl, ?_⟩, ?_⟩
    · -- B is periodic with period 2: B -> 2B -> B
      have h2 : 2 ∣ (2 ^ n + 1) + (2 ^ n + 1) := ⟨2 ^ n + 1, by ring⟩
      have h2n : 0 < 2 ^ n := by positivity
      rw [Function.iterate_succ_apply, Function.iterate_one, step_odd hq, step_even h2]
      omega
    · -- no smaller start reaches B: multiples of B never appear from a non-multiple
      intro r hr0 hrs j hj
      exact not_dvd_iter (n := n) (r := r) (fun h => by
        have := Nat.le_of_dvd hr0 h
        omega) j (hj ▸ dvd_refl _)
    · -- any start discovering a new cycle is at most B
      rintro s ⟨hs, x, k, p, hp, hper, hk, hr⟩
      by_contra hlt
      have hx : 0 < x := hk ▸ iter_pos hs k
      have g := good_of_periodic hn hx hp hper
      unfold Good at g
      by_cases hxq : x ≤ 2 ^ n + 1
      · exact hr x hx (by omega) 0 rfl
      · have he : 2 ∣ x := by omega
        refine hr (x / 2) (by omega) (by omega) (p - 1) ?_
        have e : step n x = x / 2 := step_even he
        rw [← e, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
        exact hper
