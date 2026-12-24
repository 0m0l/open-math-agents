import OMAStatements.S_oeis_a143590

namespace OMA.R_oeis_a143590_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
    (∑ i ∈ Finset.Ico m n,
      (((OMA.S_oeis_a143590.row i).count 2 : ℝ) -
        ((OMA.S_oeis_a143590.row i).count 1 : ℝ)) * (2 / 3 : ℝ) ^ i) ≤
      3 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
    -(3 / ((k + 1 : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.Ico m n,
        (((OMA.S_oeis_a143590.row i).count 2 : ℝ) -
          ((OMA.S_oeis_a143590.row i).count 1 : ℝ)) * (2 / 3 : ℝ) ^ i

section Helpers

private theorem expand_length (c : ℕ) (L : List ℕ) :
    (OMA.S_oeis_a143590.expand c L).length = L.sum := by
  induction L generalizing c with
  | nil => simp [OMA.S_oeis_a143590.expand]
  | cons e t ih =>
    simp [OMA.S_oeis_a143590.expand, List.length_append, List.length_replicate, ih]

private theorem expand_mem {c : ℕ} (hc : c = 1 ∨ c = 2) (L : List ℕ) :
    ∀ x ∈ OMA.S_oeis_a143590.expand c L, x = 1 ∨ x = 2 := by
  induction L generalizing c with
  | nil => simp [OMA.S_oeis_a143590.expand]
  | cons e t ih =>
    intro x hx
    simp only [OMA.S_oeis_a143590.expand, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, hxc⟩ | hxt
    · simpa [hxc] using hc
    · have hc' : 3 - c = 1 ∨ 3 - c = 2 := by omega
      exact ih hc' x hxt

private theorem row_mem_one_or_two (n : ℕ) :
    ∀ x ∈ OMA.S_oeis_a143590.row n, x = 1 ∨ x = 2 := by
  induction n with
  | zero => simp [OMA.S_oeis_a143590.row]
  | succ k ih =>
    cases k with
    | zero =>
      intro x hx
      simp [OMA.S_oeis_a143590.row] at hx
      exact Or.inl hx
    | succ m =>
      have hc : (if m % 2 = 0 then 2 else 1) = 1 ∨ (if m % 2 = 0 then 2 else 1) = 2 := by
        split_ifs <;> simp
      exact expand_mem hc (OMA.S_oeis_a143590.row (m + 1))

private theorem list_length_and_sum (L : List ℕ) (hL : ∀ x ∈ L, x = 1 ∨ x = 2) :
    L.length = L.count 1 + L.count 2 ∧ L.sum = L.count 1 + 2 * L.count 2 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, y = 1 ∨ y = 2 := fun y hy => hL y (List.mem_cons_of_mem x hy)
    rcases ih hxs with ⟨hlen, hsum⟩
    rcases hL x (List.mem_cons_self ..) with rfl | rfl
    · simp only [List.length_cons, List.sum_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2)]
      omega
    · simp only [List.length_cons, List.sum_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)]
      omega

private theorem a_succ_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a143590.a (n + 1) = (OMA.S_oeis_a143590.row n).sum := by
  cases n with
  | zero => omega
  | succ m =>
    unfold OMA.S_oeis_a143590.a
    exact expand_length (if m % 2 = 0 then 2 else 1) (OMA.S_oeis_a143590.row (m + 1))

private noncomputable def u (n : ℕ) : ℝ :=
  (OMA.S_oeis_a143590.a n : ℝ) * (2 / 3 : ℝ) ^ n

private noncomputable def disc (i : ℕ) : ℝ :=
  (((OMA.S_oeis_a143590.row i).count 2 : ℝ) -
    ((OMA.S_oeis_a143590.row i).count 1 : ℝ)) * (2 / 3 : ℝ) ^ i

private theorem u_step {i : ℕ} (hi : 1 ≤ i) :
    u (i + 1) - u i = (1 / 3 : ℝ) * disc i := by
  have ⟨hlen, hsum⟩ := list_length_and_sum (OMA.S_oeis_a143590.row i) (row_mem_one_or_two i)
  have hlenR : (OMA.S_oeis_a143590.a i : ℝ) =
      ((OMA.S_oeis_a143590.row i).count 1 : ℝ) +
        ((OMA.S_oeis_a143590.row i).count 2 : ℝ) := by
    unfold OMA.S_oeis_a143590.a
    exact_mod_cast hlen
  have hsumR : (OMA.S_oeis_a143590.a (i + 1) : ℝ) =
      ((OMA.S_oeis_a143590.row i).count 1 : ℝ) +
        2 * ((OMA.S_oeis_a143590.row i).count 2 : ℝ) := by
    rw [a_succ_eq_sum hi]
    exact_mod_cast hsum
  unfold u disc
  rw [hsumR, hlenR, pow_succ]
  ring

private theorem u_telescope {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    u n - u m = (1 / 3 : ℝ) * ∑ i ∈ Finset.Ico m n, disc i := by
  have hsum := Finset.sum_Ico_sub (f := u) hmn
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
  exact u_step (le_trans hm hmi)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143590.main := by
  intro h1 h2
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    rcases h1 k with ⟨N1, hN1⟩
    rcases h2 k with ⟨N2, hN2⟩
    let N : ℕ := max 1 (max N1 N2)
    have hbound : ∀ m n : ℕ, N ≤ m → m ≤ n → |u n - u m| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      intro m n hm hmn
      have hm1 : 1 ≤ m := le_trans (le_max_left 1 _) hm
      have hmN1 : N1 ≤ m := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hm
      have hmN2 : N2 ≤ m := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hm
      have hub := hN1 m n hmN1 hmn
      have hlb := hN2 m n hmN2 hmn
      have htel : u n - u m = (1 / 3 : ℝ) * ∑ i ∈ Finset.Ico m n, disc i := u_telescope hm1 hmn
      have hub' : ∑ i ∈ Finset.Ico m n, disc i ≤ 3 / ((k + 1 : ℕ) : ℝ) := hub
      have hlb' : -(3 / ((k + 1 : ℕ) : ℝ)) ≤ ∑ i ∈ Finset.Ico m n, disc i := hlb
      rw [htel, abs_le]
      constructor
      · have : (1 / 3 : ℝ) * -(3 / ((k + 1 : ℕ) : ℝ)) = -(1 / ((k + 1 : ℕ) : ℝ)) := by ring
        linarith
      · have : (1 / 3 : ℝ) * (3 / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by ring
        linarith
    have hlt : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
      have hk1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp hk1
      linarith
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (hbound m n hm hmn) hlt
    · exact lt_of_le_of_lt (hbound n m hn hnm) hlt
  exact cauchySeq_tendsto_of_complete hcauchy

end OMA.R_oeis_a143590_R1
