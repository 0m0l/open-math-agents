import FormalConjectures.ErdosProblems.«282»

/-! A reduction using reciprocal squares whose roots grow at least quadratically. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos282_erdos_282_variants_sq_R1

open Filter Real Erdos282

/-- The greedy algorithm terminates on finite sums with quadratically growing square roots.
The empty list represents zero. -/
def H1 : Prop :=
  ∀ L : List ℕ, (∀ n ∈ L, 2 ≤ n) → L.IsChain (fun a b => a ^ 2 ≤ b) →
    greedyUnitFractionRem {n | IsSquare n}
      (L.map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum =ᶠ[atTop] 0

/-- The remaining admissible rationals: those with no quadratically spaced representation. -/
def H2 : Prop :=
  ∀ x : ℚ, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6) →
    (¬ ∃ L : List ℕ, (∀ n ∈ L, 2 ≤ n) ∧ L.IsChain (fun a b => a ^ 2 ≤ b) ∧
      x = (L.map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum) →
    greedyUnitFractionRem {n | IsSquare n} x =ᶠ[atTop] 0

section

private lemma sum_nonneg (L : List ℕ) :
    0 ≤ (L.map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons n L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (by positivity) ih

/-- The tail following `n` is at most `2/n⁴`, by induction on the list. -/
private lemma tail_bound (L : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : (n :: L).IsChain (fun a b => a ^ 2 ≤ b)) :
    (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum ≤ 2 / ((n : ℚ) ^ 2) ^ 2 := by
  induction L generalizing n with
  | nil => simp; positivity
  | cons m L ih =>
    obtain ⟨hnm, hmL⟩ := List.isChain_cons_cons.mp hc
    have hm : 2 ≤ m := by nlinarith
    have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have hnmQ : (n : ℚ) ^ 2 ≤ m := by exact_mod_cast hnm
    have hd : (2 : ℚ) ≤ (m : ℚ) ^ 2 := by
      have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hhalf : (2 : ℚ) / ((m : ℚ) ^ 2) ^ 2 ≤ 1 / (m : ℚ) ^ 2 := by
      calc
        _ ≤ 2 / (2 * (m : ℚ) ^ 2) := by
          apply (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).2
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hd (sq_nonneg (m : ℚ))
        _ = _ := by ring
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ 1 / (m : ℚ) ^ 2 + 1 / (m : ℚ) ^ 2 := add_le_add_right ((ih m hm hmL).trans hhalf) _
      _ = 2 / (m : ℚ) ^ 2 := by ring
      _ ≤ _ := (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).2
        (pow_le_pow_left₀ (sq_nonneg (n : ℚ)) hnmQ 2)

private lemma below_previous_square {q : ℚ} (hq : 2 ≤ q) :
    1 / q ^ 2 + 2 / (q ^ 2) ^ 2 < 1 / (q - 1) ^ 2 := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have he : 1 / q ^ 2 + 2 / (q ^ 2) ^ 2 = (q ^ 2 + 2) / (q ^ 2) ^ 2 := by
    field_simp
  rw [he, div_lt_div_iff₀ (by positivity) (pow_pos hq1 2)]
  nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq), sq_nonneg q]

set_option maxHeartbeats 800000 in
/-- The head square is the least eligible one, even if some other squares are missing. -/
private lemma greedy_head (L : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hc : (n :: L).IsChain (fun a b => a ^ 2 ≤ b))
    (A : Set ℕ) (hA : A ⊆ {k | IsSquare k}) (hmem : n ^ 2 ∈ A) :
    sInf {k : ℕ | k ∈ A ∧
      1 / (1 / (n : ℚ) ^ 2 + (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum) ≤ (k : ℚ)} = n ^ 2 := by
  let x : ℚ := 1 / (n : ℚ) ^ 2 + (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum
  change sInf {k : ℕ | k ∈ A ∧ 1 / x ≤ (k : ℚ)} = n ^ 2
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℚ) < n := by linarith
  have hn1 : (0 : ℚ) < n - 1 := by linarith
  have hlo : 1 / (n : ℚ) ^ 2 ≤ x := le_add_of_nonneg_right (sum_nonneg L)
  have hx : 0 < x := (by positivity : 0 < 1 / (n : ℚ) ^ 2).trans_le hlo
  have hhi : x < 1 / ((n : ℚ) - 1) ^ 2 :=
    (add_le_add_right (tail_bound L n hn hc) (1 / (n : ℚ) ^ 2)).trans_lt (below_previous_square hnQ)
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨hmem, ?_⟩
    exact (div_le_iff₀ hx).mpr (by
      simpa only [Nat.cast_pow, mul_comm] using (div_le_iff₀ (pow_pos hn0 2)).mp hlo)
  · intro k hk
    obtain ⟨hkA, hkel⟩ : k ∈ A ∧ 1 / x ≤ (k : ℚ) := hk
    obtain ⟨m, hm⟩ := hA hkA
    have hkm : k = m ^ 2 := hm.trans (pow_two m).symm
    rw [hkm] at hkel ⊢
    by_cases h : n ≤ m
    · exact pow_le_pow_left' h 2
    · exfalso
      have hmn : m + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge h)
      have hmnQ : (m : ℚ) + 1 ≤ n := by exact_mod_cast hmn
      have hpow : (m : ℚ) ^ 2 ≤ ((n : ℚ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hgood := (div_le_iff₀ hx).mp hkel
      rw [Nat.cast_pow] at hgood
      have hbad := (lt_div_iff₀ (pow_pos hn1 2)).mp hhi
      exact (not_le_of_gt hbad) (hgood.trans (by
        rw [mul_comm x]
        exact mul_le_mul_of_nonneg_right hpow hx.le))

/-- At time `t` the remainder is exactly the sum after dropping the first `t + 1`
entries. Removing the chosen square leaves all later entries available. -/
private lemma greedy_drop (L : List ℕ) (hL : ∀ n ∈ L, 2 ≤ n)
    (hc : L.IsChain (fun a b => a ^ 2 ≤ b))
    (A : Set ℕ) (hA : A ⊆ {k | IsSquare k}) (hm : ∀ n ∈ L, n ^ 2 ∈ A)
    (t : ℕ) :
    greedyUnitFractionRem A (L.map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum t =
      ((L.drop (t + 1)).map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum := by
  induction L generalizing A t with
  | nil => cases t <;> simp [greedyUnitFractionRem]
  | cons n L ih =>
    have hn : 2 ≤ n := hL n (by simp)
    have hnQ : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnA := hm n (by simp)
    have htail := fun m (hmL : m ∈ L) => hL m (List.mem_cons_of_mem n hmL)
    have hpair : (n :: L).Pairwise (· < ·) := by
      apply List.isChain_iff_pairwise.mp
      apply hc.imp_of_mem_imp
      intro a b ha _ hab
      have ha2 := hL a ha
      change a ^ 2 ≤ b at hab
      nlinarith
    have hremain : ∀ m ∈ L, m ^ 2 ∈ A \ {n ^ 2} := by
      intro m hmL
      refine ⟨hm m (List.mem_cons_of_mem n hmL), ?_⟩
      have hlt := (List.pairwise_cons.mp hpair).1 m hmL
      exact (pow_lt_pow_left₀ hlt (Nat.zero_le n) (by decide : 2 ≠ 0)).ne'
    have hpos : 0 < 1 / (n : ℚ) ^ 2 + (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum :=
      add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg L)
    have hpick := greedy_head L n hn hc A hA hnA
    have hrem : 1 / (n : ℚ) ^ 2 + (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum -
        1 / ((n ^ 2 : ℕ) : ℚ) = (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum := by
      rw [Nat.cast_pow, add_sub_cancel_left]
    simp only [List.map_cons, List.sum_cons]
    cases t with
    | zero =>
      rw [greedyUnitFractionRem, if_neg hpos.not_ge, hpick]
      exact hrem
    | succ t =>
      rw [greedyUnitFractionRem, if_neg hpos.not_ge, hpick]
      change greedyUnitFractionRem (A \ {n ^ 2})
        (1 / (n : ℚ) ^ 2 + (L.map (fun m : ℕ => 1 / (m : ℚ) ^ 2)).sum -
          1 / ((n ^ 2 : ℕ) : ℚ)) t = _
      rw [hrem]
      exact ih htail (List.isChain_cons.mp hc).2 (A \ {n ^ 2})
        (fun _ hk => hA hk.1) hremain t

lemma h1_proved : H1 := by
  intro L hL hc
  filter_upwards [eventually_ge_atTop L.length] with t ht
  rw [greedy_drop L hL hc _ (fun _ hk => hk) (fun n _ => ⟨n, pow_two n⟩),
    List.drop_eq_nil_of_le (by omega : L.length ≤ t + 1)]
  rfl

end

theorem main : H1 → H2 → type_of% @Erdos282.erdos_282.variants.sq := by
  classical
  intro h1 h2 x hx
  by_cases h : ∃ L : List ℕ, (∀ n ∈ L, 2 ≤ n) ∧ L.IsChain (fun a b => a ^ 2 ≤ b) ∧
      x = (L.map (fun n : ℕ => 1 / (n : ℚ) ^ 2)).sum
  · obtain ⟨L, hL, hc, rfl⟩ := h
    exact h1 L hL hc
  · exact h2 x hx h

end OMA.R_Erdos282_erdos_282_variants_sq_R1
