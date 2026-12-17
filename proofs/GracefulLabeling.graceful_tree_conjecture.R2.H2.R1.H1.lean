import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `GracefulLabeling.graceful_tree_conjecture.R2.H2.R1.H1`

Proves the sharp six-adic width-multiplicity threshold theorem (`m ≤ 5`):
1. Expresses the divisibility filter counts `(T.edgeFinset.filter (k ∣ width f ·)).card` as
   `∑ d ∈ Finset.Icc 1 m, if k ∣ d then M.count d else 0`, where `M = T.edgeFinset.val.map (width f)`
   is supported on `Finset.Icc 1 m`.
2. Evaluates the protected moduli `k ∈ {1, 2, 3, m}` for each `m ∈ {0, 1, 2, 3, 4, 5}`:
   * for `m ≤ 4`, every width `d ∈ {1, …, m}` has multiplicity `1` (graceful);
   * for `m = 5`, widths `1, 3, 5` each have multiplicity `1` and `M.count 2 + M.count 4 = 2`,
     yielding either a graceful labeling (`1, 1`) or a single `{2, 4}` collision (`(2, 0)` or `(0, 2)`).
-/

namespace OMA.GracefulThresholdFiveH1

open SimpleGraph

private lemma card_eq_sum_count {s : Multiset ℕ} {m : ℕ}
    (hmem : ∀ d ∈ s, d ∈ Finset.Icc 1 m) :
    s.card = ∑ d ∈ Finset.Icc 1 m, s.count d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a ∈ Finset.Icc 1 m := hmem a (Multiset.mem_cons_self a t)
    have ht : ∀ d ∈ t, d ∈ Finset.Icc 1 m := fun d hd => hmem d (Multiset.mem_cons_of_mem hd)
    rw [Multiset.card_cons, ih ht]
    simp only [Multiset.count_cons, Finset.sum_add_distrib, Finset.sum_ite_eq', ha, if_true]

private lemma sum_count_dvd {E : Type*} (s : Finset E) (w : E → ℕ) {m : ℕ}
    (hmem : ∀ e ∈ s, w e ∈ Finset.Icc 1 m) (k : ℕ) :
    (∑ d ∈ Finset.Icc 1 m, if k ∣ d then (s.val.map w).count d else 0) =
      (s.filter (fun e => k ∣ w e)).card := by
  have hM : ∀ d ∈ (s.val.map w).filter (fun d => k ∣ d), d ∈ Finset.Icc 1 m := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hd).1
    exact hmem e he
  have h1 := card_eq_sum_count hM
  simp only [Multiset.count_filter] at h1
  rw [← h1, Multiset.filter_map, Multiset.card_map]
  rfl

private lemma exists_adj_of_count_pos {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (f : V → ℕ) {d : ℕ}
    (hpos : 0 < (T.edgeFinset.val.map
      (Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩)).count d) :
    ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d := by
  obtain ⟨e, he, hde⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
  induction e using Sym2.ind with
  | _ u v =>
    exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he, hde⟩

private lemma threshold_le_five :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1.H1 := by
  intro V _ _ T _ hle
  dsimp only
  intro f hinj hbd hcnt
  let width : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
  let M : Multiset ℕ := T.edgeFinset.val.map width
  have hmem_edge : ∀ e ∈ T.edgeFinset, width e ∈ Finset.Icc 1 T.edgeFinset.card := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : f u ≠ f v := hinj.ne (T.ne_of_adj huv)
      have hu : f u ≤ T.edgeFinset.card := hbd u
      have hv : f v ≤ T.edgeFinset.card := hbd v
      rw [Finset.mem_Icc]
      change 1 ≤ Nat.dist (f u) (f v) ∧ Nat.dist (f u) (f v) ≤ T.edgeFinset.card
      dsimp only [Nat.dist]
      omega
  have hM_mem : ∀ d ∈ M, d ∈ Finset.Icc 1 T.edgeFinset.card := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hd
    exact hmem_edge e he
  have hdvd (a : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 ∨ a = T.edgeFinset.card / 6 ^ 0) :
      (∑ d ∈ Finset.Icc 1 T.edgeFinset.card, if a ∣ d then M.count d else 0) =
        T.edgeFinset.card / a := by
    have h0 := hcnt 0 a ha
    simp only [pow_zero, one_mul] at h0
    exact (sum_count_dvd T.edgeFinset width hmem_edge a).trans h0
  generalize T.edgeFinset.card = m at hle hM_mem hdvd ⊢
  interval_cases m
  · left
    intro d hd
    simp at hd
  · left
    have hc1 := hdvd 1 (Or.inl rfl)
    have hI : Finset.Icc 1 1 = {1} := by decide
    rw [hI] at hc1
    simp only [Finset.sum_singleton, one_dvd, if_true, Nat.div_one] at hc1
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd1 : d = 1 := by omega
    subst hd1
    exact exists_adj_of_count_pos T f (show 0 < M.count 1 by omega)
  · left
    have hsum (g : ℕ → ℕ) : (∑ d ∈ Finset.Icc 1 2, g d) = g 1 + g 2 := by
      have hI : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hI]
      simp
    have hc1 := hdvd 1 (Or.inl rfl)
    have hc2 := hdvd 2 (Or.inr (Or.inl rfl))
    rw [hsum] at hc1 hc2
    simp only [Nat.dvd_iff_mod_eq_zero] at hc1 hc2
    norm_num at hc1 hc2
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with rfl | rfl <;> exact exists_adj_of_count_pos T f (show 0 < M.count _ by omega)
  · left
    have hsum (g : ℕ → ℕ) : (∑ d ∈ Finset.Icc 1 3, g d) = g 1 + g 2 + g 3 := by
      have hI : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hI]
      simp [add_assoc]
    have hc1 := hdvd 1 (Or.inl rfl)
    have hc2 := hdvd 2 (Or.inr (Or.inl rfl))
    have hc3 := hdvd 3 (Or.inr (Or.inr (Or.inl rfl)))
    rw [hsum] at hc1 hc2 hc3
    simp only [Nat.dvd_iff_mod_eq_zero] at hc1 hc2 hc3
    norm_num at hc1 hc2 hc3
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      exact exists_adj_of_count_pos T f (show 0 < M.count _ by omega)
  · left
    have hsum (g : ℕ → ℕ) : (∑ d ∈ Finset.Icc 1 4, g d) = g 1 + g 2 + g 3 + g 4 := by
      have hI : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [hI]
      simp [add_assoc]
    have hc1 := hdvd 1 (Or.inl rfl)
    have hc2 := hdvd 2 (Or.inr (Or.inl rfl))
    have hc3 := hdvd 3 (Or.inr (Or.inr (Or.inl rfl)))
    have hc4 := hdvd 4 (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
    rw [hsum] at hc1 hc2 hc3 hc4
    simp only [Nat.dvd_iff_mod_eq_zero] at hc1 hc2 hc3 hc4
    norm_num at hc1 hc2 hc3 hc4
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      exact exists_adj_of_count_pos T f (show 0 < M.count _ by omega)
  · have hsum (g : ℕ → ℕ) : (∑ d ∈ Finset.Icc 1 5, g d) = g 1 + g 2 + g 3 + g 4 + g 5 := by
      have hI : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
      rw [hI]
      simp [add_assoc]
    have hc1 := hdvd 1 (Or.inl rfl)
    have hc2 := hdvd 2 (Or.inr (Or.inl rfl))
    have hc3 := hdvd 3 (Or.inr (Or.inr (Or.inl rfl)))
    have hc5 := hdvd 5 (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
    rw [hsum] at hc1 hc2 hc3 hc5
    simp only [Nat.dvd_iff_mod_eq_zero] at hc1 hc2 hc3 hc5
    norm_num at hc1 hc2 hc3 hc5
    have hc2_cases : M.count 2 = 1 ∨ M.count 2 = 2 ∨ M.count 2 = 0 := by omega
    rcases hc2_cases with h21 | h22 | h20
    · left
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        exact exists_adj_of_count_pos T f (show 0 < M.count _ by omega)
    · right
      refine ⟨2, by simp, 4, by simp, by norm_num, ?_⟩
      change M + {4} = (Finset.Icc 1 5).val + {2}
      apply Multiset.ext'
      intro d
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
      by_cases hd : d ∈ Finset.Icc 1 5
      · have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
          rw [Finset.mem_Icc] at hd
          omega
        rw [Multiset.count_eq_one_of_mem (Finset.Icc 1 5).nodup hd]
        rcases hd' with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega
      · have hM0 : M.count d = 0 := Multiset.count_eq_zero_of_notMem (fun h => hd (hM_mem d h))
        have hIcc0 : (Finset.Icc 1 5).val.count d = 0 := Multiset.count_eq_zero_of_notMem hd
        rw [Finset.mem_Icc] at hd
        rw [hM0, hIcc0]
        split_ifs <;> omega
    · right
      refine ⟨4, by simp, 2, by simp, by norm_num, ?_⟩
      change M + {2} = (Finset.Icc 1 5).val + {4}
      apply Multiset.ext'
      intro d
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
      by_cases hd : d ∈ Finset.Icc 1 5
      · have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
          rw [Finset.mem_Icc] at hd
          omega
        rw [Multiset.count_eq_one_of_mem (Finset.Icc 1 5).nodup hd]
        rcases hd' with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega
      · have hM0 : M.count d = 0 := Multiset.count_eq_zero_of_notMem (fun h => hd (hM_mem d h))
        have hIcc0 : (Finset.Icc 1 5).val.count d = 0 := Multiset.count_eq_zero_of_notMem hd
        rw [Finset.mem_Icc] at hd
        rw [hM0, hIcc0]
        split_ifs <;> omega

end OMA.GracefulThresholdFiveH1

theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1.H1 :=
  OMA.GracefulThresholdFiveH1.threshold_le_five
