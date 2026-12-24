import OMAStatements.S_mo_475995
import Mathlib

open Filter Topology Finset

namespace H475995

noncomputable abbrev P (a : ℕ → ℝ) : ℕ → ℕ := Nat.nth (fun n => 0 ≤ a n)
noncomputable abbrev Q (a : ℕ → ℝ) : ℕ → ℕ := Nat.nth (fun n => a n < 0)

noncomputable def Sv (a : ℕ → ℝ) (s : ℕ × ℕ) : ℝ :=
  ∑ m ∈ range s.1, a (P a m) + ∑ m ∈ range s.2, a (Q a m)

noncomputable def st (a : ℕ → ℝ) (x : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => if Sv a (st a x k) ≤ x then ((st a x k).1 + 1, (st a x k).2)
      else ((st a x k).1, (st a x k).2 + 1)

noncomputable def psi (a : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℕ :=
  if Sv a (st a x k) ≤ x then P a (st a x k).1 else Q a (st a x k).2

section comb
variable (a : ℕ → ℝ) (x : ℝ)

theorem st_pos {k : ℕ} (h : Sv a (st a x k) ≤ x) :
    st a x (k + 1) = ((st a x k).1 + 1, (st a x k).2) := by
  rw [st, if_pos h]

theorem st_neg {k : ℕ} (h : ¬ Sv a (st a x k) ≤ x) :
    st a x (k + 1) = ((st a x k).1, (st a x k).2 + 1) := by
  rw [st, if_neg h]

theorem psi_pos {k : ℕ} (h : Sv a (st a x k) ≤ x) : psi a x k = P a (st a x k).1 := by
  rw [psi, if_pos h]

theorem psi_neg {k : ℕ} (h : ¬ Sv a (st a x k) ≤ x) : psi a x k = Q a (st a x k).2 := by
  rw [psi, if_neg h]

theorem Sv_p (s : ℕ × ℕ) : Sv a (s.1 + 1, s.2) = Sv a s + a (P a s.1) := by
  simp only [Sv, sum_range_succ]; ring

theorem Sv_q (s : ℕ × ℕ) : Sv a (s.1, s.2 + 1) = Sv a s + a (Q a s.2) := by
  simp only [Sv, sum_range_succ]; ring

theorem sum_psi (k : ℕ) : ∑ i ∈ range k, a (psi a x i) = Sv a (st a x k) := by
  induction k with
  | zero => simp [Sv, st]
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h : Sv a (st a x k) ≤ x
    · rw [psi_pos a x h, st_pos a x h, Sv_p]
    · rw [psi_neg a x h, st_neg a x h, Sv_q]

theorem fst_mono : Monotone (fun k => (st a x k).1) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : Sv a (st a x k) ≤ x
  · rw [st_pos a x h]; exact Nat.le_succ _
  · rw [st_neg a x h]

theorem snd_mono : Monotone (fun k => (st a x k).2) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : Sv a (st a x k) ≤ x
  · rw [st_pos a x h]
  · rw [st_neg a x h]; exact Nat.le_succ _

theorem inf_p (hDq : Tendsto (fun n => ∑ m ∈ range n, a (Q a m)) atTop atBot) (K : ℕ) :
    ∃ k ≥ K, Sv a (st a x k) ≤ x := by
  by_contra hcon
  push Not at hcon
  have hst : ∀ n, st a x (K + n) = ((st a x K).1, (st a x K).2 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, st_neg a x (not_le.2 (hcon _ (by omega))), ih, add_assoc]
  have h3 := hDq.comp (tendsto_add_atTop_nat (st a x K).2)
  have hlim : Tendsto (fun n => Sv a (st a x (K + n))) atTop atBot := by
    refine (tendsto_atBot_add_const_left atTop (∑ m ∈ range (st a x K).1, a (P a m)) h3).congr ?_
    intro n
    rw [hst n, Sv, Function.comp_apply, add_comm n]
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_le_atBot x)).exists
  exact absurd (hcon (K + n) (by omega)) (not_lt.2 hn)

theorem inf_q (hDp : Tendsto (fun n => ∑ m ∈ range n, a (P a m)) atTop atTop) (K : ℕ) :
    ∃ k ≥ K, x < Sv a (st a x k) := by
  by_contra hcon
  push Not at hcon
  have hst : ∀ n, st a x (K + n) = ((st a x K).1 + n, (st a x K).2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, st_pos a x (hcon _ (by omega)), ih]
      exact Prod.ext (by simp only; omega) rfl
  have h3 := hDp.comp (tendsto_add_atTop_nat (st a x K).1)
  have hlim : Tendsto (fun n => Sv a (st a x (K + n))) atTop atTop := by
    refine (tendsto_atTop_add_const_right atTop (∑ m ∈ range (st a x K).2, a (Q a m)) h3).congr ?_
    intro n
    rw [hst n, Sv, Function.comp_apply, add_comm n]
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop x)).exists
  exact absurd (hcon (K + n) (by omega)) (not_le.2 hn)

theorem fst_unbounded (hp : ∀ K, ∃ k ≥ K, Sv a (st a x k) ≤ x) (M : ℕ) :
    ∃ k, M ≤ (st a x k).1 := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk', h⟩ := hp k
    refine ⟨k' + 1, ?_⟩
    rw [st_pos a x h]
    have := fst_mono a x hk'
    simp only at this
    omega

theorem snd_unbounded (hq : ∀ K, ∃ k ≥ K, x < Sv a (st a x k)) (M : ℕ) :
    ∃ k, M ≤ (st a x k).2 := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk', h⟩ := hq k
    refine ⟨k' + 1, ?_⟩
    rw [st_neg a x (not_le.2 h)]
    have := snd_mono a x hk'
    simp only at this
    omega

theorem hit_p (hp : ∀ K, ∃ k ≥ K, Sv a (st a x k) ≤ x) (m : ℕ) : ∃ k, psi a x k = P a m := by
  classical
  have hex : ∃ k, m + 1 ≤ (st a x k).1 := fst_unbounded a x hp (m + 1)
  obtain ⟨k0, hk0, hmin⟩ : ∃ k0, m + 1 ≤ (st a x k0).1 ∧ ∀ j < k0, ¬ m + 1 ≤ (st a x j).1 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  cases k0 with
  | zero => simp [st] at hk0
  | succ k =>
    have hk := hmin k (Nat.lt_succ_self k)
    refine ⟨k, ?_⟩
    by_cases h : Sv a (st a x k) ≤ x
    · rw [psi_pos a x h]
      rw [st_pos a x h] at hk0
      simp only at hk0
      congr 1
      omega
    · rw [st_neg a x h] at hk0
      simp only at hk0
      omega

theorem hit_q (hq : ∀ K, ∃ k ≥ K, x < Sv a (st a x k)) (m : ℕ) : ∃ k, psi a x k = Q a m := by
  classical
  have hex : ∃ k, m + 1 ≤ (st a x k).2 := snd_unbounded a x hq (m + 1)
  obtain ⟨k0, hk0, hmin⟩ : ∃ k0, m + 1 ≤ (st a x k0).2 ∧ ∀ j < k0, ¬ m + 1 ≤ (st a x j).2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  cases k0 with
  | zero => simp [st] at hk0
  | succ k =>
    have hk := hmin k (Nat.lt_succ_self k)
    refine ⟨k, ?_⟩
    by_cases h : Sv a (st a x k) ≤ x
    · rw [st_pos a x h] at hk0
      simp only at hk0
      omega
    · rw [psi_neg a x h]
      rw [st_neg a x h] at hk0
      simp only at hk0
      congr 1
      omega

theorem psi_ne (hinfP : (Set.ofPred (fun n => 0 ≤ a n)).Infinite)
    (hinfQ : (Set.ofPred (fun n => a n < 0)).Infinite) {k k' : ℕ} (hlt : k < k') :
    psi a x k ≠ psi a x k' := by
  have h1 := fst_mono a x (Nat.succ_le_of_lt hlt)
  have h2 := snd_mono a x (Nat.succ_le_of_lt hlt)
  simp only at h1 h2
  have mP : ∀ m, 0 ≤ a (P a m) := Nat.nth_mem_of_infinite hinfP
  have mQ : ∀ m, a (Q a m) < 0 := Nat.nth_mem_of_infinite hinfQ
  intro heq
  by_cases hk : Sv a (st a x k) ≤ x <;> by_cases hk' : Sv a (st a x k') ≤ x
  · rw [psi_pos a x hk, psi_pos a x hk'] at heq
    rw [st_pos a x hk] at h1
    have := Nat.nth_injective hinfP heq
    simp only at h1
    omega
  · rw [psi_pos a x hk, psi_neg a x hk'] at heq
    have := mP (st a x k).1
    rw [heq] at this
    linarith [mQ (st a x k').2]
  · rw [psi_neg a x hk, psi_pos a x hk'] at heq
    have := mQ (st a x k).2
    rw [heq] at this
    linarith [mP (st a x k').1]
  · rw [psi_neg a x hk, psi_neg a x hk'] at heq
    rw [st_neg a x hk] at h2
    have := Nat.nth_injective hinfQ heq
    simp only at h2
    omega

theorem conv (hp : ∀ K, ∃ k ≥ K, Sv a (st a x k) ≤ x) (hq : ∀ K, ∃ k ≥ K, x < Sv a (st a x k))
    (hPmem : ∀ m, 0 ≤ a (P a m)) (hQmem : ∀ m, a (Q a m) < 0)
    (hP0 : Tendsto (fun m => a (P a m)) atTop (𝓝 0))
    (hQ0 : Tendsto (fun m => a (Q a m)) atTop (𝓝 0)) :
    Tendsto (fun k => Sv a (st a x k)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨I0, hI0⟩ := Metric.tendsto_atTop.1 hP0 ε hε
  obtain ⟨J0, hJ0⟩ := Metric.tendsto_atTop.1 hQ0 ε hε
  obtain ⟨k1, hk1⟩ := fst_unbounded a x hp I0
  obtain ⟨k2, hk2⟩ := snd_unbounded a x hq J0
  have hgoodP : ∀ k ≥ max k1 k2, a (P a (st a x k).1) < ε := by
    intro k hk
    have := hI0 _ (le_trans hk1 (fst_mono a x (le_trans (le_max_left _ _) hk)))
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_abs_lt this
  have hgoodQ : ∀ k ≥ max k1 k2, -ε < a (Q a (st a x k).2) := by
    intro k hk
    have := hJ0 _ (le_trans hk2 (snd_mono a x (le_trans (le_max_right _ _) hk)))
    rw [Real.dist_eq, sub_zero] at this
    exact neg_lt_of_abs_lt this
  have hstep : ∀ k ≥ max k1 k2, |Sv a (st a x k) - x| < ε →
      |Sv a (st a x (k + 1)) - x| < ε := by
    intro k hk hb
    rw [abs_lt] at hb ⊢
    by_cases h : Sv a (st a x k) ≤ x
    · rw [st_pos a x h, Sv_p]
      have := hgoodP k hk
      have := hPmem (st a x k).1
      constructor <;> linarith
    · rw [st_neg a x h, Sv_q]
      have := hgoodQ k hk
      have := hQmem (st a x k).2
      constructor <;> linarith
  obtain ⟨k3, hk3, hp3⟩ := hp (max k1 k2)
  have hex : ∃ n, x < Sv a (st a x (k3 + n)) := by
    obtain ⟨k, hk, h⟩ := hq k3
    exact ⟨k - k3, by rwa [Nat.add_sub_cancel' hk]⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, x < Sv a (st a x (k3 + n)) ∧
      ∀ j < n, ¬ x < Sv a (st a x (k3 + j)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  cases n with
  | zero => simp at hn; linarith
  | succ n =>
    have hTp : Sv a (st a x (k3 + n)) ≤ x := not_lt.1 (hmin n (Nat.lt_succ_self n))
    have hT : |Sv a (st a x (k3 + (n + 1))) - x| < ε := by
      rw [← add_assoc] at hn ⊢
      rw [abs_lt]
      constructor
      · linarith
      · rw [st_pos a x hTp, Sv_p]
        have := hgoodP (k3 + n) (by omega)
        linarith
    refine ⟨k3 + (n + 1), fun k hk => ?_⟩
    rw [Real.dist_eq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hT
    | succ d ih =>
      rw [← add_assoc]
      exact hstep _ (by omega) (ih (by omega))

end comb

section anal
variable {a : ℕ → ℝ}

theorem tendsto_zero (hL : ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hL
  have h2 := hL.comp (tendsto_add_atTop_nat 1)
  have := h2.sub hL
  simp only [sub_self] at this
  refine this.congr (fun n => ?_)
  simp [Function.comp, sum_range_succ]

theorem not_summable_pos (hL : ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hns : ¬ Summable (fun n => |a n|)) : ¬ Summable (fun n => max (a n) 0) := by
  intro hs
  obtain ⟨L, hL⟩ := hL
  have hneg : Summable (fun n => max (-a n) 0) := by
    have hc : Tendsto (fun n => ∑ i ∈ range n, max (-a i) 0) atTop
        (𝓝 ((∑' n, max (a n) 0) - L)) := by
      have := hs.hasSum.tendsto_sum_nat.sub hL
      refine this.congr (fun n => ?_)
      rw [← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rcases le_total 0 (a i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun n => le_max_right _ _) _).2 hc).summable
  apply hns
  refine (hs.add hneg).congr (fun n => ?_)
  rcases le_total 0 (a n) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

theorem not_summable_neg (hL : ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (hns : ¬ Summable (fun n => |a n|)) : ¬ Summable (fun n => max (-a n) 0) := by
  obtain ⟨L, hL⟩ := hL
  exact not_summable_pos (a := fun n => -a n) ⟨-L, by simpa using hL.neg⟩ (by simpa using hns)

theorem inf_pos (h : ¬ Summable (fun n => max (a n) 0)) :
    (Set.ofPred (fun n => 0 ≤ a n)).Infinite := by
  intro hfin
  apply h
  apply summable_of_ne_finset_zero (s := hfin.toFinset)
  intro b hb
  simp only [Set.Finite.mem_toFinset] at hb
  have : a b < 0 := lt_of_not_ge hb
  exact max_eq_right this.le

theorem inf_neg (h : ¬ Summable (fun n => max (-a n) 0)) :
    (Set.ofPred (fun n => a n < 0)).Infinite := by
  intro hfin
  apply h
  apply summable_of_ne_finset_zero (s := hfin.toFinset)
  intro b hb
  simp only [Set.Finite.mem_toFinset] at hb
  have : 0 ≤ a b := le_of_not_gt hb
  exact max_eq_right (by linarith)

theorem Dp (hinf : (Set.ofPred (fun n => 0 ≤ a n)).Infinite)
    (h : ¬ Summable (fun n => max (a n) 0)) :
    Tendsto (fun n => ∑ m ∈ range n, a (P a m)) atTop atTop := by
  have hmem : ∀ m, 0 ≤ a (P a m) := Nat.nth_mem_of_infinite hinf
  have e : (fun m => a (P a m)) = (fun n => max (a n) 0) ∘ P a := by
    funext m; simp [max_eq_left (hmem m)]
  have hns : ¬ Summable (fun m => a (P a m)) := by
    rw [e, (Nat.nth_injective hinf).summable_iff]
    · exact h
    · intro y hy
      rw [Nat.range_nth_of_infinite hinf] at hy
      have : a y < 0 := lt_of_not_ge hy
      exact max_eq_right this.le
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hmem).1 hns

theorem Dq (hinf : (Set.ofPred (fun n => a n < 0)).Infinite)
    (h : ¬ Summable (fun n => max (-a n) 0)) :
    Tendsto (fun n => ∑ m ∈ range n, a (Q a m)) atTop atBot := by
  have hmem : ∀ m, 0 ≤ -a (Q a m) := fun m => by
    have := Nat.nth_mem_of_infinite hinf m
    linarith
  have e : (fun m => -a (Q a m)) = (fun n => max (-a n) 0) ∘ Q a := by
    funext m; simp [max_eq_left (hmem m)]
  have hns : ¬ Summable (fun m => -a (Q a m)) := by
    rw [e, (Nat.nth_injective hinf).summable_iff]
    · exact h
    · intro y hy
      rw [Nat.range_nth_of_infinite hinf] at hy
      have : 0 ≤ a y := le_of_not_gt hy
      exact max_eq_right (by linarith)
  have := tendsto_neg_atTop_atBot.comp ((not_summable_iff_tendsto_nat_atTop_of_nonneg hmem).1 hns)
  refine this.congr (fun n => ?_)
  simp [Function.comp, sum_neg_distrib]

end anal

end H475995

open H475995 in
theorem OMA.solution : type_of% @OMA.S_mo_475995.main := by
  intro a hL hns x
  have hpos := not_summable_pos hL hns
  have hneg := not_summable_neg hL hns
  have hinfP := inf_pos hpos
  have hinfQ := inf_neg hneg
  have hDp := Dp hinfP hpos
  have hDq := Dq hinfQ hneg
  have hp := inf_p a x hDq
  have hq := inf_q a x hDp
  have h0 := tendsto_zero hL
  refine ⟨psi a x, ⟨?_, ?_⟩, ?_⟩
  · intro k k' h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact psi_ne a x hinfP hinfQ hlt h
    · exact psi_ne a x hinfP hinfQ hlt h.symm
  · intro n
    by_cases hn : 0 ≤ a n
    · have : n ∈ Set.range (P a) := by
        rw [Nat.range_nth_of_infinite hinfP]; exact hn
      obtain ⟨m, rfl⟩ := this
      exact hit_p a x hp m
    · have : n ∈ Set.range (Q a) := by
        rw [Nat.range_nth_of_infinite hinfQ]; exact lt_of_not_ge hn
      obtain ⟨m, rfl⟩ := this
      exact hit_q a x hq m
  · have := conv a x hp hq (Nat.nth_mem_of_infinite hinfP) (Nat.nth_mem_of_infinite hinfQ)
      (h0.comp (Nat.nth_strictMono hinfP).tendsto_atTop)
      (h0.comp (Nat.nth_strictMono hinfQ).tendsto_atTop)
    exact this.congr (fun k => (sum_psi a x k).symm)
