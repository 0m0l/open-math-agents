import OMAStatements.S_oeis_a213982

-- Reduction oeis-a213982.R1 of A213982: Least k >= 1 such that prime(n) +- k = 2^m * q, m >= 0, where q >= 2 is prime.
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a213982_R1

open Filter OMA.S_oeis_a213982

private lemma near (n : ℕ) (hn : 1 ≤ n) :
    let p := Nat.nth Nat.Prime
    let g := fun i : ℕ => (p i : ℝ) - p (i-1)
    (a n : ℝ) ≤ g n ∧ (a n : ℝ) ≤ g (max 1 (n-1)) := by
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have qual (i : ℕ) : IsPowTwoTimesPrime (p i) :=
    ⟨0,p i,Nat.prime_nth_prime i,by simp⟩
  have hf : (a n : ℝ) ≤ (p n : ℝ) - p (n-1) := by
    have hlt := mono (show n-1 < n by omega)
    have ha : a n ≤ p n - p (n-1) := by
      unfold a
      apply Nat.sInf_le
      refine ⟨by omega, Or.inl ?_⟩
      change IsPowTwoTimesPrime ((p (n-1) : ℤ) + ↑(p n - p (n-1)))
      rw [Nat.cast_sub hlt.le, add_sub_cancel]
      exact qual n
    rw [← Nat.cast_sub hlt.le]
    exact_mod_cast ha
  refine ⟨hf, ?_⟩
  by_cases e : n = 1
  · subst n
    exact hf
  have hlt := mono (show n-1-1 < n-1 by omega)
  have ha : a n ≤ p (n-1) - p (n-1-1) := by
    unfold a
    apply Nat.sInf_le
    refine ⟨by omega, Or.inr ?_⟩
    change IsPowTwoTimesPrime ((p (n-1) : ℤ) - ↑(p (n-1) - p (n-1-1)))
    rw [Nat.cast_sub hlt.le, sub_sub_cancel]
    exact qual (n-1-1)
  rw [max_eq_right (by omega : 1 ≤ n-1)]
  change (a n : ℝ) ≤ (p (n-1) : ℝ) - p (n-1-1)
  rw [← Nat.cast_sub hlt.le]
  exact_mod_cast ha

private lemma telescope (p : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (p n - p (n-1))) = p N - p 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

private lemma transfer (F : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hb : ∀ M : ℕ, 0 < M → ∃ b : ℝ, 0 < b ∧ Tendsto (B M) atTop (nhds b))
    (he : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧
      ∀ᶠ N in atTop, B M N ≤ F N ∧ F N ≤ B M N + ε) :
    ∃ c : ℝ, 0 < c ∧ Tendsto F atTop (nhds c) := by
  have hf : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨M,hM,h⟩ := he (ε/3) (by positivity)
    obtain ⟨b,_,ht⟩ := hb M hM
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and
      (Metric.tendsto_nhds.mp ht (ε/3) (by positivity)))
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨⟨hi1,hi2⟩,hi3⟩ := hN i hi
    obtain ⟨⟨hj1,hj2⟩,hj3⟩ := hN j hj
    rw [Real.dist_eq, abs_lt] at hi3 hj3 ⊢
    constructor <;> linarith
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hf
  obtain ⟨M,hM,h⟩ := he 1 one_pos
  obtain ⟨b,hb0,ht⟩ := hb M hM
  exact ⟨c,hb0.trans_le (le_of_tendsto_of_tendsto ht hc (h.mono fun _ hh => hh.1)),hc⟩

-- Fixed truncations require bounded statistics only.
def H1 : Prop := ∀ M : ℕ, 0 < M → ∃ b : ℝ, 0 < b ∧
  Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, min (a n : ℝ) (M * Real.log N)) /
    ((N : ℝ) * Real.log N)) atTop (nhds b)

-- Uniform tail control involves ordinary prime gaps only.
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
  let p := Nat.nth Nat.Prime
  (∑ n ∈ Finset.Icc 1 N, max 0 ((p n : ℝ) - p (n-1) - M * Real.log N)) ≤
    ε * (N * Real.log N)

-- The nth-prime form of the prime number theorem.
def H3 : Prop := Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) /
  (N * Real.log N)) atTop (nhds 1)

-- A positive proportion of total gap length is lost by taking the
-- smaller of consecutive gaps. Ignore the first gap's contribution.
def H4 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
  let p := Nat.nth Nat.Prime
  let g := fun i : ℕ => (p i : ℝ) - p (i-1)
  δ * (N * Real.log N) ≤ ∑ n ∈ Finset.Icc 1 N, max 0 (g n - g (max 1 (n-1)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a213982.main := by
  intro h1 h2 h3 h4
  let p := Nat.nth Nat.Prime
  let g := fun i : ℕ => (p i : ℝ) - p (i-1)
  let D := fun N : ℕ => (N : ℝ) * Real.log N
  let F := fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / D N
  let B := fun M N : ℕ => (∑ n ∈ Finset.Icc 1 N, min (a n : ℝ) (M * Real.log N)) / D N
  have hd : ∀ᶠ N in atTop, 0 < D N := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have h : (1 : ℝ) < N := by exact_mod_cast hN
    exact mul_pos (by linarith) (Real.log_pos h)
  have approx : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧
      ∀ᶠ N in atTop, B M N ≤ F N ∧ F N ≤ B M N + ε := by
    intro ε he
    obtain ⟨M,hM,ht⟩ := h2 ε he
    refine ⟨M,hM,?_⟩
    filter_upwards [ht,hd] with N hN hD
    constructor
    · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => min_le_left _ _) hD.le
    · unfold F B
      rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hD, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.sum_le_sum ?_) hN
      intro n hn
      have hn' : (a n : ℝ) ≤ g n := (near n (Finset.mem_Icc.mp hn).1).1
      change (a n : ℝ) - min (a n : ℝ) (M * Real.log N) ≤ max 0 (g n - M * Real.log N)
      rcases le_total (a n : ℝ) (M * Real.log N) with h | h
      · rw [min_eq_left h, sub_self]
        exact le_max_left _ _
      · rw [min_eq_right h]
        exact le_max_of_le_right (by linarith)
  obtain ⟨c,hc,ht⟩ := transfer F B h1 approx
  obtain ⟨δ,hδ,hv⟩ := h4
  refine ⟨c,hc,?_,ht⟩
  have bound : ∀ᶠ N in atTop, F N + δ ≤ (p N : ℝ) / D N := by
    filter_upwards [hv,hd] with N hN hD
    have hsum : (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) +
        ∑ n ∈ Finset.Icc 1 N, max 0 (g n - g (max 1 (n-1))) ≤
        ∑ n ∈ Finset.Icc 1 N, g n := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hf,hb⟩ := near n (Finset.mem_Icc.mp hn).1
      change (a n : ℝ) ≤ g n at hf
      change (a n : ℝ) ≤ g (max 1 (n-1)) at hb
      rcases le_total (g n) (g (max 1 (n-1))) with h | h
      · rw [max_eq_left (by linarith : g n - g (max 1 (n-1)) ≤ 0),add_zero]
        exact hf
      · rw [max_eq_right (by linarith : 0 ≤ g n - g (max 1 (n-1)))]
        linarith
    have eq : (∑ n ∈ Finset.Icc 1 N, g n) = (p N : ℝ) - p 0 :=
      telescope (fun i => (p i : ℝ)) N
    rw [eq] at hsum
    change δ * D N ≤ ∑ n ∈ Finset.Icc 1 N, max 0 (g n - g (max 1 (n-1))) at hN
    unfold F
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) (p 0)]
  have hle : c + δ ≤ 1 := le_of_tendsto_of_tendsto (ht.add tendsto_const_nhds) h3 bound
  linarith

end OMA.R_oeis_a213982_R1 
