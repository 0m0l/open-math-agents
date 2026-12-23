import OMAStatements.S_mo_293674
import Mathlib

namespace OMA.P293674
open OMA.S_mo_293674

lemma macc_le {n : ℕ} (f : Fin n → Fin n) : macc f ≤ n := by
  unfold macc
  apply Finset.sup_le
  intro j _
  unfold fiberSize
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

lemma card_pi (n m : ℕ) (S : Finset (Fin n)) (hS : S.card = m) (j : Fin n) :
    (Fintype.piFinset (fun i => if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ)).card
      = n^(n-m) := by
  classical
  rw [Fintype.card_piFinset]
  have h : ∀ i : Fin n, (if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ).card
      = if i ∈ S then 1 else n := by
    intro i; split_ifs <;> simp
  simp only [h]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)) = Sᶜ := by ext; simp
  rw [h2, Finset.card_compl, hS]; simp

lemma card_bad (n m : ℕ) (hn : 0 < n) :
    ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)).card
      ≤ n * (n.choose m * n^(n-m)) := by
  classical
  have hsub : ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)) ⊆
      (Finset.univ : Finset (Fin n)).biUnion (fun j =>
        (Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion (fun S =>
          Fintype.piFinset (fun i => if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ))) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
      Finset.univ_nonempty (fiberSize f)
    have hj' : m ≤ fiberSize f j := by rw [← hj]; exact hf
    obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq hj'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, Fintype.mem_piFinset]
    refine ⟨j, S, hS2, ?_⟩
    intro i
    split_ifs with hi
    · have := hS1 hi
      simp at this
      simp [this]
    · simp
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ j : Fin n, (n.choose m * n^(n-m)) := by
        apply Finset.sum_le_sum
        intro j _
        refine Finset.card_biUnion_le.trans ?_
        rw [Finset.sum_congr rfl
          (fun S hS => card_pi n m S (Finset.mem_powersetCard.mp hS).2 j)]
        simp [Finset.card_powersetCard]
    _ = _ := by simp

lemma sum_bound (n k : ℕ) (hn : 0 < n) :
    ∑ f : Fin n → Fin n, macc f ≤ k * n^n + n * (n * (n.choose (k+1) * n^(n-(k+1)))) := by
  classical
  have h1 : ∀ f : Fin n → Fin n, macc f ≤ k + (if k+1 ≤ macc f then n else 0) := by
    intro f
    split_ifs with h
    · have := macc_le f; omega
    · omega
  calc ∑ f : Fin n → Fin n, macc f
      ≤ ∑ f : Fin n → Fin n, (k + (if k+1 ≤ macc f then n else 0)) :=
        Finset.sum_le_sum (fun f _ => h1 f)
    _ = k * n^n + n * ((Finset.univ : Finset (Fin n → Fin n)).filter
          (fun f => k+1 ≤ macc f)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const]
        simp [mul_comm]
    _ ≤ _ := by
        gcongr
        exact card_bad n (k+1) hn

lemma expected_le (n k : ℕ) (hn : 0 < n) (hk : (n:ℝ)^2 ≤ ((k+1).factorial : ℝ)) :
    expected n ≤ k + 1 := by
  unfold expected
  have hnpos : (0:ℝ) < (n:ℝ)^n := by positivity
  rw [div_le_iff₀ hnpos]
  have h := sum_bound n k hn
  have h' : (∑ f : Fin n → Fin n, (macc f : ℝ))
      ≤ k * (n:ℝ)^n + n * (n * ((n.choose (k+1) : ℝ) * (n:ℝ)^(n-(k+1)))) := by
    exact_mod_cast h
  refine h'.trans ?_
  by_cases hkn : k + 1 ≤ n
  · have hc : (n.choose (k+1) : ℝ) ≤ (n:ℝ)^(k+1) / ((k+1).factorial : ℝ) :=
      Nat.choose_le_pow_div (k+1) n
    have hf : (0:ℝ) < ((k+1).factorial : ℝ) := by positivity
    have hc2 : (n.choose (k+1) : ℝ) * (n:ℝ)^2 ≤ (n:ℝ)^(k+1) := by
      calc (n.choose (k+1) : ℝ) * (n:ℝ)^2
          ≤ (n.choose (k+1) : ℝ) * ((k+1).factorial : ℝ) := by gcongr
        _ ≤ (n:ℝ)^(k+1) / ((k+1).factorial : ℝ) * ((k+1).factorial : ℝ) := by gcongr
        _ = _ := by field_simp
    have hp : (n:ℝ)^n = (n:ℝ)^(k+1) * (n:ℝ)^(n-(k+1)) := by
      rw [← pow_add]; congr 1; omega
    have e : (n:ℝ) * (n * ((n.choose (k+1) : ℝ) * (n:ℝ)^(n-(k+1))))
        = ((n.choose (k+1) : ℝ) * (n:ℝ)^2) * (n:ℝ)^(n-(k+1)) := by ring
    rw [e]
    calc _ ≤ k * (n:ℝ)^n + (n:ℝ)^(k+1) * (n:ℝ)^(n-(k+1)) := by gcongr
      _ = _ := by rw [← hp]; ring
  · have h0 : n.choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    nlinarith

end OMA.P293674

open OMA.S_mo_293674 OMA.P293674 in
theorem OMA.solution : type_of% @OMA.S_mo_293674.main := by
  rintro ⟨L, hL, hT⟩
  set eps := L / 3 with heps
  have hepos : 0 < eps := by positivity
  set c := Real.exp (2 / eps) with hc
  have hfac := FloorSemiring.tendsto_pow_div_factorial_atTop c
  have hev : ∀ᶠ m : ℕ in Filter.atTop, c ^ m / (m.factorial : ℝ) ≤ 1 :=
    hfac.eventually_le_const one_pos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, expected n / Real.log n ≤ 2 * eps := by
    filter_upwards [hlog.eventually_ge_atTop ((M + 1) / eps),
      hlog.eventually_ge_atTop (1 / eps), hlog.eventually_gt_atTop 0,
      Filter.eventually_gt_atTop 0] with n h1 h2 h3 hn
    set k := ⌊eps * Real.log n⌋₊ with hk
    have hx : 0 ≤ eps * Real.log n := by positivity
    have hk1 : (k:ℝ) ≤ eps * Real.log n := Nat.floor_le hx
    have hk2 : eps * Real.log n < k + 1 := Nat.lt_floor_add_one _
    have hMk : M ≤ k + 1 := by
      have a1 : (M:ℝ) + 1 ≤ eps * Real.log n := by
        rw [div_le_iff₀ hepos] at h1; linarith
      have a2 : (M:ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast a2.le
    have hfk := hM (k+1) hMk
    have hfpos : (0:ℝ) < ((k+1).factorial : ℝ) := by positivity
    rw [div_le_one hfpos] at hfk
    have hn2 : (n:ℝ)^2 ≤ c^(k+1) := by
      have hnpos : (0:ℝ) < n := by exact_mod_cast hn
      have e1 : (n:ℝ)^2 = Real.exp (2 * Real.log n) := by
        rw [show (2:ℝ) * Real.log n = ((2:ℕ):ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
          Real.exp_log hnpos]
      have e2 : c^(k+1) = Real.exp (((k+1 : ℕ):ℝ) * (2/eps)) := by rw [Real.exp_nat_mul]
      rw [e1, e2, Real.exp_le_exp]
      push_cast
      have a3 : Real.log n ≤ (k+1)/eps := by rw [le_div_iff₀ hepos]; linarith
      calc 2 * Real.log n ≤ 2 * ((k+1)/eps) := by gcongr
        _ = _ := by ring
    have hE := expected_le n k hn (hn2.trans hfk)
    rw [div_le_iff₀ h3]
    have a4 : 1 ≤ eps * Real.log n := by rw [div_le_iff₀ hepos] at h2; linarith
    linarith
  have hfin := le_of_tendsto hT hev2
  linarith
