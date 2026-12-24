import OMAStatements.S_mo_271214
import Mathlib
-- Credit: @pankajarm

open Metric Set

namespace OMA.X154W1A

open OMA.S_mo_271214

open Classical in
theorem iterCover {X : Type*} [MetricSpace X] (K : ℕ)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T) :
    ∀ (n : ℕ) (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ^ n ∧ Covers (r / 2 ^ n) (ball x r) T := by
  intro n
  induction n with
  | zero =>
    intro x r _
    refine ⟨{x}, by simp, ?_⟩
    intro y hy
    exact ⟨x, by simp, by simpa using hy⟩
  | succ n ih =>
    intro x r hr
    obtain ⟨T, hTc, hTv⟩ := ih x r hr
    have hr' : 0 < r / 2 ^ n := by positivity
    choose! S hSc hSv using fun t : X => hd t (r / 2 ^ n) hr'
    refine ⟨T.biUnion S, ?_, ?_⟩
    · calc (T.biUnion S).card ≤ ∑ t ∈ T, (S t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ T, K := Finset.sum_le_sum (fun t _ => hSc t)
        _ = T.card * K := by simp
        _ ≤ K ^ n * K := Nat.mul_le_mul_right _ hTc
        _ = K ^ (n + 1) := (pow_succ K n).symm
    · intro y hy
      obtain ⟨t, ht, hyt⟩ := hTv y hy
      obtain ⟨u, hu, hyu⟩ := hSv t y hyt
      refine ⟨u, Finset.mem_biUnion.2 ⟨t, ht, hu⟩, ?_⟩
      have : r / 2 ^ n / 2 = r / 2 ^ (n + 1) := by rw [pow_succ]; ring
      rwa [this] at hyu

theorem nonemptyOfGrowth {X : Type*} [MetricSpace X] (K : ℕ)
    (hg : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ)) : Nonempty X := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨c, δ, hc, hδ, h⟩ := hg
  have := h (δ / 2) (by positivity) (by linarith) ∅ (fun x _ => isEmptyElim x)
  simp only [Finset.card_empty, Nat.cast_zero] at this
  have : 0 < c * (δ / 2) ^ (-Real.logb 2 (K : ℝ)) := by
    apply mul_pos hc
    exact Real.rpow_pos_of_pos (by positivity) _
  linarith

open Classical in
theorem notCountable {X : Type*} [MetricSpace X] [CompactSpace X] (K : ℕ) (hK : 2 ≤ K)
    (hd : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T)
    (hg : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ)) : ¬ Countable X := by
  intro hcount
  have := nonemptyOfGrowth K hg
  obtain ⟨c, δ, hc, hδ, h⟩ := hg
  obtain ⟨e, he⟩ := exists_surjective_nat X
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / c) hK1
  set r : ℕ → ℝ := fun i => ((2 : ℝ) ^ (i + N))⁻¹ with hr
  have hrpos : ∀ i, 0 < r i := fun i => by positivity
  have hcov : univ ⊆ ⋃ i, ball (e i) (r i) := by
    intro x _
    obtain ⟨i, rfl⟩ := he x
    exact mem_iUnion.2 ⟨i, mem_ball_self (hrpos i)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => ball (e i) (r i))
    (fun i => isOpen_ball) hcov
  set M := t.sup id + 1 with hM
  have hcovM : ∀ x : X, ∃ i < M, x ∈ ball (e i) (r i) := by
    intro x
    have := ht (mem_univ x)
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, hx⟩ := this
    refine ⟨i, ?_, hx⟩
    have : id i ≤ t.sup id := Finset.le_sup hi
    simp only [id] at this
    omega
  obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (1 / δ) (by norm_num : (1 : ℝ) < 2)
  set m := m0 + M + N with hm
  set ε : ℝ := ((2 : ℝ) ^ m)⁻¹ with hε
  have hεpos : 0 < ε := by positivity
  have hεδ : ε < δ := by
    have h2 : (2 : ℝ) ^ m0 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hε]
    rw [div_lt_iff₀ hδ] at hm0
    rw [inv_lt_comm₀ (by positivity) hδ]
    rw [inv_eq_one_div, div_lt_iff₀ hδ]
    nlinarith
  choose T hTc hTv using fun i : ℕ => iterCover K hd (m - (i + N)) (e i) (r i) (hrpos i)
  have hrad : ∀ i, i < M → r i / 2 ^ (m - (i + N)) = ε := by
    intro i hi
    have hsplit : m = (m - (i + N)) + (i + N) := by omega
    rw [hr, hε]
    simp only
    conv_rhs => rw [hsplit, pow_add]
    field_simp
  let TT := (Finset.range M).biUnion T
  have hTT : Covers ε univ TT := by
    intro x _
    obtain ⟨i, hi, hx⟩ := hcovM x
    obtain ⟨u, hu, hxu⟩ := hTv i x hx
    refine ⟨u, Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hu⟩, ?_⟩
    rwa [hrad i hi] at hxu
  have hlow := h ε hεpos hεδ TT hTT
  have hpowε : ε ^ (-Real.logb 2 (K : ℝ)) = (K : ℝ) ^ m := by
    rw [hε, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hK0, Real.rpow_natCast]
  rw [hpowε] at hlow
  have hcard : (TT.card : ℝ) ≤ 2 * (K : ℝ) ^ (m - N) := by
    have h1 : TT.card ≤ ∑ i ∈ Finset.range M, K ^ (m - (i + N)) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hTc i))
    have h1' : (TT.card : ℝ) ≤ ∑ i ∈ Finset.range M, (K : ℝ) ^ (m - (i + N)) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    have h2 : ∀ i ∈ Finset.range M, (K : ℝ) ^ (m - (i + N)) ≤
        (K : ℝ) ^ (m - N) * (1 / 2) ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hs : m - N = (m - (i + N)) + i := by omega
      rw [hs, pow_add, one_div_pow, mul_assoc]
      have h2i : (2 : ℝ) ^ i ≤ (K : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hK2 i
      have hpos : (0 : ℝ) < 2 ^ i := by positivity
      have : (K : ℝ) ^ i * (1 / 2 ^ i) ≥ 1 := by
        rw [mul_one_div, ge_iff_le, le_div_iff₀ hpos]; linarith
      have hKp : (0 : ℝ) ≤ (K : ℝ) ^ (m - (i + N)) := by positivity
      nlinarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have := sum_geometric_two_le M
    have hKp : (0 : ℝ) ≤ (K : ℝ) ^ (m - N) := by positivity
    nlinarith
  have hsplit : (K : ℝ) ^ m = (K : ℝ) ^ N * (K : ℝ) ^ (m - N) := by
    rw [← pow_add]; congr 1; omega
  have hNc : 2 < c * (K : ℝ) ^ N := by
    rw [div_lt_iff₀ hc] at hN; linarith
  have hKp : (0 : ℝ) < (K : ℝ) ^ (m - N) := by positivity
  rw [hsplit] at hlow
  nlinarith

theorem answer : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (K : ℕ), 0 < K →
    (∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T) →
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ)) →
    Cardinal.mk X = if K = 1 then 1 else Cardinal.continuum := by
  intro X _ _ K hK hd hg
  have := nonemptyOfGrowth K hg
  split_ifs with h1
  · subst h1
    rw [Cardinal.eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, inferInstance⟩
    by_contra hxy
    have hd0 : 0 < dist x y := dist_pos.2 hxy
    set R := dist x y + 1 with hR
    have hRpos : 0 < R := by linarith
    have key : ∀ n : ℕ, dist x y < 2 * (R / 2 ^ n) := by
      intro n
      obtain ⟨T, hTc, hTv⟩ := iterCover 1 hd n x R hRpos
      obtain ⟨t, ht, hxt⟩ := hTv x (mem_ball_self hRpos)
      obtain ⟨u, hu, hyu⟩ := hTv y (by rw [mem_ball, dist_comm]; linarith)
      have htu : t = u := by
        simp only [one_pow] at hTc
        exact Finset.card_le_one.1 hTc t ht u hu
      subst htu
      rw [mem_ball] at hxt hyu
      calc dist x y ≤ dist x t + dist t y := dist_triangle _ _ _
        _ = dist x t + dist y t := by rw [dist_comm t y]
        _ < R / 2 ^ n + R / 2 ^ n := add_lt_add hxt hyu
        _ = 2 * (R / 2 ^ n) := by ring
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / dist x y)
    have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have := key n
    rw [div_lt_iff₀ hd0] at hn
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    rw [mul_div_assoc', lt_div_iff₀ h2n] at this
    nlinarith
  · have hK2 : 2 ≤ K := by omega
    have hnc := notCountable K hK2 hd hg
    apply le_antisymm
    · obtain ⟨f, -, hf⟩ := exists_nat_bool_continuous_surjective_of_compact X
      simpa using Cardinal.lift_mk_le_lift_mk_of_surjective hf
    · obtain ⟨f, -, -, hf⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
        (α := X) (by rwa [Set.countable_univ_iff])
      simpa using Cardinal.lift_mk_le_lift_mk_of_injective hf

end OMA.X154W1A

theorem OMA.solution : type_of% @OMA.S_mo_271214.main := OMA.X154W1A.answer
