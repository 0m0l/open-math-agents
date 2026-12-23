import OMAStatements.S_mo_424905
import Mathlib

-- Problem: mo-424905
-- Upstream: https://mathoverflow.net/questions/424905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial OMA.S_mo_424905

theorem OMA.solution : type_of% @OMA.S_mo_424905.main := by
  intro Ω Γ₀ _ _ _ v π q f hp hπ hf
  obtain ⟨hq, hm, hd, hc, hl, ha⟩ := hf
  have hn : q ≠ 0 := by omega
  have roots : ∀ x : Ω, 0 < v x → v x < 1 → ∀ n : ℕ, 2 ≤ n →
      ∃ y : Ω, y ^ n = x ∧ v x < v y ∧ v y < 1 := by
    intro x hx hx' n h
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (n := n) (by omega)
    rw [map_pow] at hx hx'
    have hy := (pow_lt_one_iff_of_nonneg zero_le (by omega : n ≠ 0)).mp hx'
    have hpos : 0 < v y := by
      by_contra! hle
      rw [le_antisymm hle zero_le, zero_pow (by omega : n ≠ 0)] at hx
      exact lt_irrefl _ hx
    refine ⟨y, rfl, ?_, hy⟩
    rw [map_pow]
    obtain _ | n := n
    · omega
    rw [pow_succ]
    exact mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le hy (by omega))
  constructor
  · refine ⟨fun _ => Valuation.Integer.not_isUnit_iff_valuation_lt_one, roots, ?_, ?_⟩
    · rintro ⟨w, hw, h⟩
      have bound (x : Ω) (hx : v x < 1) : v x ≤ v w.val := by
        obtain ⟨u, hu⟩ := h ⟨x, hx.le⟩ hx
        have he : x = w.val * u.val := congrArg Subtype.val hu
        rw [he, map_mul]
        exact mul_le_of_le_one_right zero_le u.property
      obtain ⟨y, _, hy, hy'⟩ := roots _ (hp.trans_le (bound π hπ)) hw 2 le_rfl
      exact hy.not_ge (bound y hy')
    · intro K _ i a x n h
      rw [← map_pow, h]
      rfl
  have small (x : Ω) : v (f.eval x) < 1 ↔ v x < 1 := by
    have below (i : ℕ) (hi : i < q) : v (f.coeff i) < 1 := by
      by_cases h : i = 0
      · simp [h, hc]
      by_cases h' : i = 1
      · rwa [h', hl]
      obtain ⟨a, h1, h2⟩ := ha i (by omega) hi
      rw [h2, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h1) hπ
    have top : f.coeff q = 1 := hd ▸ hm.leadingCoeff
    rw [eval_eq_sum_range, hd, Finset.sum_range_succ, top, one_mul]
    constructor
    · intro h
      by_contra! hx
      have H := one_le_pow₀ (n := q) hx
      have hs : v (∑ i ∈ Finset.range q, f.coeff i * x ^ i) < v (x ^ q) := by
        rw [map_pow]
        apply v.map_sum_lt' (zero_lt_one.trans_le H)
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [map_mul, map_pow]
        exact (mul_lt_of_lt_one_left (zero_lt_one.trans_le (one_le_pow₀ hx))
          (below i hi')).trans_le (pow_le_pow_right₀ hx hi'.le)
      rw [v.map_add_eq_of_lt_right hs, map_pow] at h
      exact h.not_ge H
    · intro hx
      apply v.map_add_lt
      · apply v.map_sum_lt' zero_lt_one
        intro i hi
        rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
          (pow_le_one₀ zero_le hx.le)) (below i (Finset.mem_range.mp hi))
      rw [map_pow]
      exact pow_lt_one₀ zero_le hx hn
  have ef : f.eval 0 = 0 := (coeff_zero_eq_eval_zero f).symm.trans hc
  have der (p : Polynomial Ω) : p.derivative.eval 0 = p.coeff 1 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  have info (m : ℕ) : (polyIter f m).Monic ∧ (polyIter f m).natDegree = q ^ m ∧
      (polyIter f m).eval 0 = 0 ∧ (polyIter f m).coeff 1 = π ^ m := by
    induction m with
    | zero => simp [polyIter]
    | succ m ih =>
      obtain ⟨a,b,c,d⟩ := ih
      rw [polyIter]
      refine ⟨hm.comp a (by rw [b]; exact pow_ne_zero _ hn), ?_, ?_, ?_⟩
      · rw [natDegree_comp, hd, b, pow_succ']
      · rw [eval_comp, c, ef]
      · rw [← der, derivative_comp, eval_mul, eval_comp, c, der, der, d, hl, pow_succ]
  have val (m : ℕ) (x : Ω) : v ((polyIter f m).eval x) < 1 ↔ v x < 1 := by
    induction m with
    | zero => simp [polyIter]
    | succ m ih => rw [polyIter, eval_comp, small, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m _
    obtain ⟨a,b,c,d⟩ := info m
    refine ⟨a,b,(coeff_zero_eq_eval_zero _).trans c,d,?_⟩
    intro x hx
    refine ⟨(val m x).mpr hx, ?_⟩
    suffices ∀ n : ℕ, (polyIter f n).eval x = (fun z => f.eval z)^[n] x from this m
    intro n
    induction n with
    | zero => simp [polyIter]
    | succ n ih => rw [polyIter, eval_comp, ih, Function.iterate_succ_apply']
  · intro endo e mul m h x _
    constructor
    · induction m with
      | zero => omega
      | succ m ih =>
        rw [polyIter, eval_comp]
        cases m with
        | zero => simp [polyIter, e]
        | succ m => rw [pow_succ', mul, e, ih (by omega)]
    · intro he
      have hdeg := (info m).2.1
      rw [he, natDegree_C] at hdeg
      exact pow_ne_zero m hn hdeg.symm
  · intro m _ x hx
    apply (val m x).mp
    simp [hx]
  · have hdeg : f.divX.degree ≠ 0 := by
      intro h
      have hh : f.divX.natDegree = 0 := by simp [natDegree, h]
      rw [natDegree_divX_eq_natDegree_tsub_one, hd] at hh
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f.divX hdeg
    change f.divX.eval x = 0 at hx
    have hfx : f.eval x = 0 := by
      have he := congrArg (Polynomial.eval x) (divX_mul_X_add f)
      simpa only [eval_add, eval_mul, hx, zero_mul, hc, eval_C, add_zero] using he.symm
    refine ⟨x, ?_, (small x).mp (by simp [hfx]), ?_⟩
    · rintro rfl
      rw [← coeff_zero_eq_eval_zero, coeff_divX, zero_add, hl] at hx
      simp [hx] at hp
    · intro m h
      induction m with
      | zero => omega
      | succ m ih =>
        rw [polyIter, eval_comp]
        cases m with
        | zero => simpa [polyIter] using hfx
        | succ m => rw [ih (by omega), ef]
