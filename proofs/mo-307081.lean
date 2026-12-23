import OMAStatements.S_mo_307081

open OMA.S_mo_307081
open Asymptotics Filter

namespace OMA.P_mo_307081

lemma multiset_eq {σ τ : Type} [Fintype σ] [Fintype τ]
    (f : σ → ℂ) (g : τ → ℂ) (hc : Fintype.card σ = Fintype.card τ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card σ → ∑ i, f i ^ j = ∑ i, g i ^ j) :
    Finset.univ.val.map f = Finset.univ.val.map g := by
  classical
  let A := MvPolynomial.aeval (R := ℂ) f
  let B := MvPolynomial.aeval (R := ℂ) g
  have he : ∀ k ≤ Fintype.card σ,
      A (MvPolynomial.esymm σ ℂ k) = B (MvPolynomial.esymm τ ℂ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hz : k = 0
      · subst k; simp [A, B]
      have hA := congrArg A (MvPolynomial.mul_esymm_eq_sum σ ℂ k)
      have hB := congrArg B (MvPolynomial.mul_esymm_eq_sum τ ℂ k)
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at hA hB
      have hh : (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * A (MvPolynomial.esymm σ ℂ a.1) *
            A (MvPolynomial.psum σ ℂ a.2)) =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * B (MvPolynomial.esymm τ ℂ a.1) *
            B (MvPolynomial.psum τ ℂ a.2) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hlt := (Finset.mem_filter.mp ha).2
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        rw [ih _ hlt (by omega)]
        have hp : A (MvPolynomial.psum σ ℂ a.2) = B (MvPolynomial.psum τ ℂ a.2) := by
          simpa [A, B, MvPolynomial.psum] using h a.2 (by omega) (by omega)
        rw [hp]
      rw [hh, ← hB] at hA
      exact mul_left_cancel₀ (by exact_mod_cast hz) hA
  have he' : ∀ k ≤ Fintype.card σ, (Finset.univ.val.map f).esymm k =
      (Finset.univ.val.map g).esymm k := by
    intro k hk
    simpa [A, B, MvPolynomial.aeval_esymm_eq_multiset_esymm] using he k hk
  have hp : ((Finset.univ.val.map f).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map g).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, ← Finset.card_def, Finset.card_univ, ← hc]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he' j (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hr := congrArg Polynomial.roots hp
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using hr

lemma taylor (x : ℂ) (hx : x ≠ 0) (k : ℕ) :
    (fun t : ℝ => x ^ (t : ℂ) -
      ∑ j ∈ Finset.range (k+1), (Complex.log x * (t : ℂ)) ^ j / (j.factorial : ℂ))
      =o[nhds 0] (fun t : ℝ => t ^ k) := by
  have ht : Tendsto (fun t : ℝ => Complex.log x * (t : ℂ)) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => Complex.log x * (t : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    simpa using hcont.continuousAt.tendsto (x := (0 : ℝ))
  have hh := (Complex.exp_sub_sum_range_succ_isLittleO_pow k).comp_tendsto ht
  have h' : (fun t : ℝ => x ^ (t : ℂ) -
      ∑ j ∈ Finset.range (k+1), (Complex.log x * (t : ℂ)) ^ j / (j.factorial : ℂ))
      =o[nhds 0] (fun t : ℝ => Complex.log x ^ k * (t : ℂ) ^ k) := by
    simpa only [Function.comp_def, Complex.cpow_def_of_ne_zero hx, mul_pow] using hh
  have h'' := h'.of_const_mul_right
  rw [isLittleO_iff] at h'' ⊢
  intro c hc
  filter_upwards [h'' hc] with t ht
  simpa only [norm_pow, Complex.norm_real] using ht

end OMA.P_mo_307081

open OMA.P_mo_307081

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  classical
  intro p hp hp2 X Y hX hY hc hne
  have hx : ∀ x ∈ X, x ≠ 0 := by
    intro x hm he
    have := hX x hm
    simp [he, hp.ne_zero] at this
  have hy : ∀ x ∈ Y, x ≠ 0 := by
    intro x hm he
    have := hY x hm
    simp [he, hp.ne_zero] at this
  let P (j : ℕ) := ∑ x ∈ X, Complex.log x ^ j
  let Q (j : ℕ) := ∑ x ∈ Y, Complex.log x ^ j
  have hdiff : ∃ j, 1 ≤ j ∧ j ≤ X.card ∧ P j ≠ Q j := by
    by_contra! h
    have hm := multiset_eq (fun x : X => Complex.log x) (fun y : Y => Complex.log y)
      (by simpa using hc) (by
        intro j hj hj'
        rw [Finset.sum_coe_sort X (fun x : ℂ => Complex.log x ^ j),
          Finset.sum_coe_sort Y (fun y : ℂ => Complex.log y ^ j)]
        exact h j hj (by simpa using hj'))
    apply hne
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro x hxx
    have hm' : Complex.log x ∈ Finset.univ.val.map (fun y : Y => Complex.log y) := by
      rw [← hm]
      exact Multiset.mem_map.mpr ⟨⟨x, hxx⟩, by exact Multiset.mem_attach X.val _, rfl⟩
    obtain ⟨y, _, hyx⟩ := Multiset.mem_map.mp hm'
    have he := congrArg Complex.exp hyx
    rw [Complex.exp_log (hy y y.property), Complex.exp_log (hx x hxx)] at he
    simpa [← he] using y.property
  let k := Nat.find hdiff
  have hk := Nat.find_spec hdiff
  change 1 ≤ k ∧ k ≤ X.card ∧ P k ≠ Q k at hk
  have hprev : ∀ j : ℕ, 1 ≤ j → j < k → P j = Q j := by
    intro j hj hjk
    by_contra hn
    exact Nat.find_min hdiff hjk ⟨hj, hjk.le.trans hk.2.1, hn⟩
  refine ⟨k, hk.1, hk.2.1, hprev, hk.2.2, ?_⟩
  have h1 := IsLittleO.sum (s := X) (fun x hx' => taylor x (hx x hx') k)
  have h2 := IsLittleO.sum (s := Y) (fun y hy' => taylor y (hy y hy') k)
  apply (h1.sub h2).congr_left
  intro t
  have hpoly (S : Finset ℂ) :
      (∑ x ∈ S, ∑ j ∈ Finset.range (k+1), (Complex.log x * (t : ℂ)) ^ j / (j.factorial : ℂ)) =
      ∑ j ∈ Finset.range (k+1), ((∑ x ∈ S, Complex.log x ^ j) / (j.factorial : ℂ)) * (t : ℂ) ^ j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, hpoly]
  change (∑ x ∈ X, x ^ (t : ℂ)) - (∑ j ∈ Finset.range (k+1), P j / (j.factorial : ℂ) * (t : ℂ)^j) -
    ((∑ y ∈ Y, y ^ (t : ℂ)) - (∑ j ∈ Finset.range (k+1), Q j / (j.factorial : ℂ) * (t : ℂ)^j)) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hs : (∑ j ∈ Finset.range k, P j / (j.factorial : ℂ) * (t : ℂ)^j) =
      ∑ j ∈ Finset.range k, Q j / (j.factorial : ℂ) * (t : ℂ)^j := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz : j = 0
    · subst j; simp [P, Q, hc]
    · rw [hprev j (by omega) (Finset.mem_range.mp hj)]
  rw [hs]
  change _ = _ - (P k - Q k) / (k.factorial : ℂ) * (t : ℂ)^k
  ring
