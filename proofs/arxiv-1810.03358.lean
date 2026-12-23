import OMAStatements.S_arxiv_1810_03358

open OMA.S_arxiv_1810_03358
open scoped BigOperators InnerProductSpace

namespace OMA.P_arxiv_1810_03358

lemma pair (ε σ α : ℝ) (he : 0 < ε) (hs : 0 < σ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → σ / r ≤ nonbondedPairEnergy ε σ α r + C := by
  let A := |α / σ| + 1
  let B := 4 * ε + A
  let D := B / (8 * ε)
  refine ⟨4 * ε * D ^ 2 + A, ?_⟩
  intro r hr
  let t := σ / r
  have ht : 0 < t := div_pos hs hr
  have hle : t ≤ 1 + t ^ 6 := by
    by_cases h : 1 ≤ t
    · linarith [le_self_pow₀ h (by decide : (6 : ℕ) ≠ 0)]
    · linarith [pow_nonneg ht.le 6]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 8 * ε * D = B := by dsimp [D]; field_simp
  have hprod := mul_le_mul_of_nonneg_left hle hA
  have hα : α / r = (α / σ) * t := by dsimp [t]; field_simp
  have hα' : -|α / σ| * t ≤ (α / σ) * t :=
    mul_le_mul_of_nonneg_right (neg_abs_le _) ht.le
  have hsq := mul_nonneg (show 0 ≤ 4 * ε by positivity) (sq_nonneg (t ^ 6 - D))
  have hB' := congrArg (fun z : ℝ => z * t ^ 6) hB
  dsimp [B] at hB'
  dsimp [A] at hprod hB' ⊢
  unfold nonbondedPairEnergy
  rw [hα]
  change t ≤ 4 * ε * (t ^ 12 - t ^ 6) + α / σ * t + (4 * ε * D ^ 2 + (|α / σ| + 1))
  nlinarith only [hsq, hB', hprod, hα']

lemma finite_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, hd, hb⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨min d (f i), lt_min hd (hf i (Finset.mem_insert_self i s)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb j hj)

lemma descent {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ)
    (hL : 0 < L) (hE : Differentiable ℝ E)
    (hLip : ∀ x y, ‖gradRn E x - gradRn E y‖ ≤ L * ‖x - y‖)
    (x d : EuclideanSpace ℝ (Fin m)) :
    E (x + d) ≤ E x + ⟪gradRn E x, d⟫_ℝ + L / 2 * ‖d‖ ^ 2 := by
  let g := gradRn E
  have hfd (z : EuclideanSpace ℝ (Fin m)) :
      (InnerProductSpace.toDual ℝ _ (g z)) = fderiv ℝ E z :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply _
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ => E (x + t • d))
      ⟪g (x + t • d), d⟫_ℝ t := by
    have hp : HasDerivAt (fun t : ℝ => x + t • d) d t := by
      convert ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const d)) using 1 <;> first | rfl | simp
    have hh := ((hE (x + t • d)).hasFDerivAt.comp_hasDerivAt t hp)
    rw [← hfd, InnerProductSpace.toDual_apply_apply] at hh
    exact hh
  let F := fun t : ℝ => E (x + t • d) - t * ⟪g x, d⟫_ℝ - (L / 2 * ‖d‖ ^ 2) * t ^ 2
  have hF (t : ℝ) : HasDerivAt F
      (⟪g (x + t • d), d⟫_ℝ - ⟪g x, d⟫_ℝ - (L / 2 * ‖d‖ ^ 2) * (2 * t)) t := by
    convert ((hpath t).sub ((hasDerivAt_id t).mul_const ⟪g x, d⟫_ℝ)).sub
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2)) using 1 <;> first | rfl | (simp <;> ring)
  have ha : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht0 : 0 ≤ t := (Set.mem_Icc.mp (interior_subset ht)).1
    rw [(hF t).deriv, ← inner_sub_left]
    have hl := hLip (x + t • d) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hl
    have hb := (real_inner_le_norm (g (x + t • d) - g x) d).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg d))
    nlinarith only [hb]
  have hh := ha (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  dsimp [F] at hh
  simp at hh
  linarith

end OMA.P_arxiv_1810_03358

open OMA.P_arxiv_1810_03358

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03358.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ε σ α he hs
    obtain ⟨C, hC⟩ := pair ε σ α he hs
    refine ⟨⟨-C, fun r hr => ?_⟩, fun cap => ?_⟩
    · linarith [hC r hr, div_pos hs hr]
    · let B := max 1 (cap + C)
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨σ / B, div_pos hs hB, fun r hr h => ?_⟩
      apply (div_le_iff₀ hB).2
      have hh : σ / r ≤ B := by
        have hB' : cap + C ≤ B := le_max_right _ _
        linarith [hC r hr]
      simpa [mul_comm] using (div_le_iff₀ hr).1 hh
  · intro N bonds ε σ q cul aux M hb he hs haux
    let S := fun i j : Fin N => Real.sqrt (σ i * σ j)
    let U := fun i j : Fin N => nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (S i j) (cul * q i * q j)
    have hp : ∀ i j, 0 < S i j := fun i j => Real.sqrt_pos.2 (mul_pos (hs i) (hs j))
    have hc : ∀ i j, ∃ C : ℝ, ∀ r : ℝ, 0 < r → S i j / r ≤ U i j r + C :=
      fun i j => pair _ _ _ (Real.sqrt_pos.2 (mul_pos (he i) (he j))) (hp i j)
    choose C hC using hc
    let J := fun i : Fin N => Finset.univ.filter (fun j => i < j)
    let K := ∑ i, ∑ j ∈ J i, C i j
    have hstretch (x : Conformation N) : 0 ≤ stretchEnergy bonds x := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (hb b hb') (sq_nonneg _)
    let W := fun (x : Conformation N) i j => U i j ‖x i - x j‖ + C i j
    have hW (x : Conformation N) (hx : IsCollisionFree x) (i j : Fin N) (hj : j ∈ J i) :
        0 ≤ W x i j := by
      have hr := hx i j (ne_of_lt (Finset.mem_filter.mp hj).2)
      exact (div_nonneg (hp i j).le hr.le).trans (hC i j _ hr)
    have hsum (x : Conformation N) : (∑ i, ∑ j ∈ J i, W x i j) = nonbondedEnergy ε σ q cul x + K := by
      simp only [W, Finset.sum_add_distrib, K, nonbondedEnergy, U, S, J]
    refine ⟨⟨M - K, fun x hx => ?_⟩, fun cap => ?_⟩
    · have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (hW x hx i))
      rw [hsum] at hh
      unfold oplsEnergy
      linarith [hstretch x, haux x]
    · obtain ⟨d, hd, hδ⟩ := finite_pos (Finset.univ : Finset (Fin N × Fin N))
        (fun p => S p.1 p.2) (fun p _ => hp p.1 p.2)
      let B := max 1 (cap - M + K)
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨d / B, div_pos hd hB, fun x hx hcap => ?_⟩
      have core (i j : Fin N) (hij : i < j) : d / B ≤ ‖x i - x j‖ := by
        have hj : j ∈ J i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hh := (Finset.single_le_sum (hW x hx i) hj).trans
          (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (hW x hx i)) (Finset.mem_univ i))
        rw [hsum] at hh
        have hbound : W x i j ≤ B := by
          have hx' := hstretch x
          have ha := haux x
          unfold oplsEnergy at hcap
          linarith [le_max_right 1 (cap - M + K)]
        have hr := hx i j (ne_of_lt hij)
        have hs' := (hC i j _ hr).trans hbound
        apply (div_le_iff₀ hB).2
        exact (hδ (i,j) (Finset.mem_univ _)).trans (by simpa [mul_comm] using (div_le_iff₀ hr).1 hs')
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact core i j h
      · simpa [norm_sub_rev] using core j i h
  · intro m E L E_inf x₀ hL hE hLip h_inf
    have hstep (t : ℕ) : E (gdStep E L (t + 1) x₀) ≤
        E (gdStep E L t x₀) - (1 / (2 * L)) * ‖gradRn E (gdStep E L t x₀)‖ ^ 2 := by
      let x := gdStep E L t x₀
      let g := gradRn E x
      have hh := descent E L hL hE hLip x (-(L⁻¹ • g))
      rw [← sub_eq_add_neg] at hh
      change E (x - L⁻¹ • g) ≤ E x - (1 / (2 * L)) * ‖g‖ ^ 2
      convert hh using 1
      simp only [g, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL]
      field_simp
      <;> ring
    refine ⟨hstep, ?_⟩
    intro k hk
    by_contra! hn
    let a := 2 * L * (E x₀ - E_inf) / (k : ℝ)
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hh (n : ℕ) (hn' : n ≤ k) :
        E (gdStep E L n x₀) ≤ E x₀ - (n : ℝ) * ((1 / (2 * L)) * a) := by
      induction n with
      | zero => simp [gdStep]
      | succ n ih =>
        have hn'' : n < k := by omega
        have hlt := mul_lt_mul_of_pos_left (hn n hn'') (show 0 < 1 / (2 * L) by positivity)
        rw [Nat.cast_succ]
        linarith [hstep n, ih (by omega)]
    have hlast := hh (k-1) (by omega)
    have hlt := mul_lt_mul_of_pos_left (hn (k-1) (by omega)) (show 0 < 1 / (2 * L) by positivity)
    have hfinal := hstep (k-1)
    have hkeq : k-1+1 = k := by omega
    rw [hkeq] at hfinal
    have hcast : ((k-1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
    have hcancel : (k : ℝ) * ((1 / (2 * L)) * a) = E x₀ - E_inf := by
      dsimp [a]; field_simp
    rw [hcast] at hlast
    nlinarith only [h_inf (gdStep E L k x₀), hlast, hlt, hfinal, hcancel]
