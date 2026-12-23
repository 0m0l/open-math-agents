import OMAReductions.R_mo_459060_R1

-- Step mo-459060.R1.H2: hypothesis H2 of reduction mo-459060.R1
-- Credit: @Clavskob
-- Counterexample family: an edge of weight 1, one endpoint joined with weight 3/(4m+1) to every vertex of
-- K_{m,m} with weight 1/(2m). The top eigenvalue is 3, its eigenvector has one sign on all of K_{m,m},
-- so sign rounding gets at most 10 while the maximum cut is at least 2m.

open OMA.S_mo_459060 Matrix

namespace OMA.Step

abbrev T (m : ℕ) := Fin 2 ⊕ (Fin m ⊕ Fin m)

noncomputable def W (m : ℕ) : T m → T m → ℝ
  | .inl i, .inl j => if i = j then 0 else 1
  | .inl i, .inr _ => if i = 0 then 3 / (4 * m + 1) else 0
  | .inr _, .inl i => if i = 0 then 3 / (4 * m + 1) else 0
  | .inr (.inl _), .inr (.inr _) => 1 / (2 * m)
  | .inr (.inr _), .inr (.inl _) => 1 / (2 * m)
  | _, _ => 0

theorem W_symm (m : ℕ) (s t : T m) : W m s t = W m t s := by
  rcases s with i | i | i <;> rcases t with j | j | j <;> simp [W, eq_comm]

theorem W_nonneg (m : ℕ) (s t : T m) : 0 ≤ W m s t := by
  rcases s with i | i | i <;> rcases t with j | j | j <;> simp only [W] <;>
    (try split_ifs) <;> positivity

theorem W_diag (m : ℕ) (s : T m) : W m s s = 0 := by
  rcases s with i | i | i <;> simp [W]

/-- Laplacian action on the index type `T m`. -/
noncomputable def lap (m : ℕ) (u : T m → ℝ) (s : T m) : ℝ := ∑ t, W m s t * (u s - u t)

theorem lap0 (m : ℕ) (u : T m → ℝ) : lap m u (.inl 0) = (u (.inl 0) - u (.inl 1)) +
    3 / (4 * m + 1) * ((∑ k, (u (.inl 0) - u (.inr (.inl k)))) + ∑ k, (u (.inl 0) - u (.inr (.inr k)))) := by
  simp [lap, W, Fintype.sum_sum_type, Fin.sum_univ_two, (Finset.mul_sum _ _ _).symm, Finset.sum_sub_distrib, mul_add]
  ring

theorem lap1 (m : ℕ) (u : T m → ℝ) : lap m u (.inl 1) = u (.inl 1) - u (.inl 0) := by
  simp [lap, W, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem lapP (m : ℕ) (u : T m → ℝ) (k : Fin m) : lap m u (.inr (.inl k)) =
    3 / (4 * m + 1) * (u (.inr (.inl k)) - u (.inl 0)) +
    1 / (2 * m) * ∑ l, (u (.inr (.inl k)) - u (.inr (.inr l))) := by
  simp [lap, W, Fintype.sum_sum_type, Fin.sum_univ_two, (Finset.mul_sum _ _ _).symm, Finset.sum_sub_distrib]

theorem lapQ (m : ℕ) (u : T m → ℝ) (k : Fin m) : lap m u (.inr (.inr k)) =
    3 / (4 * m + 1) * (u (.inr (.inr k)) - u (.inl 0)) +
    1 / (2 * m) * ∑ l, (u (.inr (.inr k)) - u (.inr (.inl l))) := by
  simp [lap, W, Fintype.sum_sum_type, Fin.sum_univ_two, (Finset.mul_sum _ _ _).symm, Finset.sum_sub_distrib]

noncomputable def V (m : ℕ) : T m → ℝ
  | .inl i => if i = 0 then 4 * m else -(2 * m)
  | .inr _ => -1

theorem V_eig (m : ℕ) (hm : 0 < m) (s : T m) : lap m (V m) s = 3 * V m s := by
  have h1 : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (m : ℝ) ≠ 0 := by positivity
  rcases s with i | k | k
  · fin_cases i
    · show lap m (V m) (.inl 0) = 3 * V m (.inl 0)
      rw [lap0]
      simp [V]
      field_simp
      ring
    · show lap m (V m) (.inl 1) = 3 * V m (.inl 1)
      rw [lap1]
      simp [V]
      ring
  · rw [lapP]
    simp [V]
    field_simp
    ring
  · rw [lapQ]
    simp [V]
    field_simp
    ring

theorem top (m : ℕ) (hm : 0 < m) (ν : ℝ) (u : T m → ℝ) (hu : u ≠ 0)
    (h : ∀ s, lap m u s = ν * u s) : ν ≤ 3 := by
  by_contra hν
  push_neg at hν
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≠ 0 := by positivity
  set δ : ℝ := 3 / (4 * m + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hNδ : 2 * m * δ = 3 * (3 - δ) / 6 := by
    rw [hδ]; field_simp; ring
  set P := ∑ l, u (.inr (.inl l)) with hP
  set Q := ∑ l, u (.inr (.inr l)) with hQ
  have eP : ∀ k, (1 / 2 + δ - ν) * u (.inr (.inl k)) = δ * u (.inl 0) + 1 / (2 * m) * Q := by
    intro k
    have := h (.inr (.inl k))
    rw [lapP, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hQ, ← hδ] at this
    have e : 1 / (2 * (m : ℝ)) * (m * u (.inr (.inl k)) - Q)
        = 1 / 2 * u (.inr (.inl k)) - 1 / (2 * m) * Q := by field_simp
    rw [e] at this
    linarith
  have eQ : ∀ k, (1 / 2 + δ - ν) * u (.inr (.inr k)) = δ * u (.inl 0) + 1 / (2 * m) * P := by
    intro k
    have := h (.inr (.inr k))
    rw [lapQ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hP, ← hδ] at this
    have e : 1 / (2 * (m : ℝ)) * (m * u (.inr (.inr k)) - P)
        = 1 / 2 * u (.inr (.inr k)) - 1 / (2 * m) * P := by field_simp
    rw [e] at this
    linarith
  have hne : 1 / 2 + δ - ν ≠ 0 := by linarith
  let k0 : Fin m := ⟨0, hm⟩
  set p := u (.inr (.inl k0)) with hp
  set r := u (.inr (.inr k0)) with hr
  have cP : ∀ k, u (.inr (.inl k)) = p := fun k => mul_left_cancel₀ hne ((eP k).trans (eP k0).symm)
  have cQ : ∀ k, u (.inr (.inr k)) = r := fun k => mul_left_cancel₀ hne ((eQ k).trans (eQ k0).symm)
  have sP : P = m * p := by simp [hP, cP]
  have sQ : Q = m * r := by simp [hQ, cQ]
  have a1 := eP k0
  have a2 := eQ k0
  rw [← hp, sQ] at a1
  rw [← hr, sP] at a2
  have b1 : 1 / (2 * (m : ℝ)) * (m * r) = r / 2 := by field_simp
  have b2 : 1 / (2 * (m : ℝ)) * (m * p) = p / 2 := by field_simp
  rw [b1] at a1
  rw [b2] at a2
  have hpr : p = r := by
    have : (1 + δ - ν) * (p - r) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  have e1 : (δ - ν) * p = δ * u (.inl 0) := by rw [← hpr] at a1; linarith
  have e2 : u (.inl 1) - u (.inl 0) = ν * u (.inl 1) := by rw [← lap1 m u]; exact h _
  have e0 := h (.inl 0)
  rw [lap0, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hP, ← hQ, sP, sQ, ← hpr, ← hδ] at e0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e0
  have hsum : u (.inl 0) + u (.inl 1) + 2 * m * p = 0 := by
    have : ν * (u (.inl 0) + u (.inl 1) + 2 * m * p) = 0 := by
      linear_combination -e0 - e2 - (2 * (m : ℝ)) * e1
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  have hx : u (.inl 0) = 0 := by
    have key : u (.inl 0) * ((ν - 1) * (ν - δ) - (ν - δ) - 2 * m * δ * (ν - 1)) = 0 := by
      linear_combination (ν - 1) * (ν - δ) * hsum + (ν - δ) * e2 + 2 * (m : ℝ) * (ν - 1) * e1
    rcases mul_eq_zero.1 key with h' | h'
    · exact h'
    · exfalso
      rw [hNδ] at h'
      nlinarith [mul_pos (sub_pos.2 hν) (show 0 < ν - δ by linarith),
        mul_pos (sub_pos.2 hν) hδ0, mul_pos (sub_pos.2 hν) (sub_pos.2 hν)]
  have hy : u (.inl 1) = 0 := by
    rw [hx] at e2
    have : (ν - 1) * u (.inl 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  have hp0 : p = 0 := by
    rw [hx, mul_zero] at e1
    rcases mul_eq_zero.1 e1 with h' | h'
    · linarith
    · exact h'
  apply hu
  funext s
  rcases s with i | k | k
  · fin_cases i
    · exact hx
    · exact hy
  · simpa [hp0] using cP k
  · simpa [← hpr, hp0] using cQ k

theorem cut_round (m : ℕ) (hm : 0 < m) :
    ∑ s, ∑ t, W m s t * (1 - (if 0 < V m s then (1 : ℝ) else -1) * (if 0 < V m t then 1 else -1)) ≤ 10 := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < 4 * m := by positivity
  have h1 : ¬ (2 * (m : ℝ) < 0) := by linarith [show (0 : ℝ) ≤ 2 * m by positivity]
  have h3 : ¬ (1 : ℝ) < 0 := by norm_num
  simp [W, V, Fintype.sum_sum_type, Fin.sum_univ_two, hm, h1, h3]
  have : (m : ℝ) * (3 / (4 * m + 1)) ≤ 3 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  nlinarith

noncomputable def Y (m : ℕ) : T m → ℝ
  | .inr (.inr _) => -1
  | _ => 1

theorem cut_big (m : ℕ) (hm : 0 < m) :
    2 * (m : ℝ) ≤ ∑ s, ∑ t, W m s t * (1 - Y m s * Y m t) := by
  have h2 : (m : ℝ) ≠ 0 := by positivity
  simp [W, Y, Fintype.sum_sum_type, Fin.sum_univ_two]
  have : (m : ℝ) * ((m : ℝ)⁻¹ * 2⁻¹ * (1 + 1)) = 1 := by field_simp; ring
  have e : (0:ℝ) ≤ 3 / (4 * m + 1) := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) e]

end OMA.Step

open OMA.Step in
theorem OMA.solution : OMA.R_mo_459060_R1.H2 := by
  rintro ⟨α, hα, hq⟩
  obtain ⟨m, hm'⟩ := exists_nat_gt (5 / α)
  have hm : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm'
    exact_mod_cast this
  let e : Fin (Fintype.card (T m)) ≃ T m := (Fintype.equivFin (T m)).symm
  let w : Matrix (Fin (Fintype.card (T m))) (Fin (Fintype.card (T m))) ℝ :=
    Matrix.of fun i j => W m (e i) (e j)
  have hw : IsWeightedGraph w :=
    ⟨fun i j => W_symm m _ _, fun i j => W_nonneg m _ _, fun i => W_diag m _⟩
  have hL : ∀ (u : T m → ℝ) i, (laplacian w *ᵥ (u ∘ e)) i = lap m u (e i) := by
    intro u i
    rw [laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal, lap]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mulVec, dotProduct, w, of_apply,
      Function.comp]
    rw [← e.sum_comp (fun t => W m (e i) t * u (e i)), ← e.sum_comp (fun t => W m (e i) t * u t)]
  have cut : ∀ z : T m → ℝ, cutValue w (z ∘ e) = ∑ s, ∑ t, W m s t * (1 - z s * z t) := by
    intro z
    rw [cutValue, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    rfl
  have hdom : IsDominantEigenvector w (V m ∘ e) := by
    refine ⟨fun h => ?_, 3, ?_, ?_⟩
    · have := congrFun h (e.symm (.inr (.inl ⟨0, hm⟩)))
      simp [V] at this
    · funext i
      rw [hL, V_eig m hm]
      rfl
    · intro ν u hu h
      have hu' : u = (u ∘ e.symm) ∘ e := by funext i; simp
      refine top m hm ν (u ∘ e.symm) (fun h0 => hu (by rw [hu', h0]; rfl)) fun s => ?_
      have := congrFun h (e.symm s)
      rw [hu', hL] at this
      simpa using this
  have hnz : ∀ i, (V m ∘ e) i ≠ 0 := by
    intro i
    have : ∀ s, V m s ≠ 0 := by
      intro s
      rcases s with j | j | j
      · fin_cases j <;> simp [V, hm.ne']
      · simp [V]
      · simp [V]
    exact this _
  have hsign : IsSignVector (Y m ∘ e) := by
    intro i
    have : ∀ s, Y m s = 1 ∨ Y m s = -1 := by
      intro s
      rcases s with j | j | j <;> simp [Y]
    exact this _
  have key := hq _ w hw _ hdom hnz _ hsign
  have hr : signRound (V m ∘ e) = (fun s => if 0 < V m s then (1 : ℝ) else -1) ∘ e := rfl
  rw [hr, cut, cut] at key
  have h1 := cut_round m hm
  have h2 := cut_big m hm
  have h3 : 5 < (m : ℝ) * α := (div_lt_iff₀ hα).1 hm'
  nlinarith
