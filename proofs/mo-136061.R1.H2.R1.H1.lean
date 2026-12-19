import OMAReductions.R_mo_136061_R1_H2_R1

-- Credit: @longvvy

open Finset

theorem OMA.solution : OMA.R_mo_136061_R1_H2_R1.H1 := by
  unfold OMA.R_mo_136061_R1_H2_R1.H1
  intro w N
  dsimp only
  intro hw a b hf hmax
  let s : ℝ := w / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let k (j : ℕ) : ℝ := (j : ℝ)^2 - 1
  have hk (j : ℕ) (hj : j ≠ 0) (hj' : j ≠ 1) : k j ≠ 0 := by
    have h : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    dsimp [k]
    nlinarith
  let u (j : ℕ) := if j = 0 then 0 else k j * a j / s
  let v (j : ℕ) := if j = 0 then 0 else k j * b j / s
  let F (A B : ℕ → ℝ) (t : ℝ) :=
    ∑ j ∈ range (N+1), (A j * Real.cos ((j:ℝ)*t) + B j * Real.sin ((j:ℝ)*t))
  have hform (a b A B : ℕ → ℝ) (ha : a 0 = s) (hA : A 0 = 0) (hB : B 0 = 0)
      (hrel : ∀ j ≠ 0, k j * a j = s * A j ∧ k j * b j = s * B j) (t : ℝ) :
      (∑ j ∈ range (N+1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j:ℝ)*t) + b j * Real.sin ((j:ℝ)*t))) = s - s * F A B t := by
    have hc : (∑ j ∈ range (N+1), (if j = 0 then s else 0)) = s := by simp
    calc
      _ = ∑ j ∈ range (N+1), ((if j = 0 then s else 0) -
            s * (A j * Real.cos ((j:ℝ)*t) + B j * Real.sin ((j:ℝ)*t))) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j = 0
        · subst j
          simp [ha, hA, hB]
        · simp only [if_neg h, zero_sub]
          obtain ⟨h1,h2⟩ := hrel j h
          dsimp [k] at h1 h2
          linear_combination
            -Real.cos ((j:ℝ)*t) * h1 - Real.sin ((j:ℝ)*t) * h2
      _ = _ := by rw [sum_sub_distrib, hc, ← mul_sum]
  have henergy (a b A B : ℕ → ℝ) (ha : a 0 = s) (hb : b 0 = 0)
      (hA : A 0 = 0) (hB : B 0 = 0)
      (hrel : ∀ j ≠ 0, k j * a j = s * A j ∧ k j * b j = s * B j) :
      (∑ j ∈ range (N+1), (8 / k j) * (A j^2 + B j^2)) =
        (8 / s^2) * ((∑ j ∈ range (N+1), k j * (a j^2 + b j^2)) + s^2) := by
    have hc : (∑ j ∈ range (N+1), (if j = 0 then s^2 else 0)) = s^2 := by simp
    calc
      _ = ∑ j ∈ range (N+1), (8 / s^2) *
            (k j * (a j^2 + b j^2) + if j = 0 then s^2 else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases hz : j = 0
        · subst j
          simp [ha, hb, hA, hB, k]
        by_cases ho : j = 1
        · subst j
          simp [k]
        obtain ⟨h1,h2⟩ := hrel j hz
        have e1 : A j = k j * a j / s := (eq_div_iff hs.ne').2 (by linarith)
        have e2 : B j = k j * b j / s := (eq_div_iff hs.ne').2 (by linarith)
        rw [e1,e2,if_neg hz,add_zero]
        field_simp [hs.ne', hk j hz ho] <;> ring
      _ = _ := by rw [← mul_sum, sum_add_distrib, hc]
  obtain ⟨ha0,hb0,ha1,hb1,hev,hpos⟩ := hf
  have hu0 : u 0 = 0 := by simp [u]
  have hv0 : v 0 = 0 := by simp [v]
  have hrel : ∀ j ≠ 0, k j * a j = s * u j ∧ k j * b j = s * v j := by
    intro j hj
    simp [u,v,hj, mul_div_cancel₀, mul_comm, hs.ne']
  have huv (j : ℕ) (h : j ≤ N) (hj : 0 < j) (he : Even j) : u j = 0 ∧ v j = 0 := by
    obtain ⟨h1,h2⟩ := hev j h hj he
    simp [u,v,h1,h2]
  have hshift (t : ℝ) : F u v (t + Real.pi) = - F u v t := by
    unfold F
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rcases Nat.even_or_odd j with he | ho
    · by_cases hz : j = 0
      · subst j
        simp [hu0,hv0]
      obtain ⟨h1,h2⟩ := huv j (by simpa using hj) (Nat.pos_of_ne_zero hz) he
      simp [h1,h2]
    · rw [mul_add, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, ho.neg_one_pow]
      ring
  have hun (t : ℝ) : F u v t ≤ 1 := by
    have h := hpos t
    rw [hform a b u v ha0 hu0 hv0 hrel] at h
    by_contra! hn
    nlinarith [mul_pos hs (show 0 < F u v t - 1 by linarith)]
  refine ⟨u,v,⟨⟨hu0,hv0,by simp [u,k],by simp [v,k],huv⟩,?_⟩,?_,?_⟩
  · intro t
    change |F u v t| ≤ 1
    have h := hun (t + Real.pi)
    rw [hshift] at h
    exact abs_le.mpr ⟨by linarith, hun t⟩
  · intro A B hball
    obtain ⟨⟨hA0,hB0,hA1,hB1,hEven⟩,hbound⟩ := hball
    let aa (j : ℕ) := if j = 0 then s else s * A j / k j
    let bb (j : ℕ) := if j = 0 then 0 else s * B j / k j
    have haa : aa 0 = s := by simp [aa]
    have hbb : bb 0 = 0 := by simp [bb]
    have hnew : ∀ j ≠ 0, k j * aa j = s * A j ∧ k j * bb j = s * B j := by
      intro j hj
      by_cases ho : j = 1
      · subst j
        simp [k,hA1,hB1]
      simp [aa,bb,hj,mul_div_cancel₀,mul_comm,hk j hj ho]
    have hf' : _ := hmax aa bb (by
      refine ⟨haa,hbb,by simp [aa,hA1],by simp [bb,hB1],?_,?_⟩
      · intro j hN hp he
        obtain ⟨e1,e2⟩ := hEven j hN hp he
        simp [aa,bb,Nat.ne_of_gt hp,e1,e2]
      · intro t
        rw [hform aa bb A B haa hA0 hB0 hnew]
        have ht : F A B t ≤ 1 := (abs_le.mp (hbound t)).2
        nlinarith [mul_nonneg hs.le (show 0 ≤ 1 - F A B t by linarith)])
    change (∑ j ∈ range (N+1), (8 / k j) * (A j^2 + B j^2)) ≤
      ∑ j ∈ range (N+1), (8 / k j) * (u j^2 + v j^2)
    rw [henergy aa bb A B haa hbb hA0 hB0 hnew,
      henergy a b u v ha0 hb0 hu0 hv0 hrel]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hf' _) (by positivity)
  · rintro ⟨φ,hφ⟩
    refine ⟨φ,?_⟩
    intro j hj
    have h := hφ j hj
    by_cases hz : j = 0
    · subst j
      simp [hb0]
    by_cases ho : j = 1
    · subst j
      simp [ha1,hb1]
    have hne : k j / s ≠ 0 := div_ne_zero (hk j hz ho) hs.ne'
    apply mul_left_cancel₀ hne
    simpa [u,v,hz,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
