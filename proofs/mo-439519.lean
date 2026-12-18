import OMAStatements.S_mo_439519

open OMA.S_mo_439519

namespace OMA.P_mo_439519

noncomputable def u {m : ℕ} (i : Fin m) : ℝ := i.val / ((m : ℝ) + 1)
noncomputable def v {m : ℕ} (i : Fin m) : ℝ := Real.sqrt (2 - u i ^ 2)

lemma ub {m : ℕ} (i : Fin m) : 0 ≤ u i ∧ u i ≤ 1 := by
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  constructor
  · unfold u
    positivity
  · unfold u
    apply (div_le_iff₀ (by positivity)).2
    linarith

lemma circle {m : ℕ} (i : Fin m) : u i ^ 2 + v i ^ 2 = 2 := by
  obtain ⟨h₁,h₂⟩ := ub i
  have h : 0 ≤ 2 - u i ^ 2 := by nlinarith
  unfold v
  rw [Real.sq_sqrt h]
  ring

lemma vp {m : ℕ} (i : Fin m) : 0 < v i := by
  obtain ⟨h₁,h₂⟩ := ub i
  apply Real.sqrt_pos.2
  nlinarith

lemma ui {m : ℕ} {i j : Fin m} (h : u i = u j) : i = j := by
  unfold u at h
  have hh : (m : ℝ) + 1 ≠ 0 := by positivity
  have he : (i.val : ℝ) = j.val := (div_left_inj' hh).mp h
  exact Fin.ext (by exact_mod_cast he)

noncomputable def point {m : ℕ} : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin 4)
  | Sum.inl i => WithLp.toLp 2 ![u i, v i, 0, 0]
  | Sum.inr i => WithLp.toLp 2 ![0, 0, u i, v i]

lemma point_inj {m : ℕ} : Function.Injective (@point m) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      congr 1
      apply ui
      simpa [point, PiLp.toLp_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h
    | inr j =>
      have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h
      simp [point, PiLp.toLp_apply] at hh
      linarith [vp i]
  | inr i =>
    cases j with
    | inl j =>
      have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) h
      simp [point, PiLp.toLp_apply] at hh
      linarith [vp i]
    | inr j =>
      congr 1
      apply ui
      simpa [point, PiLp.toLp_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h

noncomputable def ctr (m : ℕ) : Fin (m+m) ↪ EuclideanSpace ℝ (Fin 4) :=
  ⟨point ∘ finSumFinEquiv.symm, point_inj.comp finSumFinEquiv.symm.injective⟩

lemma dsq (x y : EuclideanSpace ℝ (Fin 4)) :
    dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2+(x 3-y 3)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_succ, Real.dist_eq, sq_abs]
  ring

lemma cross {m : ℕ} (i j : Fin m) :
    ∃ y, dist y (point (Sum.inl i)) ≤ 1 ∧ dist y (point (Sum.inr j)) ≤ 1 := by
  refine ⟨WithLp.toLp 2 ![u i / 2, v i / 2, u j / 2, v j / 2], ?_, ?_⟩
  all_goals
    have h := circle i
    have h' := circle j
    apply le_of_sq_le_sq _ (by norm_num)
    rw [dsq]
    simp [point, PiLp.toLp_apply]
    nlinarith

lemma tangent {m : ℕ} (i j : Fin m) (y : EuclideanSpace ℝ (Fin 4))
    (hi : dist y (point (Sum.inl i)) ≤ 1) (hj : dist y (point (Sum.inr j)) ≤ 1) :
    y 0 = u i / 2 ∧ y 1 = v i / 2 ∧ y 2 = u j / 2 ∧ y 3 = v j / 2 := by
  have hi' : dist y (point (Sum.inl i)) ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := y) (y := point (Sum.inl i))]
  have hj' : dist y (point (Sum.inr j)) ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := y) (y := point (Sum.inr j))]
  rw [dsq] at hi' hj'
  simp [point, PiLp.toLp_apply] at hi' hj'
  have h : (y 0-u i/2)^2+(y 1-v i/2)^2+(y 2-u j/2)^2+(y 3-v j/2)^2 ≤ 0 := by
    nlinarith [circle i, circle j]
  have h0 := sq_nonneg (y 0-u i/2)
  have h1 := sq_nonneg (y 1-v i/2)
  have h2 := sq_nonneg (y 2-u j/2)
  have h3 := sq_nonneg (y 3-v j/2)
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma only_two {m : ℕ} (i j : Fin m) (y : EuclideanSpace ℝ (Fin 4))
    (hi : dist y (point (Sum.inl i)) ≤ 1) (hj : dist y (point (Sum.inr j)) ≤ 1)
    (k : Fin m ⊕ Fin m) (hk : dist y (point k) ≤ 1) :
    k = Sum.inl i ∨ k = Sum.inr j := by
  obtain ⟨h0,h1,h2,h3⟩ := tangent i j y hi hj
  have hk' : dist y (point k)^2 ≤ 1 := by nlinarith [dist_nonneg (x := y) (y := point k)]
  rw [dsq, h0,h1,h2,h3] at hk'
  cases k with
  | inl k =>
    left
    congr 1
    apply ui
    simp [point, PiLp.toLp_apply] at hk'
    have hh : (u k-u i)^2+(v k-v i)^2 ≤ 0 := by
      nlinarith [circle i,circle j,circle k]
    nlinarith [sq_nonneg (u k-u i),sq_nonneg (v k-v i)]
  | inr k =>
    right
    congr 1
    apply ui
    simp [point, PiLp.toLp_apply] at hk'
    have hh : (u k-u j)^2+(v k-v j)^2 ≤ 0 := by
      nlinarith [circle i,circle j,circle k]
    nlinarith [sq_nonneg (u k-u j),sq_nonneg (v k-v j)]

noncomputable def edge {m : ℕ} (p : Fin m × Fin m) : CechSimplex (ctr m) 1 := by
  classical
  let a : Fin (m+m) := finSumFinEquiv (Sum.inl p.1)
  let b : Fin (m+m) := finSumFinEquiv (Sum.inr p.2)
  have hab : a ≠ b := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
  refine ⟨{a,b}, by simp [hab], ?_⟩
  obtain ⟨y,hy,hz⟩ := cross p.1 p.2
  refine ⟨y, ?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · simpa only [ctr, Function.Embedding.coeFn_mk, Function.comp_apply, a, Equiv.symm_apply_apply] using hy
  · simpa only [ctr, Function.Embedding.coeFn_mk, Function.comp_apply, b, Equiv.symm_apply_apply] using hz

lemma edge_inj {m : ℕ} : Function.Injective (@edge m) := by
  classical
  intro p q h
  have he : (edge p).val = (edge q).val := congrArg Subtype.val h
  change {finSumFinEquiv (Sum.inl p.1), finSumFinEquiv (Sum.inr p.2)} =
    ({finSumFinEquiv (Sum.inl q.1), finSumFinEquiv (Sum.inr q.2)} : Finset (Fin (m+m))) at he
  have ha : finSumFinEquiv (Sum.inl p.1) ∈ ({finSumFinEquiv (Sum.inl q.1), finSumFinEquiv (Sum.inr q.2)} : Finset (Fin (m+m))) := by rw [← he]; simp
  have hb : finSumFinEquiv (Sum.inr p.2) ∈ ({finSumFinEquiv (Sum.inl q.1), finSumFinEquiv (Sum.inr q.2)} : Finset (Fin (m+m))) := by rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false, false_or] at ha hb
  exact Prod.ext ha hb

lemma edge_row {m : ℕ} (p : Fin m × Fin m) (t : CechSimplex (ctr m) 2) :
    cechBoundary (ctr m) 1 (edge p) t = 0 := by
  classical
  unfold cechBoundary
  apply Finset.sum_eq_zero
  intro k hk
  split
  next he =>
    exfalso
    have hs : (edge p).val ⊆ t.val := he ▸ Finset.erase_subset k t.val
    obtain ⟨y,hy⟩ := t.property.2
    have ha := hy _ (hs (show finSumFinEquiv (Sum.inl p.1) ∈ (edge p).val by simp [edge]))
    have hb := hy _ (hs (show finSumFinEquiv (Sum.inr p.2) ∈ (edge p).val by simp [edge]))
    have ht : t.val ⊆ (edge p).val := by
      intro z hz
      have hh := only_two p.1 p.2 y (by simpa only [ctr, Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply] using ha) (by simpa only [ctr, Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply] using hb) (finSumFinEquiv.symm z) (by simpa [ctr] using hy z hz)
      rcases hh with hh | hh
      · have hh' := congrArg finSumFinEquiv hh
        simp at hh'
        simp [edge,hh']
      · have hh' := congrArg finSumFinEquiv hh
        simp at hh'
        simp [edge,hh']
    have hc := Finset.card_le_card ht
    rw [t.property.1, (edge p).property.1] at hc
    omega
  next => rfl

lemma bound (m : ℕ) : m*m - (m+m) ≤ cechBetti (ctr m) 1 := by
  classical
  letI := Fintype.ofFinite (CechSimplex (ctr m) 0)
  letI := Fintype.ofFinite (CechSimplex (ctr m) 1)
  letI := Fintype.ofFinite (CechSimplex (ctr m) 2)
  let s : Finset (CechSimplex (ctr m) 1) := Finset.univ.image edge
  have hs : s.card = m*m := by
    rw [Finset.card_image_of_injective _ edge_inj]
    simp
  have hr : cechBoundaryRank (ctr m) 1 ≤ sᶜ.card := by
    unfold cechBoundaryRank
    apply Matrix.rank_le_card_of_support_subset
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_compl]
    intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    apply hx
    ext t
    exact edge_row p t
  have h0 : cechBoundaryRank (ctr m) 0 ≤ m+m := by
    unfold cechBoundaryRank
    apply (Matrix.rank_le_card_height _).trans
    let f : CechSimplex (ctr m) 0 → Fin (m+m) := fun x => Classical.choose (Finset.card_eq_one.mp x.property.1)
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      exact (Classical.choose_spec (Finset.card_eq_one.mp x.property.1)).trans
        ((congrArg (fun z : Fin (m+m) => ({z} : Finset (Fin (m+m)))) h).trans
        (Classical.choose_spec (Finset.card_eq_one.mp y.property.1)).symm)
    simpa using Fintype.card_le_of_injective f hf
  have hc := Finset.card_add_card_compl s
  rw [← Nat.card_eq_fintype_card] at hc
  change m*m - (m+m) ≤ Nat.card (CechSimplex (ctr m) 1) - cechBoundaryRank (ctr m) 0 - cechBoundaryRank (ctr m) 1
  omega

end OMA.P_mo_439519

open OMA.P_mo_439519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439519.main) := by
  intro h
  obtain ⟨c,hc⟩ := h 4 1 (by decide) (by decide)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*c+2)
  have hb := bound m
  have hcc := hc (m+m) (ctr m)
  have hm0 : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    subst m
    have ht := hc 2 (ctr 1)
    norm_num at hm
    have hh : 0 ≤ (cechBetti (ctr 1) 1 : ℝ) := by positivity
    norm_num at ht
    linarith
  have hh : m+m ≤ m*m := by
    by_cases hh : m = 1
    · subst m
      norm_num at hm
      have ht := hc 2 (ctr 1)
      have hz : 0 ≤ (cechBetti (ctr 1) 1 : ℝ) := by positivity
      norm_num at ht
      linarith
    · have : 2 ≤ m := by omega
      nlinarith
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hh] at hb
  push_cast at hb hcc
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm0
  nlinarith [mul_pos hp (sub_pos.mpr hm)]
