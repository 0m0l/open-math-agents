import OMAStatements.S_mo_188329

open OMA.S_mo_188329
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  intro k _
  classical
  let f : Polynomial (Polynomial k) →ₐ[k] Polynomial k :=
    aevalTower (AlgHom.id k (Polynomial k)) 0
  let g : Polynomial (Polynomial k) →ₐ[k] Polynomial k :=
    ((Algebra.ofId k (Polynomial k)).comp (aeval (0 : k))).comp f
  have hf (p : Polynomial (Polynomial k)) : f p = p.coeff 0 := by
    change p.eval₂ (AlgHom.id k (Polynomial k)).toRingHom 0 = _
    rw [eval₂_at_zero]
    rfl
  have hg (p : Polynomial (Polynomial k)) : g p = C ((p.coeff 0).coeff 0) := by
    change C (aeval (0 : k) (f p)) = _
    rw [hf, ← coeff_zero_eq_aeval_zero]
  let S := AlgHom.equalizer f g
  have hconst (p : S) : (p.val.coeff 0) = C ((p.val.coeff 0).coeff 0) := by
    have h : f p.val = g p.val := p.property
    rwa [hf, hg] at h
  let I : Ideal S :=
    { carrier := {p | p.val.coeff 0 = 0}
      zero_mem' := by change (0 : Polynomial (Polynomial k)).coeff 0 = 0; simp
      add_mem' := by
        intro p q hp hq
        change p.val.coeff 0 = 0 at hp
        change q.val.coeff 0 = 0 at hq
        change (p.val + q.val).coeff 0 = 0
        simp [hp, hq]
      smul_mem' := by
        intro p q hq
        change q.val.coeff 0 = 0 at hq
        change (p.val * q.val).coeff 0 = 0
        simp [hq] }
  have hn : ¬ IsNoetherianRing S := by
    intro hN
    obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg S).mp hN I
    let d : S → ℕ := fun p => (p.val.coeff 1).natDegree
    let n := t.sup d + 1
    let J : Ideal S :=
      { carrier := {p | p.val.coeff 0 = 0 ∧ (p.val.coeff 1).coeff n = 0}
        zero_mem' := by
          change (0 : Polynomial (Polynomial k)).coeff 0 = 0 ∧
            ((0 : Polynomial (Polynomial k)).coeff 1).coeff n = 0
          simp
        add_mem' := by
          intro p q hp hq
          change p.val.coeff 0 = 0 ∧ (p.val.coeff 1).coeff n = 0 at hp
          change q.val.coeff 0 = 0 ∧ (q.val.coeff 1).coeff n = 0 at hq
          change (p.val + q.val).coeff 0 = 0 ∧ ((p.val + q.val).coeff 1).coeff n = 0
          simp [hp.1, hq.1, hp.2, hq.2]
        smul_mem' := by
          intro p q hq
          change q.val.coeff 0 = 0 ∧ (q.val.coeff 1).coeff n = 0 at hq
          change (p.val * q.val).coeff 0 = 0 ∧ ((p.val * q.val).coeff 1).coeff n = 0
          constructor
          · simp [hq.1]
          · rw [mul_coeff_one, hq.1, mul_zero, add_zero, hconst p, coeff_C_mul, hq.2, mul_zero] }
    have hIJ : I ≤ J := by
      rw [← ht, Ideal.span_le]
      intro p hp
      have hpi : p ∈ I := ht ▸ Ideal.subset_span hp
      change p.val.coeff 0 = 0 at hpi
      change p.val.coeff 0 = 0 ∧ (p.val.coeff 1).coeff n = 0
      refine ⟨hpi, coeff_eq_zero_of_natDegree_lt ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := d) hp)
    let q : S := ⟨C (X ^ n : Polynomial k) * X, by
      change f _ = g _
      rw [hf, hg]
      simp⟩
    have hqi : q ∈ I := by
      change (C (X ^ n : Polynomial k) * X).coeff 0 = 0
      simp
    have hqj := hIJ hqi
    change _ ∧ ((C (X ^ n : Polynomial k) * X).coeff 1).coeff n = 0 at hqj
    have hbad := hqj.2
    rw [coeff_C_mul_X, if_pos rfl, coeff_X_pow_self] at hbad
    exact one_ne_zero hbad
  refine ⟨f, g, hn, ?_⟩
  intro h
  letI : Algebra.FiniteType k S := S.fg_iff_finiteType.mp h
  exact hn (Algebra.FiniteType.isNoetherianRing k S)
