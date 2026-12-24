import OMAStatements.S_mo_303633

open OMA.S_mo_303633

theorem OMA.solution : type_of% @OMA.S_mo_303633.main := by
  intro G _ _ p σ
  funext x
  -- the pointwise shape of the second differential
  have hF : ∀ h : G,
      (σ (fun i => Fin.snoc (α := fun _ => G) x h i.succ)
        + ∑ j : Fin (p+1), (-1 : ℚ) ^ (j.val + 1) *
            σ (Fin.contractNth j.castSucc (· * ·) (Fin.snoc (α := fun _ => G) x h))
        + (-1 : ℚ) ^ (p + 1 + 1) * σ (fun i => Fin.snoc (α := fun _ => G) x h i.castSucc))
      = σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.succ) h)
        + ∑ i : Fin p, (-1 : ℚ) ^ (i.val + 1) *
            σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) x) h)
        + (-1 : ℚ) ^ (p + 1) *
            σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) (x (Fin.last p) * h))
        + (-1 : ℚ) ^ (p + 1 + 1) * σ x := by
    intro h
    have h_succ : (fun i : Fin (p+1) => Fin.snoc (α := fun _ => G) x h i.succ)
        = Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.succ) h := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
    have h_cast : (fun i : Fin (p+1) => Fin.snoc (α := fun _ => G) x h i.castSucc) = x := by
      funext i
      simp only [Fin.snoc_castSucc]
    have h_contract : ∀ i : Fin p,
        Fin.contractNth i.castSucc.castSucc (· * ·) (Fin.snoc (α := fun _ => G) x h)
          = Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) x) h := by
      intro i
      funext k
      simp only [Fin.contractNth, Fin.snoc, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> simp_all
      all_goals first | (exfalso; omega) | congr 1
    have h_last :
        Fin.contractNth (Fin.last p).castSucc (· * ·) (Fin.snoc (α := fun _ => G) x h)
          = Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) (x (Fin.last p) * h) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [Fin.contractNth_apply_of_eq, Fin.snoc_castSucc, Fin.snoc_last]
      · simp [Fin.contractNth_apply_of_lt, Fin.snoc_castSucc]
    rw [h_succ, h_cast, Fin.sum_univ_castSucc, h_last]
    simp only [h_contract, Fin.val_castSucc, Fin.val_last]
    ring_nf
  simp only [cobar, hom, Pi.add_apply]
  simp_rw [hF]
  simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hT3 : (∑ i : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) (x (Fin.last p) * i)))
      = ∑ i : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) i) := by
    exact Fintype.sum_bijective (fun i => x (Fin.last p) * i) (Group.mulLeft_bijective _)
      (fun i => σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) (x (Fin.last p) * i)))
      (fun i => σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) i)) (fun i => rfl)
  rw [hT3]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  have hT2fac :
      (∑ x_1 : G, ∑ x_2 : Fin p,
        ((Fintype.card G : ℚ))⁻¹ *
          σ (Fin.snoc (α := fun _ => G) (x_2.castSucc.contractNth (fun x1 x2 => x1 * x2) x) x_1) *
            (-1) ^ p * (-1) ^ ((x_2 : ℕ)))
      = (((Fintype.card G : ℚ))⁻¹ * (-1) ^ p) *
        (∑ x_1 : G, ∑ x_2 : Fin p,
          σ (Fin.snoc (α := fun _ => G) (x_2.castSucc.contractNth (fun x1 x2 => x1 * x2) x) x_1) *
            (-1) ^ ((x_2 : ℕ))) := by
    simp_rw [show ∀ (x_1 : G) (x_2 : Fin p),
        ((Fintype.card G : ℚ))⁻¹ *
          σ (Fin.snoc (α := fun _ => G) (x_2.castSucc.contractNth (fun x1 x2 => x1 * x2) x) x_1) *
            (-1) ^ p * (-1) ^ ((x_2 : ℕ))
        = (((Fintype.card G : ℚ))⁻¹ * (-1) ^ p) *
          (σ (Fin.snoc (α := fun _ => G) (x_2.castSucc.contractNth (fun x1 x2 => x1 * x2) x) x_1) *
            (-1) ^ ((x_2 : ℕ))) from fun x_1 x_2 => by ring]
    simp only [← Finset.mul_sum]
  rw [hT2fac]
  simp only [Finset.sum_neg_distrib]
  have hcard : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := G))
  have hsign : (-1 : ℚ) ^ (p * 2) = 1 := by
    rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsign]
  field_simp
  ring

