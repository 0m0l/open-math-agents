import OMAStatements.S_mo_510247
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_510247

theorem cN_A1 {G : Type} [Mul G] {n : ℕ} (g : Fin (n + 1) → G) (s : G) (j : Fin n) :
    Fin.contractNth (Fin.castSucc (Fin.castSucc j)) (· * ·) (Fin.snoc g s : Fin (n + 2) → G) =
      Fin.snoc (Fin.contractNth (Fin.castSucc j) (· * ·) g) s := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · have h1 : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < (Fin.castSucc (Fin.castSucc j) : Fin (n + 2)) := by
      simp only [Fin.val_last, Fin.val_castSucc]; omega
    have h2 : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) = (Fin.castSucc (Fin.castSucc j) : Fin (n + 2)) := by
      simp only [Fin.val_last, Fin.val_castSucc]; omega
    rw [Fin.contractNth, if_neg h1, if_neg h2, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.contractNth, Fin.contractNth]
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc]

theorem cN_A2 {G : Type} [Mul G] {n : ℕ} (g : Fin (n + 1) → G) (s : G) :
    Fin.contractNth (Fin.castSucc (Fin.last n)) (· * ·) (Fin.snoc g s : Fin (n + 2) → G) =
      Fin.snoc (Fin.init g) (g (Fin.last n) * s) := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · have h1 : ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < (Fin.castSucc (Fin.last n) : Fin (n + 2)) := by
      simp
    have h2 : ((Fin.last n : Fin (n + 1)) : ℕ) = (Fin.castSucc (Fin.last n) : Fin (n + 2)) := by
      simp
    rw [Fin.contractNth, if_neg h1, if_pos h2, Fin.snoc_last, Fin.succ_last, Fin.snoc_last,
      Fin.snoc_castSucc]
  · have h1 : ((Fin.castSucc k : Fin (n + 1)) : ℕ) < (Fin.castSucc (Fin.last n) : Fin (n + 2)) := by
      simp
    rw [Fin.contractNth, if_pos h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.init]

theorem cN_A3 {G : Type} [Mul G] {n : ℕ} (g : Fin (n + 1) → G) (s : G) :
    Fin.contractNth (Fin.last (n + 1)) (· * ·) (Fin.snoc g s : Fin (n + 2) → G) = g := by
  funext k
  have h1 : (k : ℕ) < (Fin.last (n + 1) : Fin (n + 2)) := by simp; omega
  rw [Fin.contractNth, if_pos h1, Fin.snoc_castSucc]

theorem cN_A4 {G : Type} [Mul G] {n : ℕ} (g : Fin (n + 1) → G) :
    Fin.contractNth (Fin.last n) (· * ·) g = Fin.init g := by
  funext k
  have h1 : (k : ℕ) < (Fin.last n : Fin (n + 1)) := by simp
  rw [Fin.contractNth, if_pos h1, Fin.init]

theorem tail_snoc' {G : Type} {n : ℕ} (g : Fin (n + 1) → G) (s : G) :
    (fun i : Fin (n + 1) => (Fin.snoc g s : Fin (n + 2) → G) i.succ) =
      Fin.snoc (fun i : Fin n => g i.succ) s := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

end OMA.S_mo_510247

theorem OMA.solution : type_of% @OMA.S_mo_510247.main := by
  intro G _ _ _ _ _ M _ _ _ _ n f hf hcoc
  set F : (Fin n → G) → G → M := fun y s => f (Fin.snoc y s) with hFdef
  have hFlc : IsLocallyConstant (fun p : (Fin n → G) × G => F p.1 p.2) :=
    hf.comp_continuous (Continuous.finSnoc continuous_fst continuous_snd)
  let Φ : ((Fin n → G) × G) × G → M := fun p => F p.1.1 (p.1.2 * p.2) - F p.1.1 p.1.2
  have hΦ : IsLocallyConstant Φ := by
    have c1 : Continuous (fun p : ((Fin n → G) × G) × G => (p.1.1, p.1.2 * p.2)) := by
      fun_prop
    exact (hFlc.comp_continuous c1).sub (hFlc.comp_continuous continuous_fst)
  have hWo : IsOpen (Φ ⁻¹' {0}) := hΦ.isOpen_fiber 0
  obtain ⟨u, v, -, hv, hu, h1v, huv⟩ := generalized_tube_lemma (isCompact_univ)
    (isCompact_singleton (x := (1 : G))) hWo (by
      rintro ⟨p, w⟩ ⟨-, hw⟩
      simp only [Set.mem_singleton_iff] at hw
      subst hw
      simp [Φ])
  let U : Subgroup G :=
    { carrier := {w | ∀ y s, F y (s * w) = F y s}
      mul_mem' := by
        intro a b ha hb y s
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [← mul_assoc, hb, ha]
      one_mem' := by
        intro y s
        rw [mul_one]
      inv_mem' := by
        intro a ha y s
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [← ha y (s * a⁻¹), inv_mul_cancel_right] }
  have hVU : v ⊆ (U : Set G) := by
    intro w hw y s
    have hm : ((y, s), w) ∈ Φ ⁻¹' {0} := huv ⟨hu (Set.mem_univ _), hw⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ, sub_eq_zero] at hm
    exact hm
  have hUo : IsOpen (U : Set G) :=
    Subgroup.isOpen_of_mem_nhds U (g := 1)
      (Filter.mem_of_superset (hv.mem_nhds (h1v rfl)) hVU)
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  let _ : Fintype (G ⧸ U) := Fintype.ofFinite _
  have hcoset : ∀ y s, F y (QuotientGroup.mk s : G ⧸ U).out = F y s := by
    intro y s
    have h := QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk s : G ⧸ U))
    have h' := U.inv_mem h
    rw [mul_inv_rev, inv_inv] at h'
    have := h' y s
    rwa [mul_inv_cancel_left] at this
  let Ψ : (Fin n → G) → M := fun y => ∑ q : G ⧸ U, F y q.out
  have hshift : ∀ y (a : G), ∑ q : G ⧸ U, F y (a * q.out) = Ψ y := by
    intro y a
    calc ∑ q : G ⧸ U, F y (a * q.out) = ∑ q : G ⧸ U, F y ((a • q).out) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← hcoset y (a * q.out)]
          congr 3
          conv_rhs => rw [← Quotient.out_eq q]
          rfl
      _ = Ψ y := Equiv.sum_comp (MulAction.toPerm a) (fun q : G ⧸ U => F y q.out)
  have hΨlc : ∀ t : G, IsLocallyConstant (fun y : Fin n → G => F y t) := fun t =>
    hf.comp_continuous (Continuous.finSnoc continuous_id continuous_const)
  set c : ℚ := (-1) ^ (n + 1) / (Fintype.card (G ⧸ U) : ℚ) with hc
  refine ⟨fun y => c • Ψ y, ?_, ?_⟩
  · have : IsLocallyConstant Ψ := by
      have e : Ψ = ∑ q : G ⧸ U, (fun y => F y q.out) := by
        funext y; simp [Ψ, Finset.sum_apply]
      rw [e]
      exact Finset.sum_induction _ IsLocallyConstant (fun a b ha hb => ha.add hb)
        (IsLocallyConstant.const 0) (fun (q : G ⧸ U) _ => hΨlc q.out)
    exact this.comp (fun m => c • m)
  · funext g
    have key : ∀ s, g 0 • F (fun i => g i.succ) s +
        ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) • F (Fin.contractNth (Fin.castSucc j) (· * ·) g) s +
        ((-1 : ℤ) ^ (n + 1)) • F (Fin.init g) (g (Fin.last n) * s) +
        ((-1 : ℤ) ^ (n + 2)) • f g = 0 := by
      intro s
      have := congrFun hcoc (Fin.snoc g s)
      simp only [OMA.S_mo_510247.dcoch, Pi.zero_apply] at this
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at this
      simp only [OMA.S_mo_510247.cN_A1, OMA.S_mo_510247.cN_A2, OMA.S_mo_510247.cN_A3,
        OMA.S_mo_510247.tail_snoc', Fin.val_castSucc, Fin.val_last] at this
      have h0 : (Fin.snoc g s : Fin (n + 2) → G) 0 = g 0 := by
        rw [show (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) from rfl, Fin.snoc_castSucc]
      rw [h0] at this
      rw [← this]
      simp only [hFdef]
      abel
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (G ⧸ U)))
      (fun (q : G ⧸ U) _ => key q.out)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum
    rw [Finset.sum_comm] at hsum
    simp only [← Finset.smul_sum, hshift] at hsum
    have hX : g 0 • Ψ (fun i => g i.succ) +
        ∑ j : Fin n, ((-1 : ℤ) ^ ((j : ℕ) + 1)) • Ψ (Fin.contractNth (Fin.castSucc j) (· * ·) g) +
        ((-1 : ℤ) ^ (n + 1)) • Ψ (Fin.init g) =
        -(Fintype.card (G ⧸ U) • ((-1 : ℤ) ^ (n + 2)) • f g) :=
      eq_neg_of_add_eq_zero_left hsum
    have hgc : ∀ (a : G) (m : M), a • (c • m) = c • (a • m) := fun a m =>
      map_rat_smul (DistribSMul.toAddMonoidHom M a) c m
    have hzc : ∀ (z : ℤ) (m : M), z • (c • m) = c • (z • m) := fun z m => smul_comm z c m
    simp only [OMA.S_mo_510247.dcoch]
    rw [Fin.sum_univ_castSucc, OMA.S_mo_510247.cN_A4]
    simp only [Fin.val_castSucc, Fin.val_last, hgc, hzc]
    rw [← Finset.smul_sum, ← smul_add, ← smul_add, ← add_assoc, hX]
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
      ← neg_smul]
    have hcard : (Fintype.card (G ⧸ U) : ℚ) ≠ 0 := by
      have : 0 < Fintype.card (G ⧸ U) := Fintype.card_pos
      exact_mod_cast this.ne'
    have hsc : -(c * (Fintype.card (G ⧸ U) : ℚ) * (((-1 : ℤ) ^ (n + 2) : ℤ) : ℚ)) = 1 := by
      rw [hc]
      push_cast
      field_simp
      have : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linear_combination this
    rw [hsc, one_smul]
