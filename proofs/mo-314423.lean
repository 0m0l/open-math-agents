import OMAStatements.S_mo_314423
import Mathlib

open OMA.S_mo_314423 Equiv Fin.NatCast

theorem W19d_rot_val {n : ℕ} (x : Fin (n + 1)) :
    (rot n x).1 = if x.1 = 0 then n else x.1 - 1 := by
  unfold rot; simp only [coe_fn_mk]; split_ifs <;> rfl

theorem W19d_rotsymm_val {n : ℕ} (x : Fin (n + 1)) :
    ((rot n).symm x).1 = if x.1 = n then 0 else x.1 + 1 := by
  unfold rot; simp only [coe_fn_symm_mk]; split_ifs <;> rfl

theorem W19d_ext_val {n : ℕ} (σ : Perm (Fin n)) (x : Fin (n + 1)) :
    (extendPerm σ x).1 = if h : x.1 = 0 then 0 else (σ ⟨x.1 - 1, by omega⟩).1 + 1 := by
  unfold extendPerm; simp only [coe_fn_mk]; split_ifs <;> rfl

theorem W19d_extsymm_val {n : ℕ} (σ : Perm (Fin n)) (x : Fin (n + 1)) :
    ((extendPerm σ).symm x).1 = if h : x.1 = 0 then 0 else (σ.symm ⟨x.1 - 1, by omega⟩).1 + 1 := by
  unfold extendPerm; simp only [coe_fn_symm_mk]; split_ifs <;> rfl

theorem W19d_ext_zero {n : ℕ} (σ : Perm (Fin n)) : extendPerm σ 0 = 0 := by
  apply Fin.ext; rw [W19d_ext_val]; simp

theorem W19d_ext_succ {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    extendPerm σ x.succ = (σ x).succ := by
  apply Fin.ext; rw [W19d_ext_val]; simp

theorem W19d_std_eq (n : ℕ) : stdCycle n = finRotate (n + 1) := by
  ext x
  rw [stdCycle, W19d_rotsymm_val, finRotate_apply]
  split_ifs with h
  · have : x = Fin.last n := Fin.ext h
    subst this; simp
  · rw [Fin.val_add_one_of_lt]
    exact lt_of_le_of_ne (Fin.le_last x) (fun h' => h (by rw [h']; rfl))

theorem W19d_std_pow (n k : ℕ) (x : Fin (n + 1)) : ((stdCycle n) ^ k) x = x + (k : Fin (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, W19d_std_eq, finRotate_apply]
    push_cast
    exact add_assoc _ _ _

theorem W19d_rot_pow (n : ℕ) : rot n ^ (n + 1) = 1 := by
  have h1 : rot n = (stdCycle n)⁻¹ := by rw [stdCycle]; rfl
  have h2 : stdCycle n ^ (n + 1) = 1 := by
    ext x; rw [W19d_std_pow]; simp
  rw [h1, inv_pow, h2, inv_one]

theorem W19d_ptc_pow {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) :
    ((permToCycle σ) ^ k) 0 = extendPerm σ (k : Fin (n + 1)) := by
  rw [permToCycle, conj_pow, Perm.mul_apply, Perm.mul_apply]
  have : (extendPerm σ)⁻¹ 0 = 0 := by
    rw [Perm.inv_eq_iff_eq, W19d_ext_zero]
  rw [this, W19d_std_pow, zero_add]

theorem W19d_part1a {n : ℕ} (σ : Perm (Fin n)) : IsFullCycle (permToCycle σ) := by
  intro y
  refine ⟨(extendPerm σ).symm y, ?_⟩
  rw [W19d_ptc_pow, Fin.cast_val_eq_self]
  simp

theorem W19d_ext_inj {n : ℕ} : Function.Injective (@extendPerm n) := by
  intro σ τ h
  ext x
  have := congrArg (fun p => p x.succ) h
  simp only [W19d_ext_succ] at this
  rw [Fin.succ_inj] at this
  rw [this]

theorem W19d_part1b (n : ℕ) : Function.Injective (@permToCycle n) := by
  intro σ τ h
  apply W19d_ext_inj
  ext x
  have := W19d_ptc_pow σ x.1
  rw [h, W19d_ptc_pow, Fin.cast_val_eq_self] at this
  rw [this]

theorem W19d_ext_mul {n : ℕ} (π σ : Perm (Fin n)) :
    extendPerm (π * σ) = extendPerm π * extendPerm σ := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp [W19d_ext_zero]
  · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx
    simp [W19d_ext_succ]

theorem W19d_part1d {n : ℕ} (π σ : Perm (Fin n)) :
    conjAct (extendPerm π) (permToCycle σ) = permToCycle (π * σ) := by
  simp only [conjAct, permToCycle, W19d_ext_mul, mul_inv_rev]
  group

theorem W19d_bounded {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) {x y : α}
    (h : f.SameCycle x y) : ∃ i < Fintype.card α, (f ^ i) x = y := by
  by_cases hx : x ∈ f.support
  · obtain ⟨i, hi, hfi⟩ := h.exists_pow_eq_of_mem_support hx
    exact ⟨i, lt_of_lt_of_le hi (Finset.card_le_univ _), hfi⟩
  · have hfx : f x = x := by simpa [Perm.mem_support] using hx
    have := h.eq_of_left hfx
    subst this
    exact ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩, rfl⟩

theorem W19d_full_iff {n : ℕ} (c : Perm (Fin (n + 1))) :
    IsFullCycle c ↔ ∀ y, c.SameCycle 0 y := by
  constructor
  · intro h y
    obtain ⟨k, hk⟩ := h y
    rw [← hk]
    exact (Perm.sameCycle_pow_right).mpr (Perm.SameCycle.refl _ _)
  · intro h y
    obtain ⟨i, hi, hfi⟩ := W19d_bounded c (h y)
    rw [Fintype.card_fin] at hi
    exact ⟨⟨i, hi⟩, hfi⟩

theorem W19d_part2a {n : ℕ} (π c : Perm (Fin (n + 1))) (hc : IsFullCycle c) :
    IsFullCycle (conjAct π c) := by
  rw [W19d_full_iff] at hc ⊢
  intro y
  unfold conjAct
  rw [Perm.sameCycle_conj]
  exact ((hc _).symm.trans (hc _))

theorem W19d_part1c {n : ℕ} (c : Perm (Fin (n + 1))) (hc : IsFullCycle c) :
    ∃ σ : Perm (Fin n), permToCycle σ = c := by
  let e : Fin (n + 1) → Fin (n + 1) := fun k => (c ^ k.1) 0
  have hsurj : Function.Surjective e := fun y => hc y
  have hinj : Function.Injective e := Finite.injective_iff_surjective.mpr hsurj
  let E : Perm (Fin (n + 1)) := Equiv.ofBijective e ⟨hinj, hsurj⟩
  have hE : ∀ k, E k = (c ^ k.1) 0 := fun k => rfl
  have hE0 : E 0 = 0 := by rw [hE]; simp
  have hEs0 : E.symm 0 = 0 := E.symm_apply_eq.mpr hE0.symm
  let σ : Perm (Fin n) :=
    { toFun := fun x => (E x.succ).pred
        (fun h => Fin.succ_ne_zero x (E.injective (h.trans hE0.symm)))
      invFun := fun y => (E.symm y.succ).pred
        (fun h => Fin.succ_ne_zero y (E.symm.injective (h.trans hEs0.symm)))
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  have hext : extendPerm σ = E := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x = 0
    · subst hx; rw [W19d_ext_zero, hE0]
    · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx
      rw [W19d_ext_succ]
      simp [σ]
  refine ⟨σ, ?_⟩
  have hper : (c ^ (n + 1)) 0 = 0 := by
    obtain ⟨j, hj⟩ := hsurj ((c ^ (n + 1)) 0)
    by_contra hne
    have hj0 : j.1 ≠ 0 := by
      intro h0
      apply hne; rw [← hj]; simp [e, h0]
    have h2 : (c ^ n) 0 = (c ^ (j.1 - 1)) 0 := by
      apply c.injective
      rw [← Perm.mul_apply, ← pow_succ', ← Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel (by omega)]
      exact hj.symm
    have h3 := @hinj (Fin.last n) ⟨j.1 - 1, by omega⟩ h2
    have h4 := congrArg Fin.val h3
    simp at h4
    omega
  have hcomm : E * stdCycle n = c * E := by
    refine Equiv.ext fun k => ?_
    rw [Perm.mul_apply, Perm.mul_apply, W19d_std_eq, finRotate_apply, hE, hE, ← Perm.mul_apply,
      ← pow_succ']
    by_cases hk : k.1 = n
    · have : k + 1 = 0 := by
        have : k = Fin.last n := Fin.ext hk
        rw [this, Fin.last_add_one]
      rw [this, hk, hper]; simp
    · rw [Fin.val_add_one_of_lt]
      exact lt_of_le_of_ne (Fin.le_last k) (fun h' => hk (by rw [h']; rfl))
  rw [permToCycle, hext, hcomm, mul_inv_cancel_right]

theorem W19d_ef_zero {n : ℕ} (f : Fin (n + 1) → ℤ) : extFrame f 0 = 0 := by simp [extFrame]

theorem W19d_ef_pos {n : ℕ} (f : Fin (n + 1) → ℤ) (x : Fin (n + 2)) (t : ℕ) (ht : t + 1 = x.1) :
    extFrame f x = f ⟨t, by omega⟩ := by
  unfold extFrame
  rw [dif_neg (by omega)]
  congr 1; ext; simp; omega

theorem W19d_ef_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (x : Fin (n + 1)) : extFrame f x.succ = f x :=
  W19d_ef_pos f x.succ x.1 (by simp)

theorem W19d_rotsymm_zero (n : ℕ) : (rot (n + 1)).symm 0 = 1 := by
  apply Fin.ext; rw [W19d_rotsymm_val]; simp

theorem W19d_rotsymm_succ_last {n : ℕ} (j : Fin (n + 1)) (h : j.1 = n) :
    (rot (n + 1)).symm j.succ = 0 := by
  apply Fin.ext; rw [W19d_rotsymm_val]; simp [h]

theorem W19d_rotsymm_succ_lt {n : ℕ} (j : Fin (n + 1)) (h : j.1 < n) :
    ((rot (n + 1)).symm j.succ).1 = j.1 + 2 := by
  rw [W19d_rotsymm_val]; simp; omega

theorem W19d_fa_rot_last {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (h : j.1 = n) :
    frameAct (rot (n + 1)) f j = - f 0 := by
  unfold frameAct
  rw [W19d_rotsymm_succ_last j h, W19d_rotsymm_zero, W19d_ef_zero, W19d_ef_pos f 1 0 (by simp)]
  simp

theorem W19d_fa_rot_lt {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (t : ℕ)
    (ht : t = j.1 + 1) (h : j.1 < n) :
    frameAct (rot (n + 1)) f j = f ⟨t, by omega⟩ - f 0 := by
  unfold frameAct
  rw [W19d_rotsymm_zero, W19d_ef_pos f 1 0 (by simp),
    W19d_ef_pos f _ t (by rw [W19d_rotsymm_succ_lt j h]; omega)]
  rfl

theorem W19d_ses_lo {n m : ℕ} (i : Fin (n + 1)) (z : Fin (n + m + 2)) (h : z.1 ≤ i.1) :
    (spliceEquiv n m i).symm z = Sum.inl ⟨⟨z.1, by omega⟩, by
      intro heq; have := congrArg Fin.val heq; simp at this; omega⟩ := by
  unfold spliceEquiv; simp only [Equiv.coe_fn_symm_mk]; rw [dif_pos h]

theorem W19d_ses_mid {n m : ℕ} (i : Fin (n + 1)) (z : Fin (n + m + 2)) (h1 : ¬ z.1 ≤ i.1)
    (h2 : z.1 ≤ i.1 + m + 1) :
    (spliceEquiv n m i).symm z = Sum.inr ⟨⟨z.1 - i.1, by omega⟩, by
      intro heq; have := congrArg Fin.val heq; simp at this; omega⟩ := by
  unfold spliceEquiv; simp only [Equiv.coe_fn_symm_mk]; rw [dif_neg h1, dif_pos h2]

theorem W19d_ses_hi {n m : ℕ} (i : Fin (n + 1)) (z : Fin (n + m + 2)) (h1 : ¬ z.1 ≤ i.1)
    (h2 : ¬ z.1 ≤ i.1 + m + 1) :
    (spliceEquiv n m i).symm z = Sum.inl ⟨⟨z.1 - m, by omega⟩, by
      intro heq; have := congrArg Fin.val heq; simp at this; omega⟩ := by
  unfold spliceEquiv; simp only [Equiv.coe_fn_symm_mk]; rw [dif_neg h1, dif_neg h2]

theorem W19d_fc_lo {n m : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (i : Fin (n + 1))
    (k : Fin (n + m + 1)) (t : ℕ) (ht : t = k.1) (h : k.1 + 1 ≤ i.1) :
    frameComp f g i k = f ⟨t, by omega⟩ := by
  unfold frameComp
  rw [W19d_ses_lo i k.succ (by simp; omega)]
  exact W19d_ef_pos f _ t (by simp; omega)

theorem W19d_fc_mid {n m : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (i : Fin (n + 1))
    (k : Fin (n + m + 1)) (t : ℕ) (ht : t = k.1 - i.1) (h1 : i.1 ≤ k.1) (h2 : k.1 ≤ i.1 + m) :
    frameComp f g i k = f i + g ⟨t, by omega⟩ := by
  unfold frameComp
  rw [W19d_ses_mid i k.succ (by simp; omega) (by simp; omega)]
  show f i + extFrame g _ = _
  rw [W19d_ef_pos g _ t (by simp; omega)]

theorem W19d_fc_hi {n m : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (i : Fin (n + 1))
    (k : Fin (n + m + 1)) (t : ℕ) (ht : t = k.1 - m) (h : i.1 + m < k.1) :
    frameComp f g i k = f ⟨t, by omega⟩ := by
  unfold frameComp
  rw [W19d_ses_hi i k.succ (by simp; omega) (by simp; omega)]
  exact W19d_ef_pos f _ t (by simp; omega)

theorem W19d_ef_fa {n : ℕ} (π : Perm (Fin (n + 2))) (f : Fin (n + 1) → ℤ) (x : Fin (n + 2)) :
    extFrame (frameAct π f) x = extFrame f (π.symm x) - extFrame f (π.symm 0) := by
  by_cases hx : x = 0
  · subst hx; rw [W19d_ef_zero]; ring
  · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx
    rw [W19d_ef_succ]; rfl

theorem W19d_part4a {n : ℕ} (π₁ π₂ : Perm (Fin (n + 2))) (f : Fin (n + 1) → ℤ) :
    frameAct 1 f = f ∧ frameAct (π₁ * π₂) f = frameAct π₁ (frameAct π₂ f) := by
  constructor
  · funext j
    unfold frameAct
    rw [Perm.one_symm, Perm.one_apply, Perm.one_apply, W19d_ef_succ, W19d_ef_zero, sub_zero]
  · funext j
    have hdef : ∀ (π : Perm (Fin (n + 2))) (F : Fin (n + 1) → ℤ) (j : Fin (n + 1)),
        frameAct π F j = extFrame F (π.symm j.succ) - extFrame F (π.symm 0) := fun _ _ _ => rfl
    rw [hdef, hdef, W19d_ef_fa, W19d_ef_fa, Perm.mul_def, Equiv.symm_trans_apply,
      Equiv.symm_trans_apply]
    ring

theorem W19d_part4b {n : ℕ} (π : Perm (Fin (n + 1))) (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    frameAct (extendPerm π) f j = f (π.symm j) := by
  unfold frameAct
  have h1 : (extendPerm π).symm j.succ = (π.symm j).succ :=
    (extendPerm π).symm_apply_eq.mpr (by rw [W19d_ext_succ, Equiv.apply_symm_apply])
  have h2 : (extendPerm π).symm 0 = 0 := (extendPerm π).symm_apply_eq.mpr (W19d_ext_zero π).symm
  rw [h1, h2, W19d_ef_succ, W19d_ef_zero, sub_zero]

theorem W19d_part4c {n : ℕ} (f : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    frameComp f (fun _ : Fin 1 => (0 : ℤ)) i = f := by
  funext j
  rcases lt_or_ge (j.1 + 1) (i.1 + 1) with h | h
  · rw [W19d_fc_lo (m := 0) f _ i j j.1 rfl (by omega)]
  · rcases le_or_gt j.1 i.1 with h' | h'
    · rw [W19d_fc_mid (m := 0) f _ i j (j.1 - i.1) rfl (by omega) (by omega)]
      have : j = i := Fin.ext (by omega)
      rw [this]; simp
    · rw [W19d_fc_hi (m := 0) f _ i j (j.1 - 0) rfl (by omega)]
      rfl

theorem W19d_part4d {m : ℕ} (g : Fin (m + 1) → ℤ) (j : Fin (m + 1)) :
    frameComp (fun _ : Fin 1 => (0 : ℤ)) g 0 (j.cast (by omega)) = g j := by
  rw [W19d_fc_mid _ g 0 _ j.1 (by simp) (by simp) (by simp; omega)]
  simp

theorem W19d_part4e {n m : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ) (j : Fin (n + m + 1)) :
    frameAct (rot (n + m + 1)) (frameComp f g 0) j =
      frameComp (frameAct (rot (m + 1)) g) (frameAct (rot (n + 1)) f)
        (Fin.last m) (j.cast (by omega)) := by
  have hF0 : frameComp f g 0 0 = f 0 + g 0 := W19d_fc_mid f g 0 0 0 (by simp) (by simp) (by simp)
  rcases lt_or_ge j.1 m with h | h
  · rw [W19d_fa_rot_lt _ j (j.1 + 1) rfl (by omega), hF0,
      W19d_fc_mid f g 0 _ (j.1 + 1) (by simp) (by simp) (by simp; omega),
      W19d_fc_lo _ _ _ _ j.1 (by simp) (by simp; omega),
      W19d_fa_rot_lt g _ (j.1 + 1) (by simp) (by simp; omega)]
    ring
  · rcases lt_or_ge j.1 (n + m) with h' | h'
    · rw [W19d_fa_rot_lt _ j (j.1 + 1) rfl (by omega), hF0,
        W19d_fc_hi f g 0 _ (j.1 - m + 1) (by simp; omega) (by simp; omega),
        W19d_fc_mid _ _ _ _ (j.1 - m) (by simp) (by simp; omega) (by simp; omega),
        W19d_fa_rot_last g _ (by simp),
        W19d_fa_rot_lt f _ (j.1 - m + 1) (by simp) (by simp; omega)]
      ring
    · rw [W19d_fa_rot_last _ j (by omega), hF0,
        W19d_fc_mid _ _ _ _ (j.1 - m) (by simp) (by simp; omega) (by simp; omega),
        W19d_fa_rot_last g _ (by simp),
        W19d_fa_rot_last f _ (by simp; omega)]
      ring

theorem W19d_part4f {n m : ℕ} (f : Fin (n + 2) → ℤ) (g : Fin (m + 1) → ℤ) (j : Fin (n + 1))
    (k : Fin ((n + 1) + m + 1)) :
    frameAct (rot ((n + 1) + m + 1)) (frameComp f g j.succ) k =
      frameComp (frameAct (rot (n + 2)) f) g j.castSucc k := by
  have hF0 : frameComp f g j.succ 0 = f 0 :=
    W19d_fc_lo f g j.succ 0 0 (by simp) (by simp)
  rcases lt_or_ge k.1 j.1 with h | h
  · rw [W19d_fa_rot_lt _ k (k.1 + 1) rfl (by omega), hF0,
      W19d_fc_lo f g _ _ (k.1 + 1) (by simp) (by simp; omega),
      W19d_fc_lo _ g _ k k.1 rfl (by simp; omega),
      W19d_fa_rot_lt f _ (k.1 + 1) (by simp) (by simp; omega)]
  · rcases le_or_gt k.1 (j.1 + m) with h' | h'
    · rw [W19d_fa_rot_lt _ k (k.1 + 1) rfl (by omega), hF0,
        W19d_fc_mid f g _ _ (k.1 - j.1) (by simp) (by simp; omega) (by simp; omega),
        W19d_fc_mid _ g _ k (k.1 - j.1) (by simp) (by simp; omega) (by simp; omega),
        W19d_fa_rot_lt f _ (j.1 + 1) (by simp) (by simp; omega)]
      rw [show f j.succ = f ⟨j.1 + 1, by omega⟩ from congrArg f (Fin.ext (by simp))]
      ring
    · rcases lt_or_ge k.1 (n + 1 + m) with h'' | h''
      · rw [W19d_fa_rot_lt _ k (k.1 + 1) rfl (by omega), hF0,
          W19d_fc_hi f g _ _ (k.1 - m + 1) (by simp; omega) (by simp; omega),
          W19d_fc_hi _ g _ k (k.1 - m) rfl (by simp; omega),
          W19d_fa_rot_lt f _ (k.1 - m + 1) (by simp) (by simp; omega)]
      · rw [W19d_fa_rot_last _ k (by omega), hF0,
          W19d_fc_hi _ g _ k (k.1 - m) rfl (by simp; omega),
          W19d_fa_rot_last f _ (by simp; omega)]

theorem W19d_minpow {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (a b : α)
    (h : f.SameCycle a b) :
    ∃ k, 0 < k ∧ (f ^ k) a = b ∧ ∀ j, 0 < j → j < k → (f ^ j) a ≠ a := by
  classical
  have hex : ∃ k, 0 < k ∧ (f ^ k) a = b := by
    obtain ⟨k, hk, -, hk'⟩ := h.exists_pow_eq f
    exact ⟨k, hk, hk'⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hjk hfj
  apply Nat.find_min hex (m := Nat.find hex - j) (by omega)
  refine ⟨by omega, ?_⟩
  have h2 := (Nat.find_spec hex).2
  calc (f ^ (Nat.find hex - j)) a = (f ^ (Nat.find hex - j)) ((f ^ j) a) := by rw [hfj]
    _ = (f ^ (Nat.find hex)) a := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjk.le]
    _ = b := h2

theorem W19d_chain1 {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) :
    ∀ k : ℕ, ∀ (hk : ∀ j, 0 < j → j ≤ k + 1 → (c₁ ^ j) i.succ ≠ i.succ),
      (splicePerm c₁ c₂ i h₁ h₂).SameCycle (Sum.inl ⟨c₁ i.succ, h₁⟩)
        (Sum.inl ⟨(c₁ ^ (k + 1)) i.succ, hk (k + 1) (by omega) le_rfl⟩) := by
  intro k
  induction k with
  | zero => intro hk; simp only [zero_add, pow_one]; exact Perm.SameCycle.refl _ _
  | succ k ih =>
    intro hk
    have h1 := ih (fun j hj1 hj2 => hk j hj1 (by omega))
    refine h1.trans ?_
    have e1 : c₁ ((c₁ ^ (k + 1)) i.succ) = (c₁ ^ (k + 1 + 1)) i.succ := by
      rw [← Perm.mul_apply, ← pow_succ']
    have hsp : splicePerm c₁ c₂ i h₁ h₂
        (Sum.inl ⟨(c₁ ^ (k + 1)) i.succ, hk (k + 1) (by omega) (by omega)⟩) =
        Sum.inl ⟨(c₁ ^ (k + 1 + 1)) i.succ, hk (k + 1 + 1) (by omega) le_rfl⟩ := by
      show (if h : c₁ ((c₁ ^ (k + 1)) i.succ) = i.succ then _ else _) = _
      rw [dif_neg (by rw [e1]; exact hk (k + 1 + 1) (by omega) le_rfl)]
      exact congrArg Sum.inl (Subtype.ext e1)
    rw [← hsp]
    exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)

theorem W19d_chain2 {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) :
    ∀ k : ℕ, ∀ (hk : ∀ j, 0 < j → j ≤ k + 1 → (c₂ ^ j) 0 ≠ 0),
      (splicePerm c₁ c₂ i h₁ h₂).SameCycle (Sum.inr ⟨c₂ 0, h₂⟩)
        (Sum.inr ⟨(c₂ ^ (k + 1)) 0, hk (k + 1) (by omega) le_rfl⟩) := by
  intro k
  induction k with
  | zero => intro hk; simp only [zero_add, pow_one]; exact Perm.SameCycle.refl _ _
  | succ k ih =>
    intro hk
    have h1 := ih (fun j hj1 hj2 => hk j hj1 (by omega))
    refine h1.trans ?_
    have e1 : c₂ ((c₂ ^ (k + 1)) 0) = (c₂ ^ (k + 1 + 1)) 0 := by
      rw [← Perm.mul_apply, ← pow_succ']
    have hsp : splicePerm c₁ c₂ i h₁ h₂
        (Sum.inr ⟨(c₂ ^ (k + 1)) 0, hk (k + 1) (by omega) (by omega)⟩) =
        Sum.inr ⟨(c₂ ^ (k + 1 + 1)) 0, hk (k + 1 + 1) (by omega) le_rfl⟩ := by
      show (if h : c₂ ((c₂ ^ (k + 1)) 0) = 0 then _ else _) = _
      rw [dif_neg (by rw [e1]; exact hk (k + 1 + 1) (by omega) le_rfl)]
      exact congrArg Sum.inr (Subtype.ext e1)
    rw [← hsp]
    exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)

theorem W19d_sp_all {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (hc₁ : IsFullCycle c₁)
    (hc₂ : IsFullCycle c₂) :
    ∀ s, (splicePerm c₁ c₂ i h₁ h₂).SameCycle (Sum.inl ⟨c₁ i.succ, h₁⟩) s := by
  rw [W19d_full_iff] at hc₁ hc₂
  have hc₁' : ∀ x, c₁.SameCycle i.succ x := fun x => (hc₁ i.succ).symm.trans (hc₁ x)
  have hinl : ∀ x (hx : x ≠ i.succ), (splicePerm c₁ c₂ i h₁ h₂).SameCycle
      (Sum.inl ⟨c₁ i.succ, h₁⟩) (Sum.inl ⟨x, hx⟩) := by
    intro x hx
    obtain ⟨k, hk0, hkx, hkmin⟩ := W19d_minpow c₁ i.succ x (hc₁' x)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hall : ∀ j, 0 < j → j ≤ k' + 1 → (c₁ ^ j) i.succ ≠ i.succ := by
      intro j hj1 hj2
      rcases lt_or_eq_of_le hj2 with hlt | heq
      · exact hkmin j hj1 hlt
      · rw [heq, hkx]; exact hx
    have h3 := W19d_chain1 c₁ c₂ i h₁ h₂ k' hall
    have h4 : (Sum.inl ⟨x, hx⟩ : {x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0}) =
        Sum.inl ⟨(c₁ ^ (k' + 1)) i.succ, hall (k' + 1) (by omega) le_rfl⟩ :=
      congrArg Sum.inl (Subtype.ext hkx.symm)
    rw [h4]; exact h3
  have hconn : (splicePerm c₁ c₂ i h₁ h₂).SameCycle (Sum.inl ⟨c₁ i.succ, h₁⟩)
      (Sum.inr ⟨c₂ 0, h₂⟩) := by
    obtain ⟨L, hL0, hLx, hLmin⟩ := W19d_minpow c₁ i.succ i.succ (Perm.SameCycle.refl _ _)
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      subst hL1; simp at hLx; exact h₁ hLx
    obtain ⟨k', rfl⟩ : ∃ k', L = k' + 2 := ⟨L - 2, by omega⟩
    have hall : ∀ j, 0 < j → j ≤ k' + 1 → (c₁ ^ j) i.succ ≠ i.succ :=
      fun j hj1 hj2 => hLmin j hj1 (by omega)
    have h3 := W19d_chain1 c₁ c₂ i h₁ h₂ k' hall
    refine h3.trans ?_
    have hsp : splicePerm c₁ c₂ i h₁ h₂
        (Sum.inl ⟨(c₁ ^ (k' + 1)) i.succ, hall (k' + 1) (by omega) le_rfl⟩) =
        Sum.inr ⟨c₂ 0, h₂⟩ := by
      show (if h : c₁ ((c₁ ^ (k' + 1)) i.succ) = i.succ then _ else _) = _
      rw [dif_pos (by rw [← Perm.mul_apply, ← pow_succ']; exact hLx)]
    rw [← hsp]
    exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
  have hinr : ∀ y (hy : y ≠ 0), (splicePerm c₁ c₂ i h₁ h₂).SameCycle
      (Sum.inr ⟨c₂ 0, h₂⟩) (Sum.inr ⟨y, hy⟩) := by
    intro y hy
    obtain ⟨k, hk0, hkx, hkmin⟩ := W19d_minpow c₂ 0 y (hc₂ y)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hall : ∀ j, 0 < j → j ≤ k' + 1 → (c₂ ^ j) 0 ≠ 0 := by
      intro j hj1 hj2
      rcases lt_or_eq_of_le hj2 with hlt | heq
      · exact hkmin j hj1 hlt
      · rw [heq, hkx]; exact hy
    have h3 := W19d_chain2 c₁ c₂ i h₁ h₂ k' hall
    have h4 : (Sum.inr ⟨y, hy⟩ : {x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0}) =
        Sum.inr ⟨(c₂ ^ (k' + 1)) 0, hall (k' + 1) (by omega) le_rfl⟩ :=
      congrArg Sum.inr (Subtype.ext hkx.symm)
    rw [h4]; exact h3
  intro s
  rcases s with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact hinl x hx
  · exact hconn.trans (hinr y hy)

theorem W19d_cc_pow {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (k : ℕ) (z : Fin (n + m + 2)) :
    ((cycleComp c₁ c₂ i h₁ h₂) ^ k) z =
      spliceEquiv n m i (((splicePerm c₁ c₂ i h₁ h₂) ^ k) ((spliceEquiv n m i).symm z)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    simp [cycleComp]

theorem W19d_part3a {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (hc₁ : IsFullCycle c₁)
    (hc₂ : IsFullCycle c₂) : IsFullCycle (cycleComp c₁ c₂ i h₁ h₂) := by
  intro y
  have hs := W19d_sp_all c₁ c₂ i h₁ h₂ hc₁ hc₂
  have h := (hs ((spliceEquiv n m i).symm 0)).symm.trans (hs ((spliceEquiv n m i).symm y))
  obtain ⟨k, hk, hfk⟩ := W19d_bounded _ h
  have hcard : Fintype.card ({x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0}) =
      n + m + 2 := by
    rw [Fintype.card_congr (spliceEquiv n m i), Fintype.card_fin]
  refine ⟨⟨k, by omega⟩, ?_⟩
  rw [W19d_cc_pow, hfk, Equiv.apply_symm_apply]

theorem W19d_se_inl_val {n m : ℕ} (i : Fin (n + 1)) (x : {x : Fin (n + 2) // x ≠ i.succ}) :
    (spliceEquiv n m i (Sum.inl x)).1 = if x.1.1 ≤ i.1 then x.1.1 else x.1.1 + m := by
  show (if h : x.1.1 ≤ i.1 then (⟨x.1.1, _⟩ : Fin (n + m + 2)) else ⟨x.1.1 + m, _⟩).1 = _
  split_ifs <;> rfl

theorem W19d_se_inr_val {n m : ℕ} (i : Fin (n + 1)) (y : {y : Fin (m + 2) // y ≠ 0}) :
    (spliceEquiv n m i (Sum.inr y)).1 = i.1 + y.1.1 := rfl

theorem W19d_sesp_inl {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0)
    (x : {x : Fin (n + 2) // x ≠ i.succ}) :
    (spliceEquiv n m i (splicePerm c₁ c₂ i h₁ h₂ (Sum.inl x))).1 =
      if (c₁ x.1).1 = i.1 + 1 then i.1 + (c₂ 0).1
      else if (c₁ x.1).1 ≤ i.1 then (c₁ x.1).1 else (c₁ x.1).1 + m := by
  have hiff : (c₁ x.1 = i.succ) ↔ (c₁ x.1).1 = i.1 + 1 := by rw [Fin.ext_iff]; simp
  show (spliceEquiv n m i (if h : c₁ x.1 = i.succ then _ else _)).1 = _
  by_cases h : c₁ x.1 = i.succ
  · rw [dif_pos h, if_pos (hiff.mp h)]; rfl
  · rw [dif_neg h, if_neg (fun h' => h (hiff.mpr h')), W19d_se_inl_val]

theorem W19d_sesp_inr {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0)
    (y : {y : Fin (m + 2) // y ≠ 0}) :
    (spliceEquiv n m i (splicePerm c₁ c₂ i h₁ h₂ (Sum.inr y))).1 =
      if (c₂ y.1).1 = 0 then (if (c₁ i.succ).1 ≤ i.1 then (c₁ i.succ).1 else (c₁ i.succ).1 + m)
      else i.1 + (c₂ y.1).1 := by
  have hiff : (c₂ y.1 = 0) ↔ (c₂ y.1).1 = 0 := by rw [Fin.ext_iff]; simp
  show (spliceEquiv n m i (if h : c₂ y.1 = 0 then _ else _)).1 = _
  by_cases h : c₂ y.1 = 0
  · rw [dif_pos h, if_pos (hiff.mp h), W19d_se_inl_val]
  · rw [dif_neg h, if_neg (fun h' => h (hiff.mpr h'))]; rfl

theorem W19d_cc_lo {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (z : Fin (n + m + 2))
    (t : ℕ) (ht : t = z.1) (h : z.1 ≤ i.1) :
    (cycleComp c₁ c₂ i h₁ h₂ z).1 =
      if (c₁ ⟨t, by omega⟩).1 = i.1 + 1 then i.1 + (c₂ 0).1
      else if (c₁ ⟨t, by omega⟩).1 ≤ i.1 then (c₁ ⟨t, by omega⟩).1
      else (c₁ ⟨t, by omega⟩).1 + m := by
  subst ht
  simp only [cycleComp, Equiv.trans_apply]
  rw [W19d_ses_lo i z h, W19d_sesp_inl]

theorem W19d_cc_mid {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (z : Fin (n + m + 2))
    (t : ℕ) (ht : t = z.1 - i.1) (h1 : ¬ z.1 ≤ i.1) (h2 : z.1 ≤ i.1 + m + 1) :
    (cycleComp c₁ c₂ i h₁ h₂ z).1 =
      if (c₂ ⟨t, by omega⟩).1 = 0 then
        (if (c₁ i.succ).1 ≤ i.1 then (c₁ i.succ).1 else (c₁ i.succ).1 + m)
      else i.1 + (c₂ ⟨t, by omega⟩).1 := by
  subst ht
  simp only [cycleComp, Equiv.trans_apply]
  rw [W19d_ses_mid i z h1 h2, W19d_sesp_inr]

theorem W19d_cc_hi {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (z : Fin (n + m + 2))
    (t : ℕ) (ht : t = z.1 - m) (h1 : ¬ z.1 ≤ i.1) (h2 : ¬ z.1 ≤ i.1 + m + 1) :
    (cycleComp c₁ c₂ i h₁ h₂ z).1 =
      if (c₁ ⟨t, by omega⟩).1 = i.1 + 1 then i.1 + (c₂ 0).1
      else if (c₁ ⟨t, by omega⟩).1 ≤ i.1 then (c₁ ⟨t, by omega⟩).1
      else (c₁ ⟨t, by omega⟩).1 + m := by
  subst ht
  simp only [cycleComp, Equiv.trans_apply]
  rw [W19d_ses_hi i z h1 h2, W19d_sesp_inl]

theorem W19d_conj_rot_val {N : ℕ} (c : Perm (Fin (N + 1))) (x : Fin (N + 1)) (t : ℕ)
    (ht : t = if x.1 = N then 0 else x.1 + 1) :
    (conjAct (rot N) c x).1 =
      if (c ⟨t, by subst ht; split_ifs <;> omega⟩).1 = 0 then N
      else (c ⟨t, by subst ht; split_ifs <;> omega⟩).1 - 1 := by
  have hx : (rot N)⁻¹ x = ⟨t, by subst ht; split_ifs <;> omega⟩ := by
    apply Fin.ext
    rw [Perm.inv_def, W19d_rotsymm_val]; exact ht.symm
  simp only [conjAct, Perm.mul_apply, hx]
  rw [W19d_rot_val]

theorem W19d_part3b {n : ℕ} (c : Perm (Fin (n + 2))) (i : Fin (n + 1))
    (h₁ : c i.succ ≠ i.succ) (h₂ : stdCycle 1 0 ≠ 0) :
    cycleComp c (stdCycle 1) i h₁ h₂ = c := by
  refine Equiv.ext fun z => Fin.ext ?_
  have hs0 : (stdCycle 1 0).1 = 1 := by
    show ((rot 1).symm 0).1 = 1; rw [W19d_rotsymm_val]; simp
  have hs1 : (stdCycle 1 ⟨1, by omega⟩).1 = 0 := by
    show ((rot 1).symm _).1 = 0; rw [W19d_rotsymm_val]; simp
  rcases le_or_gt z.1 i.1 with h | h
  · rw [W19d_cc_lo (m := 0) _ _ i _ _ z z.1 rfl h, hs0]
    have hz : c ⟨z.1, by omega⟩ = c z := rfl
    rw [hz]
    have := (c z).2
    split_ifs <;> omega
  · rcases le_or_gt z.1 (i.1 + 0 + 1) with h' | h'
    · rw [W19d_cc_mid (m := 0) _ _ i _ _ z 1 (by omega) (by omega) h', hs1]
      have hz : z = i.succ := Fin.ext (by simp; omega)
      rw [hz]
      simp
    · rw [W19d_cc_hi (m := 0) _ _ i _ _ z z.1 (by omega) (by omega) (by omega), hs0]
      have hz : c ⟨z.1, by omega⟩ = c z := rfl
      rw [hz]
      have := (c z).2
      split_ifs <;> omega

theorem W19d_part3c {m : ℕ} (c : Perm (Fin (m + 2)))
    (h₁ : stdCycle 1 (0 : Fin 1).succ ≠ (0 : Fin 1).succ) (h₂ : c 0 ≠ 0) (z : Fin (m + 2)) :
    (cycleComp (stdCycle 1) c 0 h₁ h₂ (z.cast (by omega))).1 = (c z).1 := by
  have hs0 : (stdCycle 1 ⟨0, by omega⟩).1 = 1 := by
    show ((rot 1).symm _).1 = 1; rw [W19d_rotsymm_val]; simp
  have hs1 : (stdCycle 1 (0 : Fin 1).succ).1 = 0 := by
    show ((rot 1).symm _).1 = 0; rw [W19d_rotsymm_val]; simp
  have hzv : (z.cast (by omega) : Fin (0 + m + 2)).1 = z.1 := rfl
  rcases Nat.eq_zero_or_pos z.1 with h | h
  · rw [W19d_cc_lo (n := 0) _ _ 0 _ _ (z.cast (by omega)) z.1 hzv (by rw [hzv, Fin.val_zero]; omega)]
    have hz : z = 0 := Fin.ext h
    subst hz
    simp only [h, hs0]
    simp
  · rw [W19d_cc_mid (n := 0) _ _ 0 _ _ (z.cast (by omega)) z.1 (by rw [hzv, Fin.val_zero]; omega)
      (by rw [hzv, Fin.val_zero]; omega) (by rw [hzv, Fin.val_zero]; omega), hs1]
    have hz : c ⟨z.1, by omega⟩ = c z := rfl
    rw [hz]
    split_ifs <;> simp_all

theorem W19d_ite_cases {c : Prop} [Decidable c] {X a b : ℕ} (h : X = if c then a else b) :
    (c ∧ X = a) ∨ (¬ c ∧ X = b) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by rw [h, if_pos hc]⟩
  · exact Or.inr ⟨hc, by rw [h, if_neg hc]⟩

set_option maxHeartbeats 4000000 in
theorem W19d_part3d {n m : ℕ} (c₁ : Perm (Fin (n + 2))) (c₂ : Perm (Fin (m + 2)))
    (h₁ : c₁ (0 : Fin (n + 1)).succ ≠ (0 : Fin (n + 1)).succ) (h₂ : c₂ 0 ≠ 0)
    (h₁' : conjAct (rot (m + 1)) c₂ (Fin.last m).succ ≠ (Fin.last m).succ)
    (h₂' : conjAct (rot (n + 1)) c₁ 0 ≠ 0) (z : Fin (n + m + 2)) :
    (conjAct (rot (n + m + 1)) (cycleComp c₁ c₂ 0 h₁ h₂) z).1 =
      (cycleComp (conjAct (rot (m + 1)) c₂) (conjAct (rot (n + 1)) c₁)
        (Fin.last m) h₁' h₂' (z.cast (by omega))).1 := by
  have q1 : (c₁ (0 : Fin (n + 1)).succ).1 = (c₁ ⟨1, by omega⟩).1 :=
    congrArg (fun x => (c₁ x).1) (Fin.ext (by simp))
  have q2 : (c₂ 0).1 = (c₂ ⟨0, by omega⟩).1 := congrArg (fun x => (c₂ x).1) (Fin.ext (by simp))
  have hv1 : (c₁ (0 : Fin (n + 1)).succ).1 ≠ 1 := by
    intro h; exact h₁ (Fin.ext (by rw [h]; simp))
  have hv2 : (c₂ 0).1 ≠ 0 := by
    intro h; exact h₂ (Fin.ext (by rw [h]; simp))
  have f0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
  have fl : ((Fin.last m) : ℕ) = m := rfl
  have fls : (((Fin.last m).succ : Fin (m + 2)) : ℕ) = m + 1 := rfl
  have hzv : (z.cast (by omega) : Fin (m + n + 2)).1 = z.1 := rfl
  have b10 := (c₁ ⟨0, by omega⟩).2
  have b11 := (c₁ ⟨1, by omega⟩).2
  have b20 := (c₂ ⟨0, by omega⟩).2
  have hC10 := W19d_conj_rot_val c₁ 0 1 (by simp)
  have hC2l := W19d_conj_rot_val c₂ (Fin.last m).succ 0 (by simp)
  rcases lt_or_ge z.1 m with hz | hz
  · -- z < m
    rw [W19d_conj_rot_val _ z (z.1 + 1) (by rw [if_neg (by omega)]),
      W19d_cc_lo _ _ (Fin.last m) h₁' h₂' (z.cast (by omega)) z.1 hzv (by simp; omega)]
    have hu := W19d_cc_mid c₁ c₂ 0 h₁ h₂ ⟨z.1 + 1, by omega⟩ (z.1 + 1) (by simp) (by simp)
        (by simp; omega)
    have hw := W19d_conj_rot_val c₂ ⟨z.1, by omega⟩ (z.1 + 1) (by simp; omega)
    have b2z := (c₂ ⟨z.1 + 1, by omega⟩).2
    generalize (cycleComp c₁ c₂ 0 h₁ h₂ ⟨z.1 + 1, by omega⟩).1 = U at hu ⊢
    generalize ((conjAct (rot (m + 1)) c₂) ⟨z.1, by omega⟩).1 = W at hw ⊢
    generalize ((conjAct (rot (n + 1)) c₁) 0).1 = C10 at hC10 ⊢
    generalize ((conjAct (rot (m + 1)) c₂) (Fin.last m).succ).1 = C2l at hC2l ⊢
    rcases W19d_ite_cases hC10 with ⟨_, hC10⟩ | ⟨_, hC10⟩ <;>
      rcases W19d_ite_cases hC2l with ⟨_, hC2l⟩ | ⟨_, hC2l⟩ <;>
      rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
      rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
      (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
      split_ifs <;> omega
  · rcases lt_or_ge z.1 (n + m + 1) with hz' | hz'
    · rcases eq_or_lt_of_le hz with hzm | hzm
      · -- z = m
        rw [W19d_conj_rot_val _ z (z.1 + 1) (by rw [if_neg (by omega)]),
          W19d_cc_lo _ _ (Fin.last m) h₁' h₂' (z.cast (by omega)) z.1 hzv (by simp; omega)]
        have hu := W19d_cc_mid c₁ c₂ 0 h₁ h₂ ⟨z.1 + 1, by omega⟩ (z.1 + 1) (by simp) (by simp)
            (by simp; omega)
        have hw := W19d_conj_rot_val c₂ ⟨z.1, by omega⟩ (z.1 + 1) (by simp; omega)
        have b2z := (c₂ ⟨z.1 + 1, by omega⟩).2
        generalize (cycleComp c₁ c₂ 0 h₁ h₂ ⟨z.1 + 1, by omega⟩).1 = U at hu ⊢
        generalize ((conjAct (rot (m + 1)) c₂) ⟨z.1, by omega⟩).1 = W at hw ⊢
        generalize ((conjAct (rot (n + 1)) c₁) 0).1 = C10 at hC10 ⊢
        generalize ((conjAct (rot (m + 1)) c₂) (Fin.last m).succ).1 = C2l at hC2l ⊢
        rcases W19d_ite_cases hC10 with ⟨_, hC10⟩ | ⟨_, hC10⟩ <;>
      rcases W19d_ite_cases hC2l with ⟨_, hC2l⟩ | ⟨_, hC2l⟩ <;>
      rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
      rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
      (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
      split_ifs <;> omega
      · -- m < z < n + m + 1
        rw [W19d_conj_rot_val _ z (z.1 + 1) (by rw [if_neg (by omega)]),
          W19d_cc_mid _ _ (Fin.last m) h₁' h₂' (z.cast (by omega)) (z.1 - m) (by simp)
            (by simp; omega) (by simp; omega)]
        have hu := W19d_cc_hi c₁ c₂ 0 h₁ h₂ ⟨z.1 + 1, by omega⟩ (z.1 - m + 1) (by simp; omega)
            (by simp) (by simp; omega)
        have hw := W19d_conj_rot_val c₁ ⟨z.1 - m, by omega⟩ (z.1 - m + 1) (by simp; omega)
        have b1z := (c₁ ⟨z.1 - m + 1, by omega⟩).2
        generalize (cycleComp c₁ c₂ 0 h₁ h₂ ⟨z.1 + 1, by omega⟩).1 = U at hu ⊢
        generalize ((conjAct (rot (n + 1)) c₁) ⟨z.1 - m, by omega⟩).1 = W at hw ⊢
        generalize ((conjAct (rot (n + 1)) c₁) 0).1 = C10 at hC10 ⊢
        generalize ((conjAct (rot (m + 1)) c₂) (Fin.last m).succ).1 = C2l at hC2l ⊢
        rcases W19d_ite_cases hC10 with ⟨_, hC10⟩ | ⟨_, hC10⟩ <;>
      rcases W19d_ite_cases hC2l with ⟨_, hC2l⟩ | ⟨_, hC2l⟩ <;>
      rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
      rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
      (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
      split_ifs <;> omega
    · -- z = n + m + 1
      rw [W19d_conj_rot_val _ z 0 (by rw [if_pos (by omega)]),
        W19d_cc_mid _ _ (Fin.last m) h₁' h₂' (z.cast (by omega)) (n + 1) (by simp; omega)
          (by simp; omega) (by simp; omega)]
      have hu := W19d_cc_lo c₁ c₂ 0 h₁ h₂ ⟨0, by omega⟩ 0 rfl (by simp)
      have hw := W19d_conj_rot_val c₁ ⟨n + 1, by omega⟩ 0 (by simp)
      generalize (cycleComp c₁ c₂ 0 h₁ h₂ ⟨0, by omega⟩).1 = U at hu ⊢
      generalize ((conjAct (rot (n + 1)) c₁) ⟨n + 1, by omega⟩).1 = W at hw ⊢
      generalize ((conjAct (rot (n + 1)) c₁) 0).1 = C10 at hC10 ⊢
      generalize ((conjAct (rot (m + 1)) c₂) (Fin.last m).succ).1 = C2l at hC2l ⊢
      rcases W19d_ite_cases hC10 with ⟨_, hC10⟩ | ⟨_, hC10⟩ <;>
      rcases W19d_ite_cases hC2l with ⟨_, hC2l⟩ | ⟨_, hC2l⟩ <;>
      rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
      rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
      (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
      split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem W19d_part3e {n m : ℕ} (c₁ : Perm (Fin (n + 3))) (c₂ : Perm (Fin (m + 2)))
    (j : Fin (n + 1)) (h₁ : c₁ j.succ.succ ≠ j.succ.succ) (h₂ : c₂ 0 ≠ 0)
    (h₁' : conjAct (rot (n + 2)) c₁ j.castSucc.succ ≠ j.castSucc.succ)
    (z : Fin ((n + 1) + m + 2)) :
    (conjAct (rot ((n + 1) + m + 1)) (cycleComp c₁ c₂ j.succ h₁ h₂) z).1 =
      (cycleComp (conjAct (rot (n + 2)) c₁) c₂ j.castSucc h₁' h₂ z).1 := by
  have q1 : (c₁ j.succ.succ).1 = (c₁ ⟨j.1 + 2, by omega⟩).1 :=
    congrArg (fun x => (c₁ x).1) (Fin.ext (by simp))
  have hv1 : (c₁ j.succ.succ).1 ≠ j.1 + 2 := by
    intro h; exact h₁ (Fin.ext (by rw [h]; simp))
  have hv2 : (c₂ 0).1 ≠ 0 := by intro h; exact h₂ (Fin.ext (by rw [h]; simp))
  have fj1 : (j.succ : Fin (n + 2)).1 = j.1 + 1 := rfl
  have fj0 : (j.castSucc : Fin (n + 2)).1 = j.1 := rfl
  have bj := j.2
  have b20 := (c₂ 0).2
  have b1j := (c₁ ⟨j.1 + 2, by omega⟩).2
  have hCj := W19d_conj_rot_val c₁ j.castSucc.succ (j.1 + 2) (by simp; omega)
  rcases le_or_gt z.1 j.1 with hz | hz
  · rw [W19d_conj_rot_val _ z (z.1 + 1) (by rw [if_neg (by omega)]),
      W19d_cc_lo _ _ j.castSucc h₁' h₂ z z.1 rfl (by simp; omega)]
    have hu := W19d_cc_lo c₁ c₂ j.succ h₁ h₂ ⟨z.1 + 1, by omega⟩ (z.1 + 1) rfl (by simp; omega)
    have hw := W19d_conj_rot_val c₁ ⟨z.1, by omega⟩ (z.1 + 1) (by simp; omega)
    have b1z := (c₁ ⟨z.1 + 1, by omega⟩).2
    generalize (cycleComp c₁ c₂ j.succ h₁ h₂ ⟨z.1 + 1, by omega⟩).1 = U at hu ⊢
    generalize ((conjAct (rot (n + 2)) c₁) ⟨z.1, by omega⟩).1 = W at hw ⊢
    generalize ((conjAct (rot (n + 2)) c₁) j.castSucc.succ).1 = Cj at hCj ⊢
    rcases W19d_ite_cases hCj with ⟨_, hCj⟩ | ⟨_, hCj⟩ <;>
      rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
      rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
      (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
      split_ifs <;> omega
  · rcases le_or_gt z.1 (j.1 + m + 1) with hz' | hz'
    · rw [W19d_conj_rot_val _ z (z.1 + 1) (by rw [if_neg (by omega)]),
        W19d_cc_mid _ _ j.castSucc h₁' h₂ z (z.1 - j.1) (by simp) (by simp; omega)
          (by simp; omega)]
      have hu := W19d_cc_mid c₁ c₂ j.succ h₁ h₂ ⟨z.1 + 1, by omega⟩ (z.1 - j.1) (by simp <;> omega)
        (by simp; omega) (by simp; omega)
      have b2z := (c₂ ⟨z.1 - j.1, by omega⟩).2
      generalize (cycleComp c₁ c₂ j.succ h₁ h₂ ⟨z.1 + 1, by omega⟩).1 = U at hu ⊢
      generalize ((conjAct (rot (n + 2)) c₁) j.castSucc.succ).1 = Cj at hCj ⊢
      rcases W19d_ite_cases hCj with ⟨_, hCj⟩ | ⟨_, hCj⟩ <;>
        rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
        (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
        split_ifs <;> omega
    · rcases lt_or_ge z.1 (n + m + 2) with hz'' | hz''
      · rw [W19d_conj_rot_val _ z (z.1 + 1) (by rw [if_neg (by omega)]),
          W19d_cc_hi _ _ j.castSucc h₁' h₂ z (z.1 - m) rfl (by simp; omega) (by simp; omega)]
        have hu := W19d_cc_hi c₁ c₂ j.succ h₁ h₂ ⟨z.1 + 1, by omega⟩ (z.1 - m + 1)
          (by simp; omega) (by simp; omega) (by simp; omega)
        have hw := W19d_conj_rot_val c₁ ⟨z.1 - m, by omega⟩ (z.1 - m + 1) (by simp; omega)
        have b1z := (c₁ ⟨z.1 - m + 1, by omega⟩).2
        generalize (cycleComp c₁ c₂ j.succ h₁ h₂ ⟨z.1 + 1, by omega⟩).1 = U at hu ⊢
        generalize ((conjAct (rot (n + 2)) c₁) ⟨z.1 - m, by omega⟩).1 = W at hw ⊢
        rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
          rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
          (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
          split_ifs <;> omega
      · rw [W19d_conj_rot_val _ z 0 (by rw [if_pos (by omega)]),
          W19d_cc_hi _ _ j.castSucc h₁' h₂ z (z.1 - m) rfl (by simp; omega) (by simp; omega)]
        have hu := W19d_cc_lo c₁ c₂ j.succ h₁ h₂ ⟨0, by omega⟩ 0 rfl (by simp)
        have hw := W19d_conj_rot_val c₁ ⟨z.1 - m, by omega⟩ 0 (by simp; omega)
        have b10 := (c₁ ⟨0, by omega⟩).2
        generalize (cycleComp c₁ c₂ j.succ h₁ h₂ ⟨0, by omega⟩).1 = U at hu ⊢
        generalize ((conjAct (rot (n + 2)) c₁) ⟨z.1 - m, by omega⟩).1 = W at hw ⊢
        rcases W19d_ite_cases hw with ⟨_, hw⟩ | ⟨_, hw⟩ <;>
          rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
          (try rcases W19d_ite_cases hu with ⟨_, hu⟩ | ⟨_, hu⟩) <;>
          split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_314423.main :=
  ⟨fun n => ⟨fun σ => W19d_part1a σ, W19d_part1b n, fun c hc => W19d_part1c c hc,
      fun π σ => W19d_part1d π σ⟩,
    fun n π c hc => W19d_part2a π c hc,
    fun n => W19d_rot_pow n,
    fun n m c₁ c₂ i h₁ h₂ hc₁ hc₂ => W19d_part3a c₁ c₂ i h₁ h₂ hc₁ hc₂,
    fun n c i h₁ h₂ => W19d_part3b c i h₁ h₂,
    fun m c h₁ h₂ z => W19d_part3c c h₁ h₂ z,
    fun n m c₁ c₂ h₁ h₂ h₁' h₂' z => W19d_part3d c₁ c₂ h₁ h₂ h₁' h₂' z,
    fun n m c₁ c₂ j h₁ h₂ h₁' z => W19d_part3e c₁ c₂ j h₁ h₂ h₁' z,
    fun n π₁ π₂ f => W19d_part4a π₁ π₂ f,
    fun n π f j => W19d_part4b π f j,
    fun n f i => W19d_part4c f i,
    fun m g j => W19d_part4d g j,
    fun n m f g j => W19d_part4e f g j,
    fun n m f g j k => W19d_part4f f g j k⟩
