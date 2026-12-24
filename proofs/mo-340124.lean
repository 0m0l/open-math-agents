import OMAStatements.S_mo_340124

open OMA.S_mo_340124

private def rot (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun k := ⟨(k.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  invFun k := ⟨(k.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  left_inv k := by
    apply Fin.ext
    dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h : k.val + 1 + m = k.val + (m + 1) := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h : k.val + m + 1 = k.val + (m + 1) := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma rot_pow_zero (m k : ℕ) :
    (rot m ^ k) 0 = ⟨k % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    apply Fin.ext
    dsimp [rot]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private def ext0 {m : ℕ} (e : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv k := by
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i; simp
  right_inv k := by
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i; simp

private lemma ext0_zero {m : ℕ} (e : Equiv.Perm (Fin m)) : ext0 e 0 = 0 := rfl

private lemma ext0_symm_zero {m : ℕ} (e : Equiv.Perm (Fin m)) : (ext0 e)⁻¹ 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Fin m) :
    ext0 e i.succ = (e i).succ := rfl

private def toCycle {m : ℕ} (e : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  ext0 e * rot m * (ext0 e)⁻¹

private lemma toCycle_pow_zero {m : ℕ} (e : Equiv.Perm (Fin m)) (k : Fin (m + 1)) :
    (toCycle e ^ k.val) 0 = ext0 e k := by
  have hpow : ∀ n : ℕ, toCycle e ^ n = ext0 e * rot m ^ n * (ext0 e)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ, toCycle]
      simp only [mul_assoc, inv_mul_cancel_left]
  rw [hpow k.val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ext0_symm_zero, rot_pow_zero]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt k.isLt)

private lemma toCycle_isDirHam {m : ℕ} (e : Equiv.Perm (Fin m)) :
    IsDirHamCycle m (toCycle e) := by
  intro x
  refine ⟨(ext0 e)⁻¹ x, ?_⟩
  rw [toCycle_pow_zero]
  exact Equiv.apply_symm_apply (ext0 e) x

private lemma orbit_bijective {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hσ : IsDirHamCycle m σ) :
    Function.Bijective (fun k : Fin (m + 1) => (σ ^ k.val) 0) :=
  (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hσ, rfl⟩

private lemma pow_succ_zero_eq_zero {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hσ : IsDirHamCycle m σ) :
    (σ ^ (m + 1)) 0 = 0 := by
  have hbij := orbit_bijective hσ
  obtain ⟨j, hj⟩ := hσ ((σ ^ (m + 1)) 0)
  by_cases hj0 : j = 0
  · rw [hj0] at hj; exact hj.symm
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
    have hj_sub : j.val - 1 < m + 1 := by omega
    have h1 : σ ((σ ^ m) 0) = σ ((σ ^ (j.val - 1)) 0) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ']
      have hjeq : j.val - 1 + 1 = j.val := by omega
      rw [hjeq, hj]
    have h2 : (σ ^ m) 0 = (σ ^ (j.val - 1)) 0 := σ.injective h1
    have h3 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨j.val - 1, hj_sub⟩ :=
      hbij.1 h2
    have h4 : m = j.val - 1 := congrArg Fin.val h3
    omega

theorem OMA.solution : type_of% @OMA.S_mo_340124.main := by
  intro m
  constructor
  · have hbij : Function.Bijective (fun e : Equiv.Perm (Fin m) =>
        (⟨toCycle e, toCycle_isDirHam e⟩ : {σ : Equiv.Perm (Fin (m + 1)) // IsDirHamCycle m σ})) := by
      constructor
      · intro e₁ e₂ heq
        have hσ : toCycle e₁ = toCycle e₂ := congrArg Subtype.val heq
        ext i
        have hi := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) => (τ ^ i.succ.val) 0) hσ
        rw [toCycle_pow_zero, toCycle_pow_zero, ext0_succ, ext0_succ] at hi
        exact congrArg Fin.val (Fin.succ_injective _ hi)
      · rintro ⟨σ, hσ⟩
        have hgbij := orbit_bijective hσ
        let g : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective (fun k => (σ ^ k.val) 0) hgbij
        have hg0 : g 0 = 0 := rfl
        have hgsymm0 : g.symm 0 = 0 := by
          apply g.injective
          rw [Equiv.apply_symm_apply, hg0]
        have hne : ∀ i : Fin m, g i.succ ≠ 0 := by
          intro i hi
          have h0 : i.succ = 0 := g.injective (hi.trans hg0.symm)
          exact Fin.succ_ne_zero i h0
        have hne_symm : ∀ i : Fin m, g.symm i.succ ≠ 0 := by
          intro i hi
          have h0 : i.succ = 0 := g.symm.injective (hi.trans hgsymm0.symm)
          exact Fin.succ_ne_zero i h0
        let e : Equiv.Perm (Fin m) := {
          toFun := fun i => (g i.succ).pred (hne i)
          invFun := fun i => (g.symm i.succ).pred (hne_symm i)
          left_inv := fun i => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
          right_inv := fun i => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply]
        }
        have hge : ext0 e = g := by
          ext k
          refine Fin.cases ?_ ?_ k
          · simp [ext0_zero, hg0]
          · intro i
            simp [ext0_succ, e, Fin.succ_pred]
        refine ⟨e, Subtype.ext ?_⟩
        refine Equiv.ext fun x => ?_
        obtain ⟨k, rfl⟩ := g.surjective x
        dsimp only [toCycle]
        rw [hge, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        change g (rot m (g.symm (g k))) = σ (g k)
        rw [Equiv.symm_apply_apply]
        change (σ ^ ((k.val + 1) % (m + 1))) 0 = σ ((σ ^ k.val) 0)
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hk : k.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt hk]
        · have hkeq : k.val + 1 = m + 1 := by omega
          rw [hkeq, Nat.mod_self, pow_zero]
          exact (pow_succ_zero_eq_zero hσ).symm
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  · intro hm σ hσ
    have hbij := orbit_bijective hσ
    have hpow0 : (σ ^ (m + 1)) 0 = 0 := pow_succ_zero_eq_zero hσ
    constructor
    · intro x
      obtain ⟨k, rfl⟩ := hσ x
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨0, rfl⟩
      · have hlt : m + 1 - k.val < m + 1 := by
          have : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
          omega
        refine ⟨⟨m + 1 - k.val, hlt⟩, ?_⟩
        dsimp
        have hmul : σ ^ (m + 1 - k.val) * σ ^ k.val = σ ^ (m + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h1 : (σ ^ (m + 1 - k.val)) ((σ ^ k.val) 0) = 0 := by
          rw [← Equiv.Perm.mul_apply, hmul, hpow0]
        have h2 : (σ⁻¹ ^ (m + 1 - k.val)) ((σ ^ (m + 1 - k.val)) ((σ ^ k.val) 0)) =
            (σ ^ k.val) 0 := by
          rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
        rwa [h1] at h2
    · intro hinv
      have hsq : σ ^ 2 = 1 := by
        calc
          σ ^ 2 = σ * σ := sq σ
          _ = σ⁻¹ * σ := by rw [hinv]
          _ = 1 := inv_mul_cancel σ
      have h2lt : 2 < m + 1 := by omega
      have heq : (σ ^ (⟨2, h2lt⟩ : Fin (m + 1)).val) 0 = (σ ^ (0 : Fin (m + 1)).val) 0 := by
        dsimp
        rw [hsq, pow_zero]
      have hcontra := hbij.1 heq
      have h20 : (2 : ℕ) = 0 := congrArg Fin.val hcontra
      omega
