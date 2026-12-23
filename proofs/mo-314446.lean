import OMAStatements.S_mo_314446

namespace OMA.P_mo_314446

open CategoryTheory

private abbrev C3 := Multiplicative (ZMod 3)
private abbrev S3 := Equiv.Perm (Fin 3)

private def genC3 : C3 := Multiplicative.ofAdd 1
private def tauS3 : S3 := Equiv.swap 0 1

private def toNatC3 (x : C3) : ℕ := (Multiplicative.toAdd x).val

private def u2 (g : Fin 2 → C3) : ℤ :=
  if 3 ≤ toNatC3 (g 0) + toNatC3 (g 1) then 1 else 0

private def dTriv {G : Type} [Group G] (n : ℕ) (f : (Fin n → G) → ℤ)
    (g : Fin (n + 1) → G) : ℤ :=
  f (fun i => g i.succ) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * f (j.contractNth (· * ·) g)

private lemma d_inhomogeneous_trivial {G : Type} [Group G] (n : ℕ)
    (f : (Fin n → G) → ℤ) (g : Fin (n + 1) → G) :
    (inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) n f) g = dTriv n f g := by
  simp only [inhomogeneousCochains.d, dTriv]
  rfl

private lemma u2_cocycle_vals :
    ∀ a b c : C3, dTriv 2 u2 ![a, b, c] = 0 := by
  decide

private lemma dTriv_u2 (g : Fin 3 → C3) : dTriv 2 u2 g = 0 := by
  have hg : g = ![g 0, g 1, g 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hg]
  exact u2_cocycle_vals (g 0) (g 1) (g 2)

private lemma contractNth_lt {n : ℕ} {α : Type*} (j : Fin (n + 1)) (op : α → α → α)
    (g : Fin (n + 1) → α) (i : Fin n) (h : i.val < j.val) :
    j.contractNth op g i = g i.castSucc := by
  simp [Fin.contractNth, h]

private lemma contractNth_eq {n : ℕ} {α : Type*} (j : Fin (n + 1)) (op : α → α → α)
    (g : Fin (n + 1) → α) (i : Fin n) (h : i.val = j.val) :
    j.contractNth op g i = op (g i.castSucc) (g i.succ) := by
  simp [Fin.contractNth, h]

private lemma contractNth_gt {n : ℕ} {α : Type*} (j : Fin (n + 1)) (op : α → α → α)
    (g : Fin (n + 1) → α) (i : Fin n) (h : j.val < i.val) :
    j.contractNth op g i = g i.succ := by
  simp [Fin.contractNth, show ¬ i.val < j.val by omega, show i.val ≠ j.val by omega]

private def cup {G : Type} (p q : ℕ) (α : (Fin p → G) → ℤ)
    (β : (Fin q → G) → ℤ) (g : Fin (p + q) → G) : ℤ :=
  α (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) *
    β (fun j => g ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)

private lemma dTriv_cup {G : Type} [Group G] (p q : ℕ) (hq : 0 < q)
    (α : (Fin p → G) → ℤ) (β : (Fin q → G) → ℤ) (g : Fin (p + q + 1) → G) :
    dTriv (p + q) (cup p q α β) g =
      dTriv p α (fun i => g ⟨i.val, by omega⟩) *
        β (fun j => g ⟨p + 1 + j.val, by omega⟩) +
      (-1 : ℤ) ^ p * α (fun i => g ⟨i.val, by omega⟩) *
        dTriv q β (fun j => g ⟨p + j.val, by omega⟩) := by
  let gL : Fin (p + 1) → G := fun i => g ⟨i.val, by omega⟩
  let gR : Fin (q + 1) → G := fun j => g ⟨p + j.val, by omega⟩
  have hsum :
      ∑ j : Fin (p + q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
          cup p q α β (j.contractNth (· * ·) g) =
        (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) *
            α (j.castSucc.contractNth (· * ·) gL) * β (fun i => gR i.succ)) +
        (-1 : ℤ) ^ (p + 1) * α (fun i => gL i.castSucc) *
            β ((0 : Fin (q + 1)).contractNth (· * ·) gR) +
        (∑ j : Fin q, (-1 : ℤ) ^ (p + (j : ℕ) + 2) *
            α (fun i => gL i.castSucc) * β (j.succ.contractNth (· * ·) gR)) := by
    have hsplit : p + (1 + q) = p + q + 1 := by omega
    let term : Fin (p + q + 1) → ℤ :=
      fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) * cup p q α β (j.contractNth (· * ·) g)
    have heq0 : ∑ j : Fin (p + q + 1), term j =
        ∑ j : Fin (p + (1 + q)), term (finCongr hsplit j) :=
      (Fintype.sum_equiv (finCongr hsplit) (fun j => term (finCongr hsplit j)) term
        (fun _ => rfl)).symm
    change ∑ j : Fin (p + q + 1), term j = _
    rw [heq0]
    rw [Fin.sum_univ_add (a := p) (b := 1 + q)]
    rw [Fin.sum_univ_add (a := 1) (b := q)]
    rw [Fin.sum_univ_one]
    rw [← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [term, cup, finCongr, Equiv.coe_fn_mk]
        have h1 : (fun i : Fin p => (Fin.cast hsplit (Fin.castAdd (1 + q) j)).contractNth (· * ·) g
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) =
            j.castSucc.contractNth (· * ·) gL := by
          ext i
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · rw [contractNth_lt _ _ _ _ (by simpa using hlt), contractNth_lt _ _ _ _ (by simpa using hlt)]; rfl
          · rw [contractNth_eq _ _ _ _ (by simpa using heq), contractNth_eq _ _ _ _ (by simpa using heq)]; rfl
          · rw [contractNth_gt _ _ _ _ (by simpa using hgt), contractNth_gt _ _ _ _ (by simpa using hgt)]; rfl
        have h2 : (fun i : Fin q => (Fin.cast hsplit (Fin.castAdd (1 + q) j)).contractNth (· * ·) g
            ⟨p + i.val, Nat.add_lt_add_left i.isLt p⟩) =
            (fun i : Fin q => gR i.succ) := by
          ext i
          rw [contractNth_gt _ _ _ _ (by simp; omega)]
          simp only [gR, Fin.val_succ]
          congr 1
        rw [h1, h2]
        simp [mul_assoc]
      · dsimp only [term, cup, finCongr, Equiv.coe_fn_mk]
        have h1 : (fun i : Fin p => (Fin.cast hsplit (Fin.natAdd p (Fin.castAdd q 0))).contractNth (· * ·) g
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) =
            (fun i : Fin p => gL i.castSucc) := by
          ext i
          rw [contractNth_lt _ _ _ _ (by simp)]
          rfl
        have h2 : (fun i : Fin q => (Fin.cast hsplit (Fin.natAdd p (Fin.castAdd q 0))).contractNth (· * ·) g
            ⟨p + i.val, Nat.add_lt_add_left i.isLt p⟩) =
            ((0 : Fin (q + 1)).contractNth (· * ·) gR) := by
          ext i
          by_cases hi : i.val = 0
          · rw [contractNth_eq _ _ _ _ (by simp; omega), contractNth_eq _ _ _ _ (by simp; omega)]
            simp only [gR]
            congr 1
          · rw [contractNth_gt _ _ _ _ (by simp; omega), contractNth_gt _ _ _ _ (by simp; omega)]
            simp only [gR]
            congr 1
        rw [h1, h2]
        simp [mul_assoc]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term, cup, finCongr, Equiv.coe_fn_mk]
      have h1 : (fun i : Fin p => (Fin.cast hsplit (Fin.natAdd p (Fin.natAdd 1 j))).contractNth (· * ·) g
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) =
          (fun i : Fin p => gL i.castSucc) := by
        ext i
        rw [contractNth_lt _ _ _ _ (by simp; omega)]
        rfl
      have h2 : (fun i : Fin q => (Fin.cast hsplit (Fin.natAdd p (Fin.natAdd 1 j))).contractNth (· * ·) g
          ⟨p + i.val, Nat.add_lt_add_left i.isLt p⟩) =
          j.succ.contractNth (· * ·) gR := by
        ext i
        rcases lt_trichotomy i.val (j.val + 1) with hlt | heq | hgt
        · rw [contractNth_lt _ _ _ _ (by simp; omega), contractNth_lt _ _ _ _ (by simp; omega)]
          simp only [gR]; rfl
        · rw [contractNth_eq _ _ _ _ (by simp; omega), contractNth_eq _ _ _ _ (by simp; omega)]
          simp only [gR]
          congr 1
        · rw [contractNth_gt _ _ _ _ (by simp; omega), contractNth_gt _ _ _ _ (by simp; omega)]
          simp only [gR]
          congr 1
      rw [h1, h2]
      have hexp : ((Fin.cast hsplit (Fin.natAdd p (Fin.natAdd 1 j)) : Fin (p + q + 1)).val + 1) =
          p + (j : ℕ) + 2 := by
        simp; omega
      rw [hexp]
      ring
  have hlead :
      cup p q α β (fun i => g i.succ) =
        α (fun i => gL i.succ) * β (fun i => gR i.succ) := by
    simp only [cup, gL, gR]
    congr 1
  have hR_d :
      dTriv q β gR =
        β (fun i => gR i.succ) +
          (-1 : ℤ) ^ 1 * β ((0 : Fin (q + 1)).contractNth (· * ·) gR) +
          ∑ j : Fin q, (-1 : ℤ) ^ ((j : ℕ) + 2) * β (j.succ.contractNth (· * ·) gR) := by
    simp only [dTriv, Fin.sum_univ_succ, Fin.val_zero, zero_add, Fin.val_succ]
    ring
  have hL_d :
      dTriv p α gL =
        α (fun i => gL i.succ) +
          (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) * α (j.castSucc.contractNth (· * ·) gL)) +
          (-1 : ℤ) ^ (p + 1) * α (fun i => gL i.castSucc) := by
    simp only [dTriv, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlast : (Fin.last p).contractNth (· * ·) gL = fun i => gL i.castSucc := by
      ext i
      rw [contractNth_lt _ _ _ _ (by simp)]
    rw [hlast]
    ring
  have hLc : (fun i : Fin p => gL i.castSucc) = fun i => g ⟨i.val, by omega⟩ := by
    ext i; simp [gL]
  have hRs : (fun i : Fin q => gR i.succ) = fun j => g ⟨p + 1 + j.val, by omega⟩ := by
    ext j; simp [gR]; congr 1; ext; simp; omega
  have hsum1 : ∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) * α (j.castSucc.contractNth (· * ·) gL) *
      β (fun i => gR i.succ) =
      (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) * α (j.castSucc.contractNth (· * ·) gL)) *
      β (fun i => gR i.succ) := by
    rw [Finset.sum_mul]
  have hsum2 : ∑ j : Fin q, (-1 : ℤ) ^ (p + (j : ℕ) + 2) * α (fun i => gL i.castSucc) *
      β (j.succ.contractNth (· * ·) gR) =
      (-1 : ℤ) ^ p * α (fun i => gL i.castSucc) *
      ∑ j : Fin q, (-1 : ℤ) ^ ((j : ℕ) + 2) * β (j.succ.contractNth (· * ·) gR) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp2 : (-1 : ℤ) ^ (p + (j : ℕ) + 2) = (-1 : ℤ) ^ p * (-1 : ℤ) ^ ((j : ℕ) + 2) := by
      rw [show p + (j : ℕ) + 2 = p + ((j : ℕ) + 2) by omega, pow_add]
    rw [hp2]
    ring
  have hp1 : (-1 : ℤ) ^ (p + 1) = -((-1 : ℤ) ^ p) := by rw [pow_succ]; ring
  change dTriv (p + q) (cup p q α β) g =
    dTriv p α gL * β (fun j => g ⟨p + 1 + j.val, by omega⟩) +
      (-1 : ℤ) ^ p * α (fun i => g ⟨i.val, by omega⟩) * dTriv q β gR
  rw [← hRs, ← hLc]
  rw [show dTriv (p + q) (cup p q α β) g =
      cup p q α β (fun i => g i.succ) +
        ∑ j : Fin (p + q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * cup p q α β (j.contractNth (· * ·) g) from rfl]
  rw [hlead, hsum, hL_d, hR_d, hsum1, hsum2, hp1]
  simp only [pow_one]
  ring

private def alpha : (m : ℕ) → (Fin (2 * (m + 1)) → C3) → ℤ
  | 0 => u2
  | m + 1 => fun g => cup 2 (2 * (m + 1)) u2 (alpha m) (fun i => g (Fin.cast (by omega) i))

private lemma dTriv_alpha (m : ℕ) (g : Fin (2 * (m + 1) + 1) → C3) :
    dTriv (2 * (m + 1)) (alpha m) g = 0 := by
  induction m with
  | zero => exact dTriv_u2 g
  | succ m ih =>
    let g' : Fin (2 + 2 * (m + 1) + 1) → C3 := fun i => g (Fin.cast (by omega) i)
    have hd : dTriv (2 * (m + 2)) (alpha (m + 1)) g =
        dTriv (2 + 2 * (m + 1)) (cup 2 (2 * (m + 1)) u2 (alpha m)) g' := by
      unfold dTriv
      congr 1
      have hsplit : 2 + 2 * (m + 1) + 1 = 2 * (m + 2) + 1 := by omega
      let term : Fin (2 * (m + 2) + 1) → ℤ :=
        fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) * cup 2 (2 * (m + 1)) u2 (alpha m)
          (fun i => (j.contractNth (· * ·) g) (Fin.cast (by omega) i))
      have heq0 : (∑ j : Fin (2 * (m + 2) + 1), term j) =
          ∑ j : Fin (2 + 2 * (m + 1) + 1), term (finCongr hsplit j) :=
        (Fintype.sum_equiv (finCongr hsplit) (fun j => term (finCongr hsplit j)) term
          (fun _ => rfl)).symm
      change (∑ j : Fin (2 * (m + 2) + 1), term j) = _
      rw [heq0]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term, finCongr]
      congr 1
    rw [hd, dTriv_cup 2 (2 * (m + 1)) (by omega) u2 (alpha m) g']
    rw [dTriv_u2, ih]
    simp

/-! ### Explicit transfer cocycle from C3 to S3 -/

private noncomputable def invI (i : C3 →* S3) (g : S3) : C3 :=
  if h : ∃ x : C3, i x = g then h.choose else 1

private lemma i_invI {i : C3 →* S3} {g : S3} (hg : ∃ x : C3, i x = g) :
    i (invI i g) = g := by
  simp only [invI, dif_pos hg]
  exact hg.choose_spec

private lemma invI_apply {i : C3 →* S3} (hi : Function.Injective i) (x : C3) :
    invI i (i x) = x :=
  hi (i_invI ⟨x, rfl⟩)

private lemma c3_cube_eq_one : ∀ x : C3, x ^ 3 = 1 := by decide

private lemma units_int_cube_eq_one (u : ℤˣ) (h : u ^ 3 = 1) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exfalso; revert h; decide

private lemma sign_range_i {i : C3 →* S3} (hi : Function.Injective i) (g : S3) :
    (∃ x : C3, i x = g) ↔ Equiv.Perm.sign g = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    have h1 : (Equiv.Perm.sign (i x)) ^ 3 = 1 := by
      rw [← map_pow, ← map_pow, c3_cube_eq_one, map_one, map_one]
    exact units_int_cube_eq_one _ h1
  · intro hg
    let A : Finset S3 := Finset.univ.image i
    let B : Finset S3 := Finset.univ.filter fun s : S3 => Equiv.Perm.sign s = 1
    have hAB : A ⊆ B := by
      intro s hs
      rw [Finset.mem_image] at hs
      rcases hs with ⟨x, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (Equiv.Perm.sign (i x)) ^ 3 = 1 := by
        rw [← map_pow, ← map_pow, c3_cube_eq_one, map_one, map_one]
      exact units_int_cube_eq_one _ h1
    have hcA : A.card = 3 := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
      decide
    have hcB : B.card = 3 := by decide
    have hEq : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
    have hgB : g ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
    rw [← hEq, Finset.mem_image] at hgB
    rcases hgB with ⟨x, _, hx⟩
    exact ⟨x, hx⟩

private lemma tauS3_sign : Equiv.Perm.sign tauS3 = -1 := by decide

private lemma tauS3_conj_sign_one :
    ∀ s : S3, Equiv.Perm.sign s = 1 → tauS3 * s * tauS3⁻¹ = s⁻¹ := by
  decide

private def cosetRep (g : S3) : S3 :=
  if Equiv.Perm.sign g = 1 then 1 else tauS3

private lemma sign_cosetRep_mul_eq (g : S3) :
    Equiv.Perm.sign (cosetRep g) = Equiv.Perm.sign g := by
  simp only [cosetRep]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h, tauS3_sign]

private lemma sign_mul_cosetRep_inv (g : S3) :
    Equiv.Perm.sign (g * (cosetRep g)⁻¹) = 1 := by
  rw [map_mul, map_inv, sign_cosetRep_mul_eq]
  simp

private lemma cosetRep_mul_eq (a b : S3) (h : Equiv.Perm.sign a = Equiv.Perm.sign b) :
    cosetRep a = cosetRep b := by
  simp [cosetRep, h]

private noncomputable def kappa (i : C3 →* S3) (t g : S3) : C3 :=
  invI i (t * g * (cosetRep (t * g))⁻¹)

private lemma i_kappa {i : C3 →* S3} (hi : Function.Injective i) (t g : S3) :
    i (kappa i t g) = t * g * (cosetRep (t * g))⁻¹ :=
  i_invI ((sign_range_i hi _).mpr (sign_mul_cosetRep_inv (t * g)))

private lemma kappa_mul {i : C3 →* S3} (hi : Function.Injective i) (t g₁ g₂ : S3) :
    kappa i t g₁ * kappa i (cosetRep (t * g₁)) g₂ = kappa i t (g₁ * g₂) := by
  apply hi
  rw [map_mul, i_kappa hi, i_kappa hi, i_kappa hi]
  have hsign : Equiv.Perm.sign (cosetRep (t * g₁) * g₂) = Equiv.Perm.sign (t * (g₁ * g₂)) := by
    simp only [map_mul, sign_cosetRep_mul_eq, mul_assoc]
  rw [cosetRep_mul_eq _ _ hsign]
  group

private def tAt : {n : ℕ} → (Fin n → S3) → S3 → ℕ → S3
  | _, _, t₀, 0 => t₀
  | n, g, t₀, k + 1 => if hk : k < n then cosetRep (tAt g t₀ k * g ⟨k, hk⟩) else 1

private noncomputable def cor (i : C3 →* S3) (n : ℕ) (α : (Fin n → C3) → ℤ)
    (g : Fin n → S3) : ℤ :=
  α (fun j => kappa i (tAt g 1 j.val) (g j)) +
    α (fun j => kappa i (tAt g tauS3 j.val) (g j))

private lemma tAt_succ {n : ℕ} (g : Fin (n + 1) → S3) (t₀ : S3) (k : ℕ) (hk : k ≤ n) :
    tAt (fun j : Fin n => g j.succ) (cosetRep (t₀ * g 0)) k = tAt g t₀ (k + 1) := by
  induction k with
  | zero =>
    simp [tAt]
  | succ k ih =>
    have hk' : k < n := by omega
    simp only [tAt, dif_pos hk', dif_pos (by omega : k + 1 < n + 1)]
    rw [ih (by omega)]
    rfl

private lemma tAt_contractNth {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → S3) (t₀ : S3)
    (k : ℕ) (hk : k ≤ n) :
    tAt (j.contractNth (· * ·) g) t₀ k =
      if k ≤ j.val then tAt g t₀ k else tAt g t₀ (k + 1) := by
  induction k with
  | zero =>
    simp [tAt]
  | succ k ih =>
    have hkn : k < n := by omega
    have ih' := ih (by omega)
    conv_lhs => unfold tAt; rw [dif_pos hkn]
    rw [ih']
    by_cases hkj : k + 1 ≤ j.val
    · have hkj0 : k ≤ j.val := by omega
      have hkj1 : k < j.val := by omega
      rw [if_pos hkj, if_pos hkj0]
      rw [contractNth_lt _ _ _ _ hkj1]
      conv_rhs => unfold tAt; rw [dif_pos (by omega : k < n + 1)]
      rfl
    · by_cases hkeq : k = j.val
      · have hkj0 : k ≤ j.val := by omega
        rw [if_neg hkj, if_pos hkj0]
        rw [contractNth_eq _ _ _ _ hkeq]
        conv_rhs =>
          unfold tAt
          rw [dif_pos (by omega : k + 1 < n + 1)]
          arg 1; arg 1; unfold tAt; rw [dif_pos (by omega : k < n + 1)]
        have hsign : Equiv.Perm.sign (tAt g t₀ k * (g ⟨k, by omega⟩ * g ⟨k + 1, by omega⟩)) =
            Equiv.Perm.sign (cosetRep (tAt g t₀ k * g ⟨k, by omega⟩) * g ⟨k + 1, by omega⟩) := by
          simp only [map_mul, sign_cosetRep_mul_eq, mul_assoc]
        exact cosetRep_mul_eq _ _ hsign
      · have hkj0 : ¬ (k ≤ j.val) := by omega
        rw [if_neg hkj, if_neg hkj0]
        rw [contractNth_gt _ _ _ _ (by omega : j.val < k)]
        conv_rhs => unfold tAt; rw [dif_pos (by omega : k + 1 < n + 1)]
        rfl

private lemma dTriv_cor_aux {i : C3 →* S3} (hi : Function.Injective i) (n : ℕ)
    (g : Fin (n + 1) → S3) (t₀ : S3) :
    (fun j : Fin n => kappa i (tAt (fun x => g x.succ) (cosetRep (t₀ * g 0)) j.val) (g j.succ)) =
      (fun j => (fun m : Fin (n + 1) => kappa i (tAt g t₀ m.val) (g m)) j.succ) ∧
    ∀ k : Fin (n + 1),
      (fun j : Fin n => kappa i (tAt (k.contractNth (· * ·) g) t₀ j.val) (k.contractNth (· * ·) g j)) =
        k.contractNth (· * ·) (fun m : Fin (n + 1) => kappa i (tAt g t₀ m.val) (g m)) := by
  constructor
  · ext j
    rw [tAt_succ g t₀ j.val (by omega)]
    rfl
  · intro k
    ext j
    rw [tAt_contractNth k g t₀ j.val (by omega)]
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · rw [if_pos (by omega : j.val ≤ k.val), contractNth_lt _ _ _ _ hlt, contractNth_lt _ _ _ _ hlt]
      simp only [Fin.val_castSucc]
    · rw [if_pos (by omega : j.val ≤ k.val), contractNth_eq _ _ _ _ heq, contractNth_eq _ _ _ _ heq]
      have ht1 : tAt g t₀ (j.val + 1) = cosetRep (tAt g t₀ j.val * g j.castSucc) := by
        conv_lhs => unfold tAt; rw [dif_pos (by omega : j.val < n + 1)]
        rfl
      rw [← kappa_mul hi (tAt g t₀ j.val) (g j.castSucc) (g j.succ), ← ht1]
      simp only [Fin.val_castSucc, Fin.val_succ]
    · rw [if_neg (by omega : ¬ j.val ≤ k.val), contractNth_gt _ _ _ _ hgt, contractNth_gt _ _ _ _ hgt]
      simp only [Fin.val_succ]

private lemma dTriv_cor {i : C3 →* S3} (hi : Function.Injective i) (n : ℕ)
    (α : (Fin n → C3) → ℤ) (hα : ∀ x, dTriv n α x = 0) (g : Fin (n + 1) → S3) :
    dTriv n (cor i n α) g = 0 := by
  let h1 : Fin (n + 1) → C3 := fun j => kappa i (tAt g 1 j.val) (g j)
  let h2 : Fin (n + 1) → C3 := fun j => kappa i (tAt g tauS3 j.val) (g j)
  have haux1 := dTriv_cor_aux hi n g 1
  have haux2 := dTriv_cor_aux hi n g tauS3
  have hpair :
      (cosetRep (1 * g 0) = 1 ∧ cosetRep (tauS3 * g 0) = tauS3) ∨
      (cosetRep (1 * g 0) = tauS3 ∧ cosetRep (tauS3 * g 0) = 1) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (g 0)) with h | h
    · left; simp [cosetRep, h, tauS3_sign]
    · right; simp [cosetRep, h, tauS3_sign]
  simp only [dTriv, cor]
  have hlead :
      α (fun j => kappa i (tAt (fun x => g x.succ) 1 j.val) (g j.succ)) +
        α (fun j => kappa i (tAt (fun x => g x.succ) tauS3 j.val) (g j.succ)) =
      α (fun j => h1 j.succ) + α (fun j => h2 j.succ) := by
    have h1' := haux1.1
    have h2' := haux2.1
    rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [hp1] at h1'; rw [hp2] at h2'
      exact congrArg₂ (· + ·) (congrArg α h1') (congrArg α h2')
    · rw [hp1] at h1'; rw [hp2] at h2'
      exact (congrArg₂ (· + ·) (congrArg α h2') (congrArg α h1')).trans (add_comm _ _)
  rw [hlead]
  have hsum :
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
          (α (fun k => kappa i (tAt (j.contractNth (· * ·) g) 1 k.val) (j.contractNth (· * ·) g k)) +
           α (fun k => kappa i (tAt (j.contractNth (· * ·) g) tauS3 k.val) (j.contractNth (· * ·) g k))) =
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * α (j.contractNth (· * ·) h1)) +
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * α (j.contractNth (· * ·) h2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [haux1.2 j, haux2.2 j, mul_add]
  rw [hsum]
  have hd1 := hα h1
  have hd2 := hα h2
  simp only [dTriv] at hd1 hd2
  linarith

private lemma cor_comp_i {i : C3 →* S3} (hi : Function.Injective i) (n : ℕ)
    (α : (Fin n → C3) → ℤ) (x : Fin n → C3) :
    cor i n α (fun j => i (x j)) = α x + α (fun j => (x j)⁻¹) := by
  have ht1 : ∀ k : ℕ, k ≤ n → tAt (fun j => i (x j)) 1 k = 1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [tAt, dif_pos (by omega : k < n)]
      rw [ih (by omega), one_mul]
      simp [cosetRep, (sign_range_i hi _).mp ⟨x ⟨k, by omega⟩, rfl⟩]
  have ht2 : ∀ k : ℕ, k ≤ n → tAt (fun j => i (x j)) tauS3 k = tauS3 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [tAt, dif_pos (by omega : k < n)]
      rw [ih (by omega)]
      have hs : Equiv.Perm.sign (tauS3 * i (x ⟨k, by omega⟩)) = -1 := by
        rw [map_mul, tauS3_sign, (sign_range_i hi _).mp ⟨x ⟨k, by omega⟩, rfl⟩, mul_one]
      simp [cosetRep, hs]
  have hk1 : ∀ j : Fin n, kappa i 1 (i (x j)) = x j := by
    intro j
    have hs : Equiv.Perm.sign (i (x j)) = 1 := (sign_range_i hi _).mp ⟨x j, rfl⟩
    simp only [kappa, one_mul, cosetRep, hs, ↓reduceIte, inv_one, mul_one]
    exact invI_apply hi (x j)
  have hk2 : ∀ j : Fin n, kappa i tauS3 (i (x j)) = (x j)⁻¹ := by
    intro j
    have hs : Equiv.Perm.sign (tauS3 * i (x j)) = -1 := by
      rw [map_mul, tauS3_sign, (sign_range_i hi _).mp ⟨x j, rfl⟩, mul_one]
    have hconj : tauS3 * i (x j) * tauS3⁻¹ = i (x j)⁻¹ := by
      rw [map_inv]
      exact tauS3_conj_sign_one (i (x j)) ((sign_range_i hi _).mp ⟨x j, rfl⟩)
    simp only [kappa, cosetRep, hs]
    rw [show (if (-1 : ℤˣ) = 1 then (1 : S3) else tauS3) = tauS3 by decide]
    rw [hconj]
    exact invI_apply hi (x j)⁻¹
  simp only [cor]
  congr 1
  · congr 1; ext j; rw [ht1 j.val (Nat.le_of_lt j.isLt), hk1 j]
  · congr 1; ext j; rw [ht2 j.val (Nat.le_of_lt j.isLt), hk2 j]

/-! ### Cycle pairing and homology descent -/

private def pairFun (m : ℕ) (b : Fin m → C3) : Fin (2 * m) → C3 :=
  fun idx => if idx.val % 2 = 0 then genC3 else b ⟨idx.val / 2, by omega⟩

private def gammaSum (m : ℕ) (f : (Fin (2 * m) → C3) → ℤ) : ℤ :=
  ∑ b : Fin m → C3, f (pairFun m b)

private def finSuccEquiv (m : ℕ) (A : Type) : (A × (Fin m → A)) ≃ (Fin (m + 1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · ext i; simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private def finSnocEquiv (m : ℕ) (A : Type) : ((Fin m → A) × A) ≃ (Fin (m + 1) → A) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last m))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; simp
    · simp
  right_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma u2_gen_sum : ∑ b : C3, u2 ![genC3, b] = 1 := by decide
private lemma u2_gen_inv_sum : ∑ b : C3, u2 ![genC3⁻¹, b⁻¹] = 2 := by decide

private lemma pairFun_cons (m : ℕ) (b0 : C3) (rest : Fin m → C3) (i : Fin (2 * m + 2)) :
    pairFun (m + 1) (Fin.cons b0 rest) i =
      (Fin.cons (α := fun _ => C3) genC3 (Fin.cons (α := fun _ => C3) b0 (pairFun m rest))) i := by
  refine Fin.cases ?_ ?_ i
  · simp [pairFun]
  · intro i1
    refine Fin.cases ?_ ?_ i1
    · simp only [Fin.cons_succ, Fin.cons_zero, pairFun, Fin.val_succ, Fin.val_zero]
      norm_num
    · intro i2
      simp only [Fin.cons_succ, pairFun, Fin.val_succ]
      have hmod : (i2.val + 1 + 1) % 2 = i2.val % 2 := by omega
      have hdiv : (i2.val + 1 + 1) / 2 = i2.val / 2 + 1 := by omega
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · have hs : (⟨(i2.val + 1 + 1) / 2, by omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨i2.val / 2, by omega⟩ := by
          ext; simp [hdiv]
        rw [hs, Fin.cons_succ]

private lemma gammaSum_alpha (m : ℕ) : gammaSum (m + 1) (alpha m) = 1 := by
  induction m with
  | zero =>
    simp only [gammaSum, alpha]
    rw [← Fintype.sum_equiv (finSuccEquiv 0 C3)
        (fun p => u2 (pairFun 1 (finSuccEquiv 0 C3 p)))
        (fun b => u2 (pairFun 1 b)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have huniq : ∀ g : C3 → ℤ, (∑ b0 : C3, ∑ x : Fin 0 → C3, g b0) = ∑ b0 : C3, g b0 := by
      intro g; simp
    have hpf : ∀ b0 : C3, ∀ x : Fin 0 → C3, pairFun 1 (finSuccEquiv 0 C3 (b0, x)) = ![genC3, b0] := by
      intro b0 x; ext i; fin_cases i <;> simp [pairFun, finSuccEquiv]
    simp_rw [hpf]
    rw [huniq]
    exact u2_gen_sum
  | succ m ih =>
    simp only [gammaSum] at ih ⊢
    rw [← Fintype.sum_equiv (finSuccEquiv (m + 1) C3)
        (fun p => alpha (m + 1) (pairFun (m + 2) (finSuccEquiv (m + 1) C3 p)))
        (fun b => alpha (m + 1) (pairFun (m + 2) b)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ b0 : C3, ∀ rest : Fin (m + 1) → C3,
        alpha (m + 1) (pairFun (m + 2) (finSuccEquiv (m + 1) C3 (b0, rest))) =
          u2 ![genC3, b0] * alpha m (pairFun (m + 1) rest) := by
      intro b0 rest
      simp only [alpha, cup, finSuccEquiv, Equiv.coe_fn_mk]
      have hL : (fun i : Fin 2 => pairFun (m + 2) (Fin.cons b0 rest)
          (Fin.cast (by omega) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 (2 * (m + 1)))⟩)) =
          ![genC3, b0] := by
        ext i
        fin_cases i
        · simp [pairFun]
        · simp only [pairFun, Fin.val_cast]
          norm_num
      have hR : (fun j : Fin (2 * (m + 1)) => pairFun (m + 2) (Fin.cons b0 rest)
          (Fin.cast (by omega) ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩)) =
          pairFun (m + 1) rest := by
        ext j
        simp only [pairFun, Fin.val_cast]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; omega
        · exfalso; omega
        · have hs : (⟨(2 + j.val) / 2, by omega⟩ : Fin (m + 2)) =
              Fin.succ ⟨j.val / 2, by omega⟩ := by
            ext; simp
          rw [hs, Fin.cons_succ]
      rw [hL, hR]
    simp_rw [hterm, ← Finset.mul_sum, ih, mul_one]
    exact u2_gen_sum

private lemma gammaSum_alpha_inv (m : ℕ) :
    gammaSum (m + 1) (fun x => alpha m (fun j => (x j)⁻¹)) = 2 ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [gammaSum, alpha]
    rw [← Fintype.sum_equiv (finSuccEquiv 0 C3)
        (fun p => u2 (fun j => (pairFun 1 (finSuccEquiv 0 C3 p) j)⁻¹))
        (fun b => u2 (fun j => (pairFun 1 b j)⁻¹)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have huniq : ∀ g : C3 → ℤ, (∑ b0 : C3, ∑ x : Fin 0 → C3, g b0) = ∑ b0 : C3, g b0 := by
      intro g; simp
    have hpf : ∀ b0 : C3, ∀ x : Fin 0 → C3,
        (fun j => (pairFun 1 (finSuccEquiv 0 C3 (b0, x)) j)⁻¹) = ![genC3⁻¹, b0⁻¹] := by
      intro b0 x; ext i; fin_cases i <;> simp [pairFun, finSuccEquiv]
    simp_rw [hpf]
    rw [huniq]
    simpa using u2_gen_inv_sum
  | succ m ih =>
    simp only [gammaSum] at ih ⊢
    rw [← Fintype.sum_equiv (finSuccEquiv (m + 1) C3)
        (fun p => alpha (m + 1) (fun j => (pairFun (m + 2) (finSuccEquiv (m + 1) C3 p) j)⁻¹))
        (fun b => alpha (m + 1) (fun j => (pairFun (m + 2) b j)⁻¹)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ b0 : C3, ∀ rest : Fin (m + 1) → C3,
        alpha (m + 1) (fun j => (pairFun (m + 2) (finSuccEquiv (m + 1) C3 (b0, rest)) j)⁻¹) =
          u2 ![genC3⁻¹, b0⁻¹] * alpha m (fun j => (pairFun (m + 1) rest j)⁻¹) := by
      intro b0 rest
      simp only [alpha, cup, finSuccEquiv, Equiv.coe_fn_mk]
      have hL : (fun i : Fin 2 => (pairFun (m + 2) (Fin.cons b0 rest)
          (Fin.cast (by omega) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 (2 * (m + 1)))⟩))⁻¹) =
          ![genC3⁻¹, b0⁻¹] := by
        ext i
        fin_cases i
        · simp [pairFun]
        · simp only [pairFun, Fin.val_cast]
          norm_num
      have hR : (fun j : Fin (2 * (m + 1)) => (pairFun (m + 2) (Fin.cons b0 rest)
          (Fin.cast (by omega) ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩))⁻¹) =
          (fun j => (pairFun (m + 1) rest j)⁻¹) := by
        ext j
        congr 1
        simp only [pairFun, Fin.val_cast]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; omega
        · exfalso; omega
        · have hs : (⟨(2 + j.val) / 2, by omega⟩ : Fin (m + 2)) =
              Fin.succ ⟨j.val / 2, by omega⟩ := by
            ext; simp
          rw [hs, Fin.cons_succ]
      rw [hL, hR]
    simp_rw [hterm, ← Finset.mul_sum, ih, ← Finset.sum_mul, u2_gen_inv_sum]
    ring

private def coordLeftMulEquiv {m : ℕ} (r : Fin m) (c : C3) : (Fin m → C3) ≃ (Fin m → C3) where
  toFun b := Function.update b r (c * b r)
  invFun b := Function.update b r (c⁻¹ * b r)
  left_inv b := by
    ext i
    by_cases hi : i = r <;> simp [hi, ← mul_assoc]
  right_inv b := by
    ext i
    by_cases hi : i = r <;> simp [hi, ← mul_assoc]

private def coordRightMulEquiv {m : ℕ} (r : Fin m) (c : C3) : (Fin m → C3) ≃ (Fin m → C3) where
  toFun b := Function.update b r (b r * c)
  invFun b := Function.update b r (b r * c⁻¹)
  left_inv b := by
    ext i
    by_cases hi : i = r <;> simp [hi, mul_assoc]
  right_inv b := by
    ext i
    by_cases hi : i = r <;> simp [hi, mul_assoc]

private lemma gammaSum_dTriv_mod_three (m : ℕ) (f : (Fin (2 * m + 1) → C3) → ℤ) :
    (gammaSum (m + 1) (fun g => dTriv (2 * m + 1) f (fun i => g (Fin.cast (by omega) i))) : ZMod 3) = 0 := by
  have hd : gammaSum (m + 1) (fun g => dTriv (2 * m + 1) f (fun i => g (Fin.cast (by omega) i))) =
      (∑ b : Fin (m + 1) → C3, f (fun i => pairFun (m + 1) b ⟨i.val + 1, by omega⟩)) +
      ∑ j : Fin (2 * m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) j).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) := by
    simp only [gammaSum, dTriv]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have hsplit : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    let term : Fin ((2 * m + 1) + 1) → ℤ :=
      fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) * ∑ b : Fin (m + 1) → C3,
        f (j.contractNth (· * ·) (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))
    have heq0 : (∑ j : Fin ((2 * m + 1) + 1), term j) =
        ∑ j : Fin (2 * m + 2), term (finCongr hsplit j) :=
      (Fintype.sum_equiv (finCongr hsplit) (fun j => term (finCongr hsplit j)) term
        (fun _ => rfl)).symm
    change (∑ j : Fin ((2 * m + 1) + 1), ∑ b : Fin (m + 1) → C3,
        (-1 : ℤ) ^ ((j : ℕ) + 1) * f (j.contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) = _
    have heq1 : (∑ j : Fin ((2 * m + 1) + 1), ∑ b : Fin (m + 1) → C3,
        (-1 : ℤ) ^ ((j : ℕ) + 1) * f (j.contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) =
        ∑ j : Fin ((2 * m + 1) + 1), term j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      rw [Finset.mul_sum]
    rw [heq1, heq0]
    rfl
  rw [hd]
  have hj0 :
      (∑ b : Fin (m + 1) → C3, f (fun i => pairFun (m + 1) b ⟨i.val + 1, by omega⟩)) +
      (-1 : ℤ) ^ ((0 : Fin (2 * m + 2)).val + 1) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (0 : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) = 0 := by
    have h0eq' :
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (0 : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) =
        ∑ b : Fin (m + 1) → C3, f (fun i => pairFun (m + 1) b ⟨i.val + 1, by omega⟩) := by
      refine (Fintype.sum_equiv (coordLeftMulEquiv 0 genC3⁻¹)
          (fun b => f (fun i => pairFun (m + 1) b ⟨i.val + 1, by omega⟩))
          (fun b => f ((Fin.cast (by omega) (0 : Fin (2 * m + 2))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) ?_).symm
      intro b
      symm
      congr 1
      funext i
      by_cases hi0 : i.val = 0
      · rw [contractNth_eq _ _ _ _ (by simp [hi0])]
        simp only [pairFun, Fin.val_cast, Fin.val_castSucc, Fin.val_succ, hi0,
          coordLeftMulEquiv, Equiv.coe_fn_mk]
        norm_num
        have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0, Function.update_self, mul_inv_cancel_left]
      · have h0val : (Fin.cast (by omega : 2 * m + 2 = 2 * m + 1 + 1) (0 : Fin (2 * m + 2))).val = 0 := rfl
        rw [contractNth_gt _ _ _ _ (by rw [h0val]; omega)]
        simp only [pairFun, Fin.val_cast, Fin.val_succ, coordLeftMulEquiv, Equiv.coe_fn_mk]
        split_ifs with hp
        · rfl
        · have hlti := i.isLt
          have hne : (⟨(i.val + 1) / 2, by omega⟩ : Fin (m + 1)) ≠ 0 := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          simp [Function.update_of_ne hne]
    rw [h0eq']
    simp
  have hsplit_sum :
      ∑ j : Fin (2 * m + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) j).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) =
      ((-1 : ℤ) ^ ((0 : Fin (2 * m + 2)).val + 1) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (0 : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) +
      (∑ r : Fin m,
        ((-1 : ℤ) ^ (2 * r.val + 2) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) +
         (-1 : ℤ) ^ (2 * r.val + 3) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))))) +
      ((-1 : ℤ) ^ (2 * m + 2) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) := by
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_castSucc]
    rw [← add_assoc]
    congr 1
    · congr 1
      · have hpair : ∀ (gTerm : Fin (2 * m) → ℤ),
            (∑ k : Fin (2 * m), gTerm k) =
              ∑ r : Fin m, (gTerm ⟨2 * r.val, by omega⟩ + gTerm ⟨2 * r.val + 1, by omega⟩) := by
          intro gTerm
          have heq : m * 2 = 2 * m := mul_comm m 2
          rw [← Fintype.sum_equiv (finCongr heq)
              (fun x => gTerm (finCongr heq x)) gTerm (fun _ => rfl)]
          rw [← Fintype.sum_equiv (finProdFinEquiv (m := m) (n := 2))
              (fun x => gTerm (finCongr heq (finProdFinEquiv x)))
              (fun x => gTerm (finCongr heq x)) (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_two]
          congr 1 <;> (congr 1; ext; simp [finProdFinEquiv, finCongr]; try omega)
        refine (hpair (fun k => (-1 : ℤ) ^ ((k.castSucc.succ : ℕ) + 1) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) k.castSucc.succ).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))))).trans ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Fin.val_castSucc, Fin.val_succ]
        congr 1
  have hmid : ∀ r : Fin m,
      (-1 : ℤ) ^ (2 * r.val + 2) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) +
      (-1 : ℤ) ^ (2 * r.val + 3) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) = 0 := by
    intro r
    have hr : r.val < m := r.isLt
    let mid : (Fin (m + 1) → C3) → (Fin (2 * m + 1) → C3) := fun b i =>
      if i.val < 2 * r.val + 1 then pairFun (m + 1) b ⟨i.val, by omega⟩
      else if i.val = 2 * r.val + 1 then b r.castSucc
      else pairFun (m + 1) b ⟨i.val + 1, by omega⟩
    have hL :
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) =
        ∑ b : Fin (m + 1) → C3, f (mid b) := by
      refine Fintype.sum_equiv (coordRightMulEquiv r.castSucc genC3) _ (fun b => f (mid b)) ?_
      intro b
      congr 1
      ext i
      rcases lt_trichotomy i.val (2 * r.val + 1) with h1 | h2 | h3
      · rw [contractNth_lt _ _ _ _ (by simp; omega)]
        simp only [mid, if_pos h1, pairFun, Fin.val_cast, Fin.val_castSucc, coordRightMulEquiv, Equiv.coe_fn_mk]
        split_ifs with hp
        · rfl
        · have hne : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) ≠ r.castSucc := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp [Function.update_of_ne hne]
      · rw [contractNth_eq _ _ _ _ (by simp; omega)]
        simp only [mid, if_neg (by omega : ¬ i.val < 2 * r.val + 1), if_pos h2, pairFun,
          Fin.val_cast, Fin.val_castSucc, Fin.val_succ, coordRightMulEquiv, Equiv.coe_fn_mk]
        split_ifs <;> try (exfalso; omega)
        have hidx : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) = r.castSucc := by
          ext; simp; omega
        rw [hidx, Function.update_self]
      · rw [contractNth_gt _ _ _ _ (by simp; omega)]
        simp only [mid, if_neg (by omega : ¬ i.val < 2 * r.val + 1), if_neg (by omega : i.val ≠ 2 * r.val + 1),
          pairFun, Fin.val_cast, Fin.val_succ, coordRightMulEquiv, Equiv.coe_fn_mk]
        split_ifs with hp
        · rfl
        · have hne : (⟨(i.val + 1) / 2, by omega⟩ : Fin (m + 1)) ≠ r.castSucc := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp [Function.update_of_ne hne]
    have hR :
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) =
        ∑ b : Fin (m + 1) → C3, f (mid b) := by
      refine Fintype.sum_equiv (coordLeftMulEquiv r.succ genC3) _ (fun b => f (mid b)) ?_
      intro b
      congr 1
      ext i
      rcases lt_trichotomy i.val (2 * r.val + 2) with h1 | h2 | h3
      · rw [contractNth_lt _ _ _ _ (by simp; omega)]
        by_cases hlt : i.val < 2 * r.val + 1
        · simp only [mid, if_pos hlt, pairFun, Fin.val_cast, Fin.val_castSucc, coordLeftMulEquiv, Equiv.coe_fn_mk]
          split_ifs with hp
          · rfl
          · have hne : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) ≠ r.succ := by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega
            simp [Function.update_of_ne hne]
        · have hi : i.val = 2 * r.val + 1 := by omega
          simp only [mid, if_neg hlt, if_pos hi, pairFun, Fin.val_cast, Fin.val_castSucc,
            coordLeftMulEquiv, Equiv.coe_fn_mk]
          split_ifs with hp
          · exfalso; omega
          · have hidx : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) = r.castSucc := by
              ext; simp; omega
            have hne : r.castSucc ≠ r.succ := by
              intro h; have hv := congrArg Fin.val h; simp at hv
            rw [hidx, Function.update_of_ne hne]
      · rw [contractNth_eq _ _ _ _ (by simp; exact h2)]
        have hn1 : ¬ i.val < 2 * r.val + 1 := by omega
        have hn2 : i.val ≠ 2 * r.val + 1 := by omega
        dsimp only [mid]
        rw [if_neg hn1, if_neg hn2]
        simp only [pairFun, Fin.val_cast, Fin.val_castSucc, Fin.val_succ, h2,
          coordLeftMulEquiv, Equiv.coe_fn_mk]
        split_ifs <;> try (exfalso; omega)
        have hidx : (⟨(2 * r.val + 2 + 1) / 2, by omega⟩ : Fin (m + 1)) = r.succ := by
          ext; simp; omega
        rw [hidx, Function.update_self]
      · rw [contractNth_gt _ _ _ _ (by simp; exact h3)]
        simp only [mid, if_neg (by omega : ¬ i.val < 2 * r.val + 1), if_neg (by omega : i.val ≠ 2 * r.val + 1),
          pairFun, Fin.val_cast, Fin.val_succ, coordLeftMulEquiv, Equiv.coe_fn_mk]
        split_ifs with hp
        · rfl
        · have hne : (⟨(i.val + 1) / 2, by omega⟩ : Fin (m + 1)) ≠ r.succ := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp [Function.update_of_ne hne]
    rw [hL, hR]
    have hpow : (-1 : ℤ) ^ (2 * r.val + 3) = -((-1 : ℤ) ^ (2 * r.val + 2)) := by
      rw [show 2 * r.val + 3 = (2 * r.val + 2) + 1 by omega, pow_succ]; ring
    rw [hpow]
    ring
  have hlast :
      (∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
        (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) =
      3 * ∑ b' : Fin m → C3, f (fun i : Fin (2 * m + 1) =>
        if h : i.val % 2 = 0 then genC3 else b' ⟨i.val / 2, by have := i.isLt; omega⟩) := by
    rw [← Fintype.sum_equiv (finSnocEquiv m C3)
        (fun p => f ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
          (fun i => pairFun (m + 1) (finSnocEquiv m C3 p) (Fin.cast (by omega) i))))
        (fun b => f ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ b' : Fin m → C3, ∀ bn : C3,
        ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
          (fun i => pairFun (m + 1) (finSnocEquiv m C3 (b', bn)) (Fin.cast (by omega) i))) =
        (fun i : Fin (2 * m + 1) =>
          if h : i.val % 2 = 0 then genC3 else b' ⟨i.val / 2, by have := i.isLt; omega⟩) := by
      intro b' bn
      ext i
      rw [contractNth_lt _ _ _ _ (by simp; omega)]
      simp only [pairFun, Fin.val_cast, Fin.val_castSucc, finSnocEquiv, Equiv.coe_fn_mk]
      split_ifs with hp
      · rfl
      · have hltm : i.val / 2 < m := by have := i.isLt; omega
        simp [Fin.snoc, hltm]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card C3 = 3 := by decide
    rw [hcard, Finset.mul_sum]
    simp
  rw [hsplit_sum]
  have hzero_mid :
      (∑ r : Fin m,
        ((-1 : ℤ) ^ (2 * r.val + 2) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) +
         (-1 : ℤ) ^ (2 * r.val + 3) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (⟨2 * r.val + 2, by omega⟩ : Fin (2 * m + 2))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))))) = 0 :=
    Finset.sum_eq_zero fun r _ => hmid r
  rw [hzero_mid]
  have hcollapse :
      (∑ b : Fin (m + 1) → C3, f (fun i => pairFun (m + 1) b ⟨i.val + 1, by omega⟩)) +
        (((-1 : ℤ) ^ ((0 : Fin (2 * m + 2)).val + 1) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (0 : Fin (2 * m + 2))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) +
         0 +
         (-1 : ℤ) ^ (2 * m + 2) *
          ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
            (fun i => pairFun (m + 1) b (Fin.cast (by omega) i)))) =
      (-1 : ℤ) ^ (2 * m + 2) *
        ∑ b : Fin (m + 1) → C3, f ((Fin.cast (by omega) (Fin.last (2 * m + 1))).contractNth (· * ·)
          (fun i => pairFun (m + 1) b (Fin.cast (by omega) i))) := by
    linarith [hj0]
  rw [hcollapse, hlast]
  push_cast
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, mul_zero]

private def gammaLin (k : ℕ) : ((Fin (4 * k) → C3) → ℤ) →ₗ[ℤ] ZMod 3 where
  toFun f := (gammaSum (2 * k) (fun g => f (fun j => g (Fin.cast (by omega) j))) : ZMod 3)
  map_add' f g := by simp [gammaSum, Finset.sum_add_distrib]
  map_smul' c f := by simp [gammaSum, ← Finset.mul_sum]

end OMA.P_mo_314446

open CategoryTheory OMA.S_mo_314446 OMA.P_mo_314446

theorem OMA.solution : type_of% @OMA.S_mo_314446.main := by
  intro i hi k hk
  let A := Rep.trivial ℤ S3 ℤ
  let B := Rep.trivial ℤ C3 ℤ
  let CA := groupCohomology.inhomogeneousCochains A
  let CB := groupCohomology.inhomogeneousCochains B
  let n := 4 * k
  let m := 2 * k - 1
  have hm : 2 * (m + 1) = n := by omega
  have hm' : 2 * m + 1 + 1 = n := by omega
  let αn : (Fin n → C3) → ℤ := fun g => alpha m (fun j => g (Fin.cast hm j))
  have hαn : ∀ x : Fin (n + 1) → C3, dTriv n αn x = 0 := by
    intro x
    have hd := dTriv_alpha m (fun j => x (Fin.cast (by omega) j))
    convert hd using 1
    simp only [dTriv, αn]
    congr 1
    let term : Fin (n + 1) → ℤ :=
      fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) * alpha m (fun idx => (j.contractNth (· * ·) x) (Fin.cast hm idx))
    have heq0 : (∑ j : Fin (n + 1), term j) =
        ∑ j : Fin (2 * (m + 1) + 1), term (finCongr (by omega : 2 * (m + 1) + 1 = n + 1) j) :=
      (Fintype.sum_equiv (finCongr (by omega : 2 * (m + 1) + 1 = n + 1))
        (fun j => term (finCongr (by omega : 2 * (m + 1) + 1 = n + 1) j)) term (fun _ => rfl)).symm
    change (∑ j : Fin (n + 1), term j) = _
    rw [heq0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term, finCongr]
    congr 1
  let z : (Fin n → S3) → ℤ := cor i n αn
  have hz : CA.d n (n + 1) z = 0 := by
    ext g
    have hdg := dTriv_cor hi n αn hαn g
    have htriv := d_inhomogeneous_trivial (G := S3) n z g
    change (CA.d n (n + 1) z) g = 0
    have hd_eq : (CA.d n (n + 1) z) g =
        (inhomogeneousCochains.d A n z) g := by
      simp [CA, groupCohomology.inhomogeneousCochains]
    rw [hd_eq]
    exact htriv.trans hdg
  let zLin : ℤ →ₗ[ℤ] ((Fin n → S3) → ℤ) :=
    { toFun := fun c => c • z
      map_add' := fun a b => add_smul a b z
      map_smul' := fun r a => mul_smul r a z }
  let zHom : ModuleCat.of ℤ ℤ ⟶ CA.X n := ModuleCat.ofHom zLin
  have hzHom_next : zHom ≫ CA.d n ((ComplexShape.up ℕ).next n) = 0 := by
    by_cases hrel : (ComplexShape.up ℕ).Rel n ((ComplexShape.up ℕ).next n)
    · have hnext : (ComplexShape.up ℕ).next n = n + 1 := hrel.symm
      rw [hnext]
      ext c
      simp only [CategoryTheory.comp_apply, zHom, zLin, ModuleCat.hom_ofHom, LinearMap.coe_mk,
        AddHom.coe_mk, map_smul, hz, smul_zero]
      rfl
    · rw [CA.shape n ((ComplexShape.up ℕ).next n) hrel, CategoryTheory.Limits.comp_zero]
  let zc : CA.cycles n := (CA.liftCycles zHom ((ComplexShape.up ℕ).next n) rfl hzHom_next) (1 : ℤ)
  have hzc : CA.iCycles n zc = z := by
    change (CA.liftCycles zHom ((ComplexShape.up ℕ).next n) rfl hzHom_next ≫ CA.iCycles n) (1 : ℤ) = z
    rw [CA.liftCycles_i]
    simp [zHom, zLin]
  let evalMor : CB.X n ⟶ ModuleCat.of ℤ (ZMod 3) := ModuleCat.ofHom (gammaLin k)
  have heval_d : ∀ j : ℕ, (ComplexShape.up ℕ).Rel j n → CB.d j n ≫ evalMor = 0 := by
    intro j hrel
    have hj : j = 2 * m + 1 := by
      change j + 1 = n at hrel
      omega
    subst hj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (f : (Fin (2 * m + 1) → C3) → ℤ)
    change evalMor (CB.d (2 * m + 1) n f) = 0
    simp only [evalMor, ModuleCat.hom_ofHom, gammaLin, LinearMap.coe_mk, AddHom.coe_mk]
    have htriv : ∀ g : Fin (2 * m + 2) → C3,
        (CB.d (2 * m + 1) n f) (fun idx => g (Fin.cast (by omega) idx)) =
          dTriv (2 * m + 1) f (fun idx => g (Fin.cast (by omega) idx)) := by
      intro g
      have h' : CB.d (2 * m + 1) n =
          inhomogeneousCochains.d B (2 * m + 1) ≫ eqToHom (by rw [hm']) := by
        dsimp only [CB, groupCohomology.inhomogeneousCochains, CochainComplex.of, CochainComplex.of.d]
        rw [dif_pos hm']
      have heqToHom : ∀ {a b : ℕ} (h : CB.X a = CB.X b) (hab : a = b) (φ : CB.X a)
          (x : Fin b → C3), (eqToHom h φ) x = φ (fun idx => x (Fin.cast hab idx)) := by
        intro a b h hab φ x
        subst hab
        simp
      rw [h', CategoryTheory.comp_apply, heqToHom _ hm']
      exact d_inhomogeneous_trivial (G := C3) (2 * m + 1) f (fun idx => g (Fin.cast (by omega) idx))
    have hmod := gammaSum_dTriv_mod_three m f
    have hm2 : m + 1 = 2 * k := by omega
    have hEq :
        (gammaSum (2 * k) (fun g => (CB.d (2 * m + 1) n f) (fun idx => g (Fin.cast (by omega) idx))) : ZMod 3) =
        (gammaSum (m + 1) (fun g => dTriv (2 * m + 1) f (fun idx => g (Fin.cast (by omega) idx))) : ZMod 3) := by
      congr 1
      simp only [gammaSum]
      refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => C3) (finCongr hm2))
          (fun b => dTriv (2 * m + 1) f (fun idx => pairFun (m + 1) b (Fin.cast (by omega) idx)))
          (fun b => (CB.d (2 * m + 1) n f) (fun idx => pairFun (2 * k) b (Fin.cast (by omega) idx))) ?_).symm
      intro b
      rw [← htriv (pairFun (m + 1) b)]
      congr 1
    rw [hEq, hmod]
  have hzero : (CB.sc n).toCycles ≫ ((CB.sc n).iCycles ≫ evalMor) = 0 := by
    erw [← Category.assoc, ShortComplex.toCycles_i]
    change CB.d ((ComplexShape.up ℕ).prev n) n ≫ evalMor = 0
    by_cases hrel : (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev n) n
    · exact heval_d _ hrel
    · rw [CB.shape _ _ hrel, CategoryTheory.Limits.zero_comp]
  let hEval : groupCohomology B n ⟶ ModuleCat.of ℤ (ZMod 3) :=
    (CB.sc n).descHomology ((CB.sc n).iCycles ≫ evalMor) hzero
  intro hmap_zero
  let φ := groupCohomology.cochainsMap (A := A) (B := B) i (𝟙 _)
  have hnat : CA.homologyπ n ≫ groupCohomology.map (A := A) i (𝟙 _) n =
      HomologicalComplex.cyclesMap φ n ≫ CB.homologyπ n :=
    HomologicalComplex.homologyπ_naturality φ n
  have hdesc : CB.homologyπ n ≫ hEval = (CB.sc n).iCycles ≫ evalMor :=
    ShortComplex.π_descHomology (CB.sc n) ((CB.sc n).iCycles ≫ evalMor) hzero
  have h1 : (CA.homologyπ n ≫ groupCohomology.map (A := A) i (𝟙 _) n ≫ hEval) zc = 0 := by
    rw [hmap_zero]
    erw [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
    rfl
  have h2 : (CA.homologyπ n ≫ groupCohomology.map (A := A) i (𝟙 _) n ≫ hEval) zc = (2 : ZMod 3) := by
    erw [← Category.assoc, hnat, Category.assoc, hdesc, ← Category.assoc,
      HomologicalComplex.cyclesMap_i, Category.assoc]
    rw [CategoryTheory.comp_apply]
    erw [hzc]
    have hphi : (φ.f n z) = fun x => z (fun j => i (x j)) := by
      ext x
      simp [φ, groupCohomology.cochainsMap]
      rfl
    change evalMor (φ.f n z) = (2 : ZMod 3)
    rw [hphi]
    simp only [evalMor, ModuleCat.hom_ofHom, gammaLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hcomp : (fun g : Fin (2 * (2 * k)) → C3 => z (fun j => i (g (Fin.cast (by omega) j)))) =
        fun g => αn (fun j => g (Fin.cast (by omega) j)) +
          αn (fun j => (g (Fin.cast (by omega) j))⁻¹) := by
      ext g
      exact cor_comp_i hi n αn (fun j => g (Fin.cast (by omega) j))
    rw [hcomp]
    have hm2 : m + 1 = 2 * k := by omega
    have hsum_add :
        gammaSum (2 * k) (fun g => αn (fun j => g (Fin.cast (by omega) j)) +
            αn (fun j => (g (Fin.cast (by omega) j))⁻¹)) =
          gammaSum (m + 1) (alpha m) +
            gammaSum (m + 1) (fun x => alpha m (fun j => (x j)⁻¹)) := by
      simp only [gammaSum, αn]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => C3) (finCongr hm2))
            (fun (b : Fin (m + 1) → C3) => alpha m (pairFun (m + 1) b))
            (fun (b : Fin (2 * k) → C3) => alpha m (fun j => pairFun (2 * k) b (Fin.cast (by omega) (Fin.cast hm j)))) ?_).symm
        intro b; congr 1
      · refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => C3) (finCongr hm2))
            (fun (b : Fin (m + 1) → C3) => alpha m (fun j => (pairFun (m + 1) b j)⁻¹))
            (fun (b : Fin (2 * k) → C3) => alpha m (fun j => (pairFun (2 * k) b (Fin.cast (by omega) (Fin.cast hm j)))⁻¹)) ?_).symm
        intro b; congr 1
    rw [hsum_add, gammaSum_alpha, gammaSum_alpha_inv]
    push_cast
    have h2pow : ((2 : ZMod 3) ^ (m + 1)) = 1 := by
      rw [hm2, pow_mul, show ((2 : ZMod 3) ^ 2) = 1 from by decide, one_pow]
    rw [h2pow]
    norm_num
  rw [h1] at h2
  exact absurd h2.symm (by decide)
