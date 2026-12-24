import OMAStatements.S_mo_211035
import Mathlib

open Complex
open OMA.S_mo_211035

private lemma norm_stdAddChar {c : ℕ} [NeZero c] (x : ZMod c) :
    ‖ZMod.stdAddChar (N := c) x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma conj_stdAddChar {c : ℕ} [NeZero c] (x : ZMod c) :
    starRingEnd ℂ (ZMod.stdAddChar (N := c) x) = ZMod.stdAddChar (N := c) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  have hx : x = ((x.val : ℕ) : ZMod c) := (ZMod.natCast_zmod_val x).symm
  have hr : ((ZMod.toCircle ((-(x.val : ℤ) : ℤ) : ZMod c) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((-(x.val : ℤ) : ℤ) : ℂ) / (c : ℂ)) :=
    ZMod.toCircle_intCast (N := c) (-(x.val : ℤ))
  have harg : -((x.val : ℕ) : ZMod c) = ((-(x.val : ℤ) : ℤ) : ZMod c) := by push_cast; ring
  rw [hx, ZMod.toCircle_natCast, harg, hr, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    Int.cast_neg, Int.cast_natCast]
  ring

private lemma sum_stdAddChar_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ x : ZMod p, ZMod.stdAddChar (N := p) (a * x)) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · rw [if_neg ha]
    have hmul : (∑ x : ZMod p, ZMod.stdAddChar (N := p) (a * x)) =
        ∑ y : ZMod p, ZMod.stdAddChar (N := p) y := by
      refine Finset.sum_nbij' (fun x ↦ a * x) (fun y ↦ a⁻¹ * y)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun x _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul])
        (fun y _ ↦ by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])
        (fun _ _ ↦ rfl)
    rw [hmul]
    have hne : ZMod.stdAddChar (N := p) (1 : ZMod p) ≠ 1 := by
      intro h1
      have hprim := ZMod.isPrimitive_stdAddChar p
      have htrivial : ZMod.stdAddChar (N := p) = 1 := by
        ext x
        rw [show x = ((x.val : ℕ) : ZMod p) from (ZMod.natCast_zmod_val x).symm]
        have : ∀ k : ℕ, ZMod.stdAddChar (N := p) (k : ZMod p) = 1 := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, h1, mul_one]
        exact this x.val
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hbad : ZMod.stdAddChar (N := p) (1 : ZMod p) = 1 := h1
      have hne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
      exact hne0 (by
        rw [ZMod.stdAddChar_apply, show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp,
          ZMod.toCircle_intCast] at hbad
        rw [Complex.exp_eq_one_iff] at hbad
        obtain ⟨k, hk⟩ := hbad
        have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by
          push_cast at hk
          field_simp [hp_ne] at hk
          rw [mul_comm] at hk
          exact hk
        have heqz : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast heq
        have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
        have := Int.le_of_dvd one_pos hdvd
        omega)
    have hshift : ZMod.stdAddChar (N := p) (1 : ZMod p) *
        (∑ y : ZMod p, ZMod.stdAddChar (N := p) y) =
        ∑ y : ZMod p, ZMod.stdAddChar (N := p) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun y ↦ 1 + y) (fun z ↦ z - 1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun y _ ↦ by ring) (fun z _ ↦ by ring)
        (fun y _ ↦ (AddChar.map_add_eq_mul _ 1 y).symm)
    have h0 : (ZMod.stdAddChar (N := p) (1 : ZMod p) - 1) *
        (∑ y : ZMod p, ZMod.stdAddChar (N := p) y) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

private lemma sum_units_stdAddChar_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ u : (ZMod p)ˣ, ZMod.stdAddChar (N := p) (a * (u : ZMod p))) =
      if a = 0 then (p : ℂ) - 1 else -1 := by
  have hall := sum_stdAddChar_mul a
  have hsplit : (∑ x : ZMod p, ZMod.stdAddChar (N := p) (a * x)) =
      ZMod.stdAddChar (N := p) (a * 0) +
        ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (N := p) (a * (u : ZMod p)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    refine Finset.sum_nbij'
      (fun x ↦ if hx : x = 0 then (1 : (ZMod p)ˣ) else Units.mk0 x hx)
      (fun u ↦ (u : ZMod p))
      (fun x hx ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun x hx ↦ by
        have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hne])
      (fun u _ ↦ by simp [u.ne_zero])
      (fun x hx ↦ by
        have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hne])
  rw [hsplit, mul_zero, AddChar.map_zero_eq_one] at hall
  split_ifs with ha
  · rw [if_pos ha] at hall; linear_combination hall
  · rw [if_neg ha] at hall; linear_combination hall

private lemma ramanujan_eval (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    kloosterman p m 0 = if m = 0 then (p : ℂ) - 1 else -1 := by
  unfold kloosterman
  simp only [zero_mul, add_zero]
  exact sum_units_stdAddChar_mul m

private lemma kloosterman_real {c : ℕ} [NeZero c] (m n : ZMod c) :
    starRingEnd ℂ (kloosterman c m n) = kloosterman c m n := by
  unfold kloosterman
  rw [map_sum]
  simp_rw [conj_stdAddChar]
  refine Finset.sum_nbij' (fun a : (ZMod c)ˣ ↦ -a) (fun b : (ZMod c)ˣ ↦ -b)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ neg_neg a) (fun b _ ↦ neg_neg b)
    (fun a _ ↦ ?_)
  congr 1
  simp only [Units.val_neg, inv_neg]
  ring

private lemma kloosterman_cov (p : ℕ) [Fact p.Prime] (n₁ n₂ : ZMod p) :
    (∑ m : ZMod p, kloosterman p m n₁ * kloosterman p m n₂) =
      (p : ℂ) * (if n₁ = n₂ then (p : ℂ) - 1 else -1) := by
  unfold kloosterman
  calc ∑ m : ZMod p,
        (∑ a : (ZMod p)ˣ, ZMod.stdAddChar (N := p) (m * (a : ZMod p) + n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p))) *
        (∑ b : (ZMod p)ˣ, ZMod.stdAddChar (N := p) (m * (b : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)))
      = ∑ m : ZMod p, ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
          ZMod.stdAddChar (N := p) (m * ((a : ZMod p) + (b : ZMod p))) *
            ZMod.stdAddChar (N := p) (n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1; ring
    _ = ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
          (∑ m : ZMod p, ZMod.stdAddChar (N := p) (((a : ZMod p) + (b : ZMod p)) * m)) *
            ZMod.stdAddChar (N := p) (n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_comm m]
    _ = ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
          (if (a : ZMod p) + (b : ZMod p) = 0 then (p : ℂ) else 0) *
            ZMod.stdAddChar (N := p) (n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
          simp_rw [sum_stdAddChar_mul]
    _ = ∑ a : (ZMod p)ˣ,
          (p : ℂ) * ZMod.stdAddChar (N := p) ((n₁ - n₂) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single (-a)]
          · simp only [Units.val_neg, add_neg_cancel, ↓reduceIte, inv_neg]
            congr 2; ring
          · intro b _ hne
            have hne0 : (a : ZMod p) + (b : ZMod p) ≠ 0 := by
              intro h0
              apply hne
              apply Units.ext
              simp only [Units.val_neg]
              linear_combination h0
            rw [if_neg hne0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ (-a)) h
    _ = (p : ℂ) * ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (N := p) ((n₁ - n₂) * (u : ZMod p)) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_nbij' (fun a : (ZMod p)ˣ ↦ a⁻¹) (fun u : (ZMod p)ˣ ↦ u⁻¹)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ ↦ inv_inv a) (fun u _ ↦ inv_inv u) (fun _ _ ↦ rfl)
    _ = (p : ℂ) * (if n₁ = n₂ then (p : ℂ) - 1 else -1) := by
          rw [sum_units_stdAddChar_mul]
          simp [sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_211035.main := by
  refine ⟨?_, ramanujan_eval, ?_, kloosterman_cov, ?_, ?_, ?_⟩
  · -- 1. Symmetries, reality, trivial bound
    intro c _ m n
    refine ⟨?_, ?_, kloosterman_real m n, ?_⟩
    · unfold kloosterman
      refine Finset.sum_nbij' (fun a : (ZMod c)ˣ ↦ a⁻¹) (fun b : (ZMod c)ˣ ↦ b⁻¹)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ ↦ inv_inv a) (fun b _ ↦ inv_inv b)
        (fun a _ ↦ by rw [inv_inv, add_comm])
    · intro t
      unfold kloosterman
      refine Finset.sum_nbij' (fun a : (ZMod c)ˣ ↦ t * a) (fun b : (ZMod c)ˣ ↦ t⁻¹ * b)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ ↦ by rw [← mul_assoc, inv_mul_cancel, one_mul])
        (fun b _ ↦ by rw [← mul_assoc, mul_inv_cancel, one_mul])
        (fun a _ ↦ ?_)
      congr 1
      simp only [Units.val_mul, mul_inv_rev]
      have ht : ((t : ZMod c) * ((t⁻¹ : (ZMod c)ˣ) : ZMod c)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (t : ZMod c) * m * (a : ZMod c) + n * ((a⁻¹ : (ZMod c)ˣ) : ZMod c)
          = m * ((t : ZMod c) * (a : ZMod c)) +
              ((t : ZMod c) * ((t⁻¹ : (ZMod c)ˣ) : ZMod c)) * (n * ((a⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
              rw [ht, one_mul]; ring
        _ = m * ((t : ZMod c) * (a : ZMod c)) +
              (t : ZMod c) * n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c) * ((t⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
              ring
    · unfold kloosterman
      calc ‖∑ a : (ZMod c)ˣ, ZMod.stdAddChar (N := c) _‖
          ≤ ∑ a : (ZMod c)ˣ, ‖ZMod.stdAddChar (N := c) _‖ := norm_sum_le _ _
        _ = ∑ _a : (ZMod c)ˣ, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ norm_stdAddChar _
        _ = (Fintype.card (ZMod c)ˣ : ℝ) := by simp
        _ = (Nat.totient c : ℝ) := by rw [ZMod.card_units_eq_totient]
  · -- 3. First moment
    intro p _ n
    unfold kloosterman
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    calc ∑ m : ZMod p,
          ZMod.stdAddChar (N := p) (m * (a : ZMod p) + n * ((a⁻¹ : (ZMod p)ˣ) : ZMod p))
        = (∑ m : ZMod p, ZMod.stdAddChar (N := p) ((a : ZMod p) * m)) *
            ZMod.stdAddChar (N := p) (n * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← AddChar.map_add_eq_mul, mul_comm m]
      _ = 0 := by rw [sum_stdAddChar_mul, if_neg a.ne_zero, zero_mul]
  · -- 5. Nonzero-m second moment
    intro p _ n hn
    have hfull := kloosterman_cov p n n
    simp only [↓reduceIte, ← sq] at hfull
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at hfull
    have h0 : kloosterman p 0 n = -1 := by
      have hs : kloosterman p 0 n = kloosterman p n 0 := by
        unfold kloosterman
        exact Finset.sum_nbij' (fun a : (ZMod p)ˣ ↦ a⁻¹) (fun b : (ZMod p)ˣ ↦ b⁻¹)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ ↦ inv_inv a) (fun b _ ↦ inv_inv b)
          (fun a _ ↦ by rw [inv_inv, add_comm])
      rw [hs, ramanujan_eval, if_neg hn]
    rw [h0] at hfull
    linear_combination hfull
  · -- 6. RMS bound
    intro p _ m n
    have hfull := kloosterman_cov p n n
    simp only [↓reduceIte] at hfull
    have hsq : ∀ k : ZMod p,
        kloosterman p k n * kloosterman p k n = ((‖kloosterman p k n‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      have hr : starRingEnd ℂ (kloosterman p k n) = kloosterman p k n := kloosterman_real k n
      calc kloosterman p k n * kloosterman p k n
          = starRingEnd ℂ (kloosterman p k n) * kloosterman p k n := by rw [hr]
        _ = ((Complex.normSq (kloosterman p k n) : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj]
        _ = ((‖kloosterman p k n‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.normSq_eq_norm_sq]
    simp_rw [hsq] at hfull
    have hreal : (∑ k : ZMod p, ‖kloosterman p k n‖ ^ 2) = (p : ℝ) * ((p : ℝ) - 1) := by
      have hc : ((∑ k : ZMod p, ‖kloosterman p k n‖ ^ 2 : ℝ) : ℂ) =
          (((p : ℝ) * ((p : ℝ) - 1) : ℝ) : ℂ) := by
        simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub] using hfull
      exact Complex.ofReal_injective hc
    have hle : ‖kloosterman p m n‖ ^ 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      rw [← hreal]
      exact Finset.single_le_sum (f := fun k : ZMod p ↦ ‖kloosterman p k n‖ ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ m)
    exact Real.le_sqrt_of_sq_le hle
  · -- 7. Twisted multiplicativity (CRT)
    intro c₁ c₂ _ _ hcop m n
    dsimp only
    set u₁ : ZMod c₁ := ((c₂ : ZMod c₁))⁻¹
    set u₂ : ZMod c₂ := ((c₁ : ZMod c₂))⁻¹
    have hc₂_unit : IsUnit (c₂ : ZMod c₁) := (ZMod.isUnit_iff_coprime c₂ c₁).mpr hcop.symm
    have hc₁_unit : IsUnit (c₁ : ZMod c₂) := (ZMod.isUnit_iff_coprime c₁ c₂).mpr hcop
    have hu₁_mul : u₁ * (c₂ : ZMod c₁) = 1 := by
      have := hc₂_unit.unit_spec
      change ((c₂ : ZMod c₁))⁻¹ * (c₂ : ZMod c₁) = 1
      rw [← this, ZMod.inv_coe_unit]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hu₂_mul : u₂ * (c₁ : ZMod c₂) = 1 := by
      have := hc₁_unit.unit_spec
      change ((c₁ : ZMod c₂))⁻¹ * (c₁ : ZMod c₂) = 1
      rw [← this, ZMod.inv_coe_unit]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hsplit_char : ∀ x : ZMod (c₁ * c₂),
        ZMod.stdAddChar (N := c₁ * c₂) x =
          ZMod.stdAddChar (N := c₁) ((x.val : ZMod c₁) * u₁) *
          ZMod.stdAddChar (N := c₂) ((x.val : ZMod c₂) * u₂) := fun x ↦ by
      have hbez : ((u₁.val : ℤ) * (c₂ : ℤ) + (u₂.val : ℤ) * (c₁ : ℤ) : ℤ) ≡ 1 [ZMOD (c₁ * c₂ : ℕ)] := by
        rw [Int.modEq_iff_dvd]
        have h1 : (c₁ : ℤ) ∣ ((u₁.val : ℤ) * (c₂ : ℤ) + (u₂.val : ℤ) * (c₁ : ℤ)) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val, hu₁_mul]; simp
        have h2 : (c₂ : ℤ) ∣ ((u₁.val : ℤ) * (c₂ : ℤ) + (u₂.val : ℤ) * (c₁ : ℤ)) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val, hu₂_mul]; simp
        have hcopZ : IsCoprime (c₁ : ℤ) (c₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have hd := hcopZ.mul_dvd h1 h2
        simpa [Nat.cast_mul, neg_sub] using hd.neg_right
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hbez
      have hc₁_ne : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₁)
      have hc₂_ne : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₂)
      have hrat : (x.val : ℂ) / ((c₁ * c₂ : ℕ) : ℂ) =
          ((x.val : ℂ) * (u₁.val : ℂ)) / (c₁ : ℂ) +
          ((x.val : ℂ) * (u₂.val : ℂ)) / (c₂ : ℂ) +
          (k : ℂ) * (x.val : ℂ) := by
        have hkC : (1 : ℂ) - ((u₁.val : ℂ) * (c₂ : ℂ) + (u₂.val : ℂ) * (c₁ : ℂ)) =
            (c₁ : ℂ) * (c₂ : ℂ) * (k : ℂ) := by
          exact_mod_cast hk
        rw [Nat.cast_mul]
        field_simp [hc₁_ne, hc₂_ne]
        linear_combination (x.val : ℂ) * hkC
      have hl : ZMod.stdAddChar (N := c₁ * c₂) x =
          Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / ((c₁ * c₂ : ℕ) : ℂ))) := by
        have hx_eq : ((x.val : ℕ) : ZMod (c₁ * c₂)) = x := ZMod.natCast_zmod_val x
        conv_lhs => rw [← hx_eq]
        rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
        congr 1; ring
      have hr1 : ZMod.stdAddChar (N := c₁) ((x.val : ZMod c₁) * u₁) =
          Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℂ) * (u₁.val : ℂ)) / (c₁ : ℂ))) := by
        rw [ZMod.stdAddChar_apply, show (x.val : ZMod c₁) * u₁ = ((x.val * u₁.val : ℕ) : ZMod c₁) by simp,
          ZMod.toCircle_natCast]
        congr 1; push_cast; ring
      have hr2 : ZMod.stdAddChar (N := c₂) ((x.val : ZMod c₂) * u₂) =
          Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℂ) * (u₂.val : ℂ)) / (c₂ : ℂ))) := by
        rw [ZMod.stdAddChar_apply, show (x.val : ZMod c₂) * u₂ = ((x.val * u₂.val : ℕ) : ZMod c₂) by simp,
          ZMod.toCircle_natCast]
        congr 1; push_cast; ring
      rw [hl, hr1, hr2, ← Complex.exp_add, hrat]
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
            ((x.val : ℂ) * (u₁.val : ℂ) / (c₁ : ℂ) +
              (x.val : ℂ) * (u₂.val : ℂ) / (c₂ : ℂ) + (k : ℂ) * (x.val : ℂ)) =
          (2 * Real.pi * Complex.I * ((x.val : ℂ) * (u₁.val : ℂ) / (c₁ : ℂ)) +
            2 * Real.pi * Complex.I * ((x.val : ℂ) * (u₂.val : ℂ) / (c₂ : ℂ))) +
          ((k * (x.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    let crt : ZMod (c₁ * c₂) ≃+* ZMod c₁ × ZMod c₂ := ZMod.chineseRemainder hcop
    let crtU : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
      (Units.mapEquiv crt.toMulEquiv).trans MulEquiv.prodUnits
    unfold kloosterman
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_nbij' (fun a ↦ crtU a) (fun p ↦ crtU.symm p)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ ↦ crtU.symm_apply_apply a) (fun p _ ↦ crtU.apply_symm_apply p)
      (fun a _ ↦ ?_)
    rw [hsplit_char]
    have hproj1 : ∀ y : ZMod (c₁ * c₂), (y.val : ZMod c₁) = (crt y).1 := fun y ↦ by
      have : y = ((y.val : ℕ) : ZMod (c₁ * c₂)) := (ZMod.natCast_zmod_val y).symm
      conv_rhs => rw [this, map_natCast]
      rfl
    have hproj2 : ∀ y : ZMod (c₁ * c₂), (y.val : ZMod c₂) = (crt y).2 := fun y ↦ by
      have : y = ((y.val : ℕ) : ZMod (c₁ * c₂)) := (ZMod.natCast_zmod_val y).symm
      conv_rhs => rw [this, map_natCast]
      rfl
    have ha1 : ((crtU a).1 : ZMod c₁) = (crt (a : ZMod (c₁ * c₂))).1 := rfl
    have ha2 : ((crtU a).2 : ZMod c₂) = (crt (a : ZMod (c₁ * c₂))).2 := rfl
    have hai1 : (((crtU a).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) = (crt ((a⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 := by
      have h : (crtU a)⁻¹ = crtU (a⁻¹) := (map_inv crtU a).symm
      exact congrArg (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ ↦ (p.1 : ZMod c₁)) h
    have hai2 : (((crtU a).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) = (crt ((a⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 := by
      have h : (crtU a)⁻¹ = crtU (a⁻¹) := (map_inv crtU a).symm
      exact congrArg (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ ↦ (p.2 : ZMod c₂)) h
    congr 1
    · congr 1
      rw [hproj1, map_add, map_mul, map_mul, Prod.fst_add, Prod.fst_mul, Prod.fst_mul,
        ← hproj1 m, ← hproj1 n, ← ha1, ← hai1]
      ring
    · congr 1
      rw [hproj2, map_add, map_mul, map_mul, Prod.snd_add, Prod.snd_mul, Prod.snd_mul,
        ← hproj2 m, ← hproj2 n, ← ha2, ← hai2]
      ring
