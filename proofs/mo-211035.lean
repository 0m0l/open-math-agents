import OMAStatements.S_mo_211035
import Mathlib

namespace OMA_H_S
open OMA.S_mo_211035

lemma sym (c : ℕ) [NeZero c] (m n : ZMod c) : kloosterman c m n = kloosterman c n m := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun a => ?_)
  simp [add_comm]

lemma tw (c : ℕ) [NeZero c] (m n : ZMod c) (t : (ZMod c)ˣ) :
    kloosterman c ((t : ZMod c) * m) n = kloosterman c m ((t : ZMod c) * n) := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun a => ?_)
  congr 1
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
  have h : (t : ZMod c) * ((t⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := t.mul_inv
  linear_combination (-(n * ((a⁻¹ : (ZMod c)ˣ) : ZMod c))) * h

lemma re (c : ℕ) [NeZero c] (m n : ZMod c) :
    starRingEnd ℂ (kloosterman c m n) = kloosterman c m n := by
  unfold kloosterman
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun a => ?_)
  rw [← AddChar.map_neg_eq_conj]
  congr 1
  have : (-a)⁻¹ = -(a⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    simp
  simp [this]
  ring

lemma bd (c : ℕ) [NeZero c] (m n : ZMod c) : ‖kloosterman c m n‖ ≤ (Nat.totient c : ℝ) := by
  unfold kloosterman
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply, ZMod.card_units_eq_totient]

lemma us (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    ∑ a : (ZMod p)ˣ, ZMod.stdAddChar (N := p) (x * (a : ZMod p)) = if x = 0 then (p : ℂ) - 1 else -1 := by
  have h1 : ∑ y : ZMod p, ZMod.stdAddChar (N := p) (x * y) = if x = 0 then (p : ℂ) else 0 := by
    have := AddChar.sum_mulShift (R' := ℂ) x (ZMod.isPrimitive_stdAddChar p)
    simp only [mul_comm x]
    rw [this]
    simp [ZMod.card]
  have h2 : ∑ a : (ZMod p)ˣ, ZMod.stdAddChar (N := p) (x * (a : ZMod p))
      = ∑ y ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (N := p) (x * y) := by
    refine Finset.sum_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_ ?_
    · intro a _
      simp
    · intro a _ b _ h
      exact Units.ext h
    · intro y hy
      simp at hy
      exact ⟨Units.mk0 y hy, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  rw [h2, Finset.sum_erase_eq_sub (Finset.mem_univ _), h1]
  split <;> simp

lemma ram (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    kloosterman p m 0 = if m = 0 then (p : ℂ) - 1 else -1 := by
  unfold kloosterman
  simp only [zero_mul, add_zero]
  exact us p m

lemma full (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    ∑ m : ZMod p, ZMod.stdAddChar (N := p) (m * x) = if x = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (R' := ℂ) x (ZMod.isPrimitive_stdAddChar p)
  rw [this]
  simp [ZMod.card]

lemma first (p : ℕ) [Fact p.Prime] (n : ZMod p) : ∑ m : ZMod p, kloosterman p m n = 0 := by
  unfold kloosterman
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  simp only [AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul, full]
  rw [if_neg a.ne_zero, zero_mul]

lemma cov (p : ℕ) [Fact p.Prime] (n₁ n₂ : ZMod p) :
    (∑ m : ZMod p, kloosterman p m n₁ * kloosterman p m n₂) =
        (p : ℂ) * (if n₁ = n₂ then (p : ℂ) - 1 else -1) := by
  have key : ∀ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ, ∑ m : ZMod p,
      ZMod.stdAddChar (N := p) (m * (a : ZMod p) + n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) *
      ZMod.stdAddChar (N := p) (m * (b : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p))
      = (p : ℂ) * ZMod.stdAddChar (N := p) ((n₁ - n₂) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    intro a
    have h : ∀ b : (ZMod p)ˣ, ∑ m : ZMod p,
        ZMod.stdAddChar (N := p) (m * (a : ZMod p) + n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) *
        ZMod.stdAddChar (N := p) (m * (b : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p))
        = if b = -a then (p : ℂ) * ZMod.stdAddChar (N := p) ((n₁ - n₂) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) else 0 := by
      intro b
      have e : ∀ m : ZMod p,
          ZMod.stdAddChar (N := p) (m * (a : ZMod p) + n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          ZMod.stdAddChar (N := p) (m * (b : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p))
          = ZMod.stdAddChar (N := p) (m * ((a : ZMod p) + b)) *
            ZMod.stdAddChar (N := p) (n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
        intro m
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp only [e]
      rw [← Finset.sum_mul, full]
      have iff : (a : ZMod p) + b = 0 ↔ b = -a := by
        rw [add_comm, add_eq_zero_iff_eq_neg, ← Units.val_neg, Units.val_inj]
      by_cases hb : b = -a
      · rw [if_pos (iff.2 hb), if_pos hb]
        subst hb
        have : (-a)⁻¹ = -(a⁻¹) := by
          apply inv_eq_of_mul_eq_one_right
          simp
        rw [this, Units.val_neg]
        congr 2
        ring
      · rw [if_neg (mt iff.1 hb), if_neg hb, zero_mul]
    simp only [h]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have expand : (∑ m : ZMod p, kloosterman p m n₁ * kloosterman p m n₂)
      = ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ, ∑ m : ZMod p,
      ZMod.stdAddChar (N := p) (m * (a : ZMod p) + n₁ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) *
      ZMod.stdAddChar (N := p) (m * (b : ZMod p) + n₂ * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    unfold kloosterman
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  rw [expand]
  simp only [key]
  rw [← Finset.mul_sum]
  congr 1
  have : ∑ a : (ZMod p)ˣ, ZMod.stdAddChar (N := p) ((n₁ - n₂) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p))
      = ∑ a : (ZMod p)ˣ, ZMod.stdAddChar (N := p) ((n₁ - n₂) * (a : ZMod p)) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun a => rfl)
  rw [this, us]
  simp only [sub_eq_zero]

lemma nz (p : ℕ) [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    (∑ m ∈ Finset.univ.erase 0, (kloosterman p m n) ^ 2) = (p : ℂ) ^ 2 - (p : ℂ) - 1 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have h0 : kloosterman p 0 n = -1 := by
    rw [sym, ram, if_neg hn]
  simp only [sq]
  rw [cov, h0, if_pos rfl]
  ring

lemma rms (p : ℕ) [Fact p.Prime] (m n : ZMod p) :
    ‖kloosterman p m n‖ ≤ Real.sqrt ((p : ℝ) * ((p : ℝ) - 1)) := by
  apply Real.le_sqrt_of_sq_le
  have h : ∀ k : ZMod p, kloosterman p k n * kloosterman p k n = ((‖kloosterman p k n‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    have := Complex.mul_conj' (kloosterman p k n)
    rw [re] at this
    rw [this]
    push_cast
    rfl
  have c := cov p n n
  rw [if_pos rfl] at c
  simp only [h] at c
  have c' : ∑ k : ZMod p, ‖kloosterman p k n‖ ^ 2 = (p : ℝ) * ((p : ℝ) - 1) := by
    exact_mod_cast c
  rw [← c']
  exact Finset.single_le_sum (f := fun k => ‖kloosterman p k n‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)

lemma crt (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂] (h : Nat.Coprime c₁ c₂) (m n : ZMod (c₁ * c₂)) :
    kloosterman (c₁ * c₂) m n =
        kloosterman c₁ ((m.val : ZMod c₁) * (c₂ : ZMod c₁)⁻¹) ((n.val : ZMod c₁) * (c₂ : ZMod c₁)⁻¹) *
        kloosterman c₂ ((m.val : ZMod c₂) * (c₁ : ZMod c₂)⁻¹) ((n.val : ZMod c₂) * (c₁ : ZMod c₂)⁻¹) := by
  haveI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  set u₁ : ZMod c₁ := (c₂ : ZMod c₁)⁻¹ with hu1
  set u₂ : ZMod c₂ := (c₁ : ZMod c₂)⁻¹ with hu2
  let e := ZMod.chineseRemainder h
  have hu₁ : (c₂ : ZMod c₁) * u₁ = 1 := ZMod.coe_mul_inv_eq_one c₂ h.symm
  have hu₂ : (c₁ : ZMod c₂) * u₂ = 1 := ZMod.coe_mul_inv_eq_one c₁ h
  have split : ∀ x : ZMod (c₁ * c₂), ZMod.stdAddChar (N := c₁ * c₂) x
      = ZMod.stdAddChar (N := c₁) ((e x).1 * u₁) * ZMod.stdAddChar (N := c₂) ((e x).2 * u₂) := by
    intro x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have hs : ((c₂ * u₁.val + c₁ * u₂.val : ℕ) : ZMod (c₁ * c₂)) = 1 := by
      apply e.injective
      rw [map_natCast, map_one]
      ext
      · simp [hu₁]
      · simp [hu₂]
    have hk : (k : ZMod (c₁ * c₂)) = ((k * (c₂ * u₁.val + c₁ * u₂.val : ℕ) : ℤ) : ZMod (c₁ * c₂)) := by
      rw [Int.cast_mul, Int.cast_natCast, hs, mul_one]
    have h1 : (e (k : ZMod (c₁ * c₂))).1 * u₁ = ((k * u₁.val : ℤ) : ZMod c₁) := by
      rw [map_intCast]
      simp
    have h2 : (e (k : ZMod (c₁ * c₂))).2 * u₂ = ((k * u₂.val : ℤ) : ZMod c₂) := by
      rw [map_intCast]
      simp
    rw [h1, h2]
    conv_lhs => rw [hk]
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    have a : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have b : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    push_cast
    field_simp
  unfold kloosterman
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let f : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  refine Fintype.sum_equiv f.toEquiv _ _ (fun a => ?_)
  rw [split]
  have f1 : ((f a).1 : ZMod c₁) = (e a).1 := rfl
  have f2 : ((f a).2 : ZMod c₂) = (e a).2 := rfl
  have g1 : (((f a).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) = (e ((a⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 := rfl
  have g2 : (((f a).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) = (e ((a⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 := rfl
  have v : ∀ x : ZMod (c₁ * c₂), (e x).1 = (x.val : ZMod c₁) ∧ (e x).2 = (x.val : ZMod c₂) := by
    intro x
    have : e x = (x.val : ZMod c₁ × ZMod c₂) := by
      rw [← map_natCast e, ZMod.natCast_zmod_val]
    rw [this]
    simp
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, f1, f2, g1, g2]
  congr 2
  · rw [map_add, map_mul, map_mul, Prod.fst_add, Prod.fst_mul, Prod.fst_mul, (v m).1, (v n).1]
    ring
  · rw [map_add, map_mul, map_mul, Prod.snd_add, Prod.snd_mul, Prod.snd_mul, (v m).2, (v n).2]
    ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_211035.main := by
  refine ⟨fun c _ m n => ⟨OMA_H_S.sym c m n, OMA_H_S.tw c m n, OMA_H_S.re c m n, OMA_H_S.bd c m n⟩,
    fun p _ m => OMA_H_S.ram p m, fun p _ n => OMA_H_S.first p n, fun p _ a b => OMA_H_S.cov p a b,
    fun p _ n h => OMA_H_S.nz p n h, fun p _ m n => OMA_H_S.rms p m n, ?_⟩
  intro c₁ c₂ _ _ h m n
  exact OMA_H_S.crt c₁ c₂ h m n
