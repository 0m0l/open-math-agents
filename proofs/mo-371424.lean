import OMAStatements.S_mo_371424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371424.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A M _ _ e haddL haddR halt
    have h0L : ∀ y, e 0 y = 1 := fun y ↦ by
      have h := haddL 0 0 y; rw [zero_add] at h
      exact mul_left_cancel (by rw [← h, mul_one])
    have h0R : ∀ x, e x 0 = 1 := fun x ↦ by
      have h := haddR x 0 0; rw [zero_add] at h
      exact mul_left_cancel (by rw [← h, mul_one])
    have hskew : ∀ x y, e x y = (e y x)⁻¹ := fun x y ↦ by
      have h := halt (x + y)
      rw [haddL, haddR, haddR, halt x, halt y, one_mul, mul_one] at h
      exact eq_inv_of_mul_eq_one_left h
    have hnsmL : ∀ x y (n : ℕ), e (n • x) y = (e x y) ^ n := fun x y n ↦ by
      induction n with
      | zero => simp [h0L]
      | succ k ih => rw [succ_nsmul, haddL, ih, pow_succ]
    have hnsmR : ∀ x y (n : ℕ), e x (n • y) = (e x y) ^ n := fun x y n ↦ by
      induction n with
      | zero => simp [h0R]
      | succ k ih => rw [succ_nsmul, haddR, ih, pow_succ]
    exact ⟨hskew, fun x y n ↦ ⟨hnsmL x y n, hnsmR x y n⟩,
      fun x y n hx ↦ by rw [← hnsmL, hx, h0L]⟩
  · intro n m d z w hn hzn hw
    rw [hw, ← pow_mul, ← hn, hzn]
  · intro n hn
    dsimp only
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    haveI : NeZero n := ⟨hn.ne'⟩
    have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hζn : ζ ^ n = 1 := hprim.pow_eq_one
    have hpow_add : ∀ a b : ZMod n, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
      intro a b
      rw [← pow_add, ZMod.val_add]
      have hmod := Nat.div_add_mod (a.val + b.val) n
      calc ζ ^ ((a.val + b.val) % n)
          = 1 ^ ((a.val + b.val) / n) * ζ ^ ((a.val + b.val) % n) := by simp
        _ = (ζ ^ n) ^ ((a.val + b.val) / n) * ζ ^ ((a.val + b.val) % n) := by rw [hζn]
        _ = ζ ^ (n * ((a.val + b.val) / n) + (a.val + b.val) % n) := by rw [← pow_mul, ← pow_add]
        _ = ζ ^ (a.val + b.val) := by rw [hmod]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q
      change (ζ ^ (p.1 * q.2 - p.2 * q.1).val) ^ n = 1
      rw [← pow_mul, mul_comm, pow_mul, hζn, one_pow]
    · intro p
      change ζ ^ (p.1 * p.2 - p.2 * p.1).val = 1
      rw [mul_comm p.2 p.1, sub_self, ZMod.val_zero, pow_zero]
    · intro p q r
      have heq : (p + q).1 * r.2 - (p + q).2 * r.1 = (p.1 * r.2 - p.2 * r.1) + (q.1 * r.2 - q.2 * r.1) := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      change ζ ^ ((p + q).1 * r.2 - (p + q).2 * r.1).val = ζ ^ (p.1 * r.2 - p.2 * r.1).val * ζ ^ (q.1 * r.2 - q.2 * r.1).val
      rw [heq, hpow_add]
    · intro p hp
      have h1 := hp (0, 1)
      have h2 := hp (1, 0)
      change ζ ^ (p.1 * 1 - p.2 * 0).val = 1 at h1
      change ζ ^ (p.1 * 0 - p.2 * 1).val = 1 at h2
      simp only [mul_one, mul_zero, sub_zero, zero_sub] at h1 h2
      have h1d : n ∣ p.1.val := hprim.dvd_of_pow_eq_one p.1.val h1
      have h2d : n ∣ (-p.2).val := hprim.dvd_of_pow_eq_one (-p.2).val h2
      have hp1 : p.1 = 0 := by
        rw [← ZMod.natCast_zmod_val p.1, (ZMod.natCast_eq_zero_iff _ _).mpr h1d]
      have hp2 : p.2 = 0 := by
        have : -p.2 = 0 := by
          rw [← ZMod.natCast_zmod_val (-p.2), (ZMod.natCast_eq_zero_iff _ _).mpr h2d]
        exact neg_eq_zero.mp this
      exact Prod.ext hp1 hp2
