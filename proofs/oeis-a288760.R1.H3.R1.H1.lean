import OMAReductions.R_oeis_a288760_R1_H3_R1

open OMA.S_oeis_a288760

namespace ReachHeight
theorem normal (u : ℤ) (v : ℕ) (nz : v ≠ 0) :
    (Rat.normalize u v nz).num.natAbs ≤ u.natAbs ∧ (Rat.normalize u v nz).den ≤ v := by
  obtain ⟨c,hc,hd⟩ := Rat.num_den_mk (q := Rat.normalize u v nz) (n:=u) (d:= (v:ℤ))
    (by exact_mod_cast nz) (by rw [Rat.normalize_eq_mkRat, Rat.mkRat_eq_divInt])
  have he := congrArg Int.natAbs hd
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at he
  have hp : 0 < c.natAbs := Nat.pos_of_ne_zero (fun h => nz (by simpa [h] using he))
  have hn := congrArg Int.natAbs hc
  rw [Int.natAbs_mul] at hn
  exact ⟨(Nat.le_mul_of_pos_left _ hp).trans_eq hn.symm,
         (Nat.le_mul_of_pos_left _ hp).trans_eq he.symm⟩

theorem step (n d : ℕ) (hd : 1 ≤ d)
    (ih : ∀ q ∈ S n, q.num.natAbs ≤ 2*d ∧ q.den ≤ d) :
    ∀ q ∈ S (n+1), q.num.natAbs ≤ 2*(2*d*d) ∧ q.den ≤ 2*d*d := by
  intro q hq
  rw [S, Finset.mem_filter, Finset.mem_biUnion] at hq
  obtain ⟨⟨⟨x,y⟩,hp,h⟩,_⟩ := hq
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨a,b⟩ := ih x hx
  obtain ⟨c,e⟩ := ih y hy
  have hD := (Nat.mul_le_mul b e).trans (Nat.mul_le_mul_right d (by omega : d ≤ 2*d))
  have A : (x.num * ↑y.den).natAbs ≤ 2*d*d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul a e
  have B : (y.num * ↑x.den).natAbs ≤ 2*d*d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul c b
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [Rat.add_def]
    refine ⟨(normal _ _ _).1.trans ((Int.natAbs_add_le _ _).trans ?_),
      (normal _ _ _).2.trans hD⟩
    omega
  · rw [Rat.sub_def]
    refine ⟨(normal _ _ _).1.trans ((Int.natAbs_sub_le _ _).trans ?_),
      (normal _ _ _).2.trans hD⟩
    omega
  · rw [Rat.mul_def]
    refine ⟨(normal _ _ _).1.trans ?_, (normal _ _ _).2.trans hD⟩
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul a c).trans_eq (by ring)
  · by_cases hz : y = 0
    · simp [hz]
      exact Nat.mul_pos (by omega) hd
    rw [div_eq_mul_inv, Rat.mul_def]
    refine ⟨(normal _ _ _).1.trans ?_, (normal _ _ _).2.trans ?_⟩
    · have hsign : y.num.sign.natAbs ≤ 1 := by
        cases y.num with
        | ofNat m => cases m <;> simp [Int.sign]
        | negSucc m => simp [Int.sign]
      rw [Rat.num_inv, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hY := (Nat.mul_le_mul hsign e).trans_eq (one_mul d)
      exact (Nat.mul_le_mul a hY).trans (by omega)
    · rw [Rat.den_inv_of_ne_zero hz, mul_comm]
      exact Nat.mul_le_mul c b

theorem six : ∀ q ∈ S 6, q.num.natAbs ≤ 4294967296 ∧ q.den ≤ 2147483648 := by
  have h1 : ∀ q ∈ S 1, q.num.natAbs ≤ 2 ∧ q.den ≤ 1 := by
    intro q h
    simp [S] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  exact step 5 32768 (by decide) (step 4 128 (by decide) (step 3 8 (by decide)
    (step 2 2 (by decide) (step 1 1 (by decide) h1))))

theorem inject (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (B : ℕ)
    (dx : x.den ≤ B) (dy : y.den ≤ B) (hk :
     x.num.natAbs * B + (x.den-1) = y.num.natAbs * B + (y.den-1)) : x = y := by
  have px := x.den_pos
  have py := y.den_pos
  have hh : x.num.natAbs = y.num.natAbs := by
    rcases lt_trichotomy x.num.natAbs y.num.natAbs with h|h|h
    · have h' := Nat.mul_le_mul_right B h
      rw [Nat.succ_mul] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_right B h
      rw [Nat.succ_mul] at h'
      omega
  rw [hh] at hk
  have := Rat.num_nonneg.mpr hx
  have := Rat.num_nonneg.mpr hy
  exact Rat.ext (by omega) (by omega)

theorem packed : ∀ x ∈ S 6, 0 ≤ x ∧
    x.num.natAbs * 2147483648 + (x.den-1) < 18446744073709551616 ∧
    (¬ (x.num.natAbs ≤ 32768 ∧ x.den ≤ 32768) →
       0 < x.num.natAbs * 2147483648 + (x.den-1)) ∧
    ∀ y ∈ S 6, x.num.natAbs * 2147483648 + (x.den-1) =
      y.num.natAbs * 2147483648 + (y.den-1) → x = y := by
  have pos : ∀ q ∈ S 6, 0 ≤ q := by
    intro q hq
    rw [show 6 = 5+1 by rfl, S] at hq
    exact (Finset.mem_filter.mp hq).2
  intro x hx
  obtain ⟨a,b⟩ := six x hx
  refine ⟨pos x hx, by omega, by intro h; omega, ?_⟩
  intro y hy
  exact inject x y (pos x hx) (pos y hy) _ b (six y hy).2
end ReachHeight
theorem ReachHeight.uint : Set.InjOn
    (fun q : ℚ => UInt64.ofNat (q.num.natAbs * 2147483648 + (q.den - 1))) ↑(S 6) := by
  have inv (n m : ℕ) (hn : n < 18446744073709551616) (hm : m < 18446744073709551616)
      (h : UInt64.ofNat n = UInt64.ofNat m) : n = m := by
    have H := congrArg UInt64.toNat h
    simp only [UInt64.toNat_ofNat', show (2:ℕ)^64 = 18446744073709551616 by decide,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at H
    exact H
  intro x hx y hy hk
  exact (ReachHeight.packed x hx).2.2.2 y hy (inv _ _
    (ReachHeight.packed x hx).2.1 (ReachHeight.packed y hy).2.1 hk)

theorem OMA.solution : OMA.R_oeis_a288760_R1_H3_R1.H1 := ReachHeight.uint
