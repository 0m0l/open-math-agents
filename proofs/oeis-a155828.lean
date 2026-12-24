import OMAStatements.S_oeis_a155828

-- Proof of John W. Layman's conjecture in OEIS A155828 (statement by @ivillar).
-- Original proof by @ivillar. Previous shortening by @jeanibarz.
-- Idea (Zhi-Wei Sun's remark in the entry): for n ≥ 2, k ↦ sqrt(k*n+1) mod n is a bijection onto
-- the square roots of 1 modulo n other than 1; these form the 2-torsion subgroup of (ℤ/nℤ)ˣ, a
-- 2-group, so their number is a power of 2.

namespace OMAA155828Helpers

open OMA.S_oeis_a155828

theorem card_sqrt_one (n : ℕ) [NeZero n] :
    ∃ m : ℕ, Nat.card {y : ZMod n // y ^ 2 = 1} = 2 ^ m := by
  classical
  let H := (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).ker
  have hP : IsPGroup 2 H := by
    intro g
    refine ⟨1, ?_⟩
    have hg := g.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hg
    ext
    simp [hg]
  obtain ⟨m, hm⟩ := hP.exists_card_eq
  refine ⟨m, ?_⟩
  rw [← hm]
  symm
  apply Nat.card_congr
  exact {
    toFun := fun u => ⟨((u.1 : (ZMod n)ˣ) : ZMod n), by
      have hu := u.2
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hu
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]⟩
    invFun := fun y => ⟨Units.mkOfMulEqOne y.1 y.1 (by rw [← sq]; exact y.2), by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Units.val_one]
      exact y.2⟩
    left_inv := fun u => by
      ext
      simp [Units.val_mkOfMulEqOne]
    right_inv := fun y => by
      ext
      simp [Units.val_mkOfMulEqOne] }

theorem count_eq (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    a n + 1 = ((Finset.univ : Finset (ZMod n)).filter (fun y => y ^ 2 = 1)).card := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  set T := (Finset.univ : Finset (ZMod n)).filter (fun y => y ^ 2 = 1)
  have h1 : (1 : ZMod n) ∈ T := by simp [T]
  have root (k r : ℕ) (hr : k * n + 1 = r * r) : (r : ZMod n) ^ 2 = 1 := by
    simpa [sq, ZMod.natCast_self] using congrArg (fun z : ℕ => (z : ZMod n)) hr.symm
  have cert (y : ZMod n) (hy : y ^ 2 = 1) : 1 ≤ y.val ^ 2 ∧ n ∣ y.val ^ 2 - 1 := by
    have hy0 : y.val ≠ 0 := (ZMod.val_ne_zero y).2 (by
      intro h
      simp [h] at hy)
    have hsq : 1 ≤ y.val ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact ⟨hsq, (ZMod.natCast_eq_zero_iff _ _).1 (by simp [Nat.cast_sub hsq, hy])⟩
  have R : ∀ k r, k ≤ n → k * n + 1 = r * r → r < n := by
    intro k r hkn hr
    by_contra h
    rcases Nat.eq_or_lt_of_le (le_of_not_gt h) with h' | h'
    · subst r
      simpa [ZMod.natCast_self] using root k n hr
    · have hs : (n + 1) * (n + 1) ≤ r * r := Nat.mul_le_mul h' h'
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hs
      have := Nat.mul_le_mul_right n hkn
      omega
  rw [← Finset.card_erase_add_one h1]
  congr 1
  unfold a
  symm
  refine Finset.card_bij' (fun y _ => (y.val ^ 2 - 1) / n)
    (fun k _ => ((Nat.sqrt (k * n + 1) : ℕ) : ZMod n)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hvlt := ZMod.val_lt y
    have hv1 : y.val ≠ 1 := fun h =>
      hy1 (by simpa [h] using (ZMod.natCast_zmod_val y).symm)
    obtain ⟨hsq, hdvd⟩ := cert y hy2
    obtain ⟨k, hk⟩ := hdvd
    have hn0 : 0 < n := by omega
    rw [hk, Nat.mul_div_cancel_left _ hn0]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨y.val, by rw [mul_comm k n, ← hk, Nat.sub_add_cancel hsq, sq]⟩⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk
        exact (hv1 ((Nat.pow_eq_one.mp (show y.val ^ 2 = 1 by omega)).resolve_right (by decide))).elim
      · exact h
    · by_contra hkn
      have : n * n < n * k := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hkn) hn0
      have : y.val ^ 2 ≤ n * n := by simpa [sq] using Nat.mul_le_mul hvlt.le hvlt.le
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, r, hr⟩ := hk
    rw [hr, Nat.sqrt_eq]
    have hr2 : 2 ≤ r := by
      by_contra h
      have hr1 : r ≤ 1 := by omega
      have := Nat.mul_le_mul hr1 hr1
      have := Nat.mul_le_mul_right n hk1
      omega
    have hrn := R k r hkn hr
    simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn, ZMod.val_one] at this
      omega
    · exact root k r hr
  · intro y hy
    simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hsq, hdvd⟩ := cert y hy.2
    rw [Nat.div_mul_cancel hdvd, Nat.sub_add_cancel hsq, Nat.sqrt_eq', ZMod.natCast_zmod_val]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, r, hr⟩ := hk
    rw [hr, Nat.sqrt_eq]
    have hrn := R k r hkn hr
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrn, sq, ← hr, Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (by omega)]

end OMAA155828Helpers

open OMA.S_oeis_a155828 OMAA155828Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a155828.main := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst n
    have htwo : ¬ IsSquare (2 : ℕ) := by
      rintro ⟨r, hr⟩
      simpa using (Nat.exists_mul_self 2).1 ⟨r, hr.symm⟩
    exact ⟨0, by simp [a, htwo]⟩
  · have : NeZero n := ⟨by omega⟩
    obtain ⟨m, hm⟩ := card_sqrt_one n
    refine ⟨m, ?_⟩
    have h1 := count_eq n (by omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hm
    rw [hm] at h1
    omega
