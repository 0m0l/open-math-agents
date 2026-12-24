import OMAReductions.R_oeis_a309581_R1

open OMA.S_oeis_a309581

namespace Dec02Pell
open QuadraticAlgebra
abbrev Q (p : ℕ) := QuadraticAlgebra (ZMod p) 2 0
private def u (p : ℕ) : Q p := ⟨1, 1⟩

private theorem coeff (p n : ℕ) : (u p ^ n).im = (pell n : ZMod p) := by
  have hu : u p ^ 2 = u p + u p + 1 := by
    ext <;> simp [u, pow_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp [pell]
  | one => simp [pell, u]
  | more n hn hs =>
    have he : u p ^ (n + 2) = u p ^ (n + 1) + u p ^ (n + 1) + u p ^ n := by
      rw [pow_add _ n 2, hu, pow_succ]
      ring
    simp only [he, QuadraticAlgebra.im_add, hn, hs, pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem re_coeff (p n : ℕ) : (u p ^ (n+1)).im = (u p ^ n).re + (u p ^ n).im := by
  simp [pow_succ, u, QuadraticAlgebra.im_mul]

private theorem period_eq (p : ℕ) (hpos : 0 < orderOf (u p)) : period p = orderOf (u p) := by
  have pred (n : ℕ) : (p ∣ pell n ∧ pell (n+1) % p = 1 % p) ↔ u p ^ n = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff', Nat.cast_one, ← coeff, ← coeff]
    rw [re_coeff]
    constructor
    · rintro ⟨hi, hr⟩
      have hr' : (u p ^ n).re = 1 := by simpa [hi] using hr
      exact QuadraticAlgebra.ext hr' hi
    · intro hn
      simp [hn]
  let S : Set ℕ := {n | 0 < n ∧ p ∣ pell n ∧ pell (n+1) % p = 1 % p}
  have hm : orderOf (u p) ∈ S := ⟨hpos, (pred _).mpr (pow_orderOf_eq_one _)⟩
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
  exact le_antisymm (Nat.sInf_le hm) (orderOf_le_of_pow_eq_one hs.1 ((pred _).mp hs.2))

private theorem norm_u (p : ℕ) : (u p).norm = (-1 : ZMod p) := by
  simp [norm_def, u] <;> ring

private theorem odd_power_not_scalar {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) {n : ℕ}
    (hz : (u p ^ n).im = 0) : Even n := by
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · have hn := map_pow (QuadraticAlgebra.norm (R := ZMod p) (a := 2) (b := 0)) (u p) n
    rw [norm_u, ho.neg_one_pow] at hn
    rw [norm_def, hz] at hn
    simp only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, ← pow_two] at hn
    exact False.elim (ZMod.mod_four_ne_three_of_sq_eq_neg_one hn h4)

private theorem scalar_iff {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (n : ℕ) :
    (u p ^ n).im = 0 ↔ u p ^ n = 1 ∨ u p ^ n = -1 := by
  constructor
  · intro hz
    have he := odd_power_not_scalar h4 hz
    have hn := map_pow (QuadraticAlgebra.norm (R := ZMod p) (a := 2) (b := 0)) (u p) n
    rw [norm_u, he.neg_one_pow, norm_def, hz] at hn
    simp only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, ← pow_two] at hn
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ZMod p))).mp (by simpa using hn) with hr | hr
    · exact Or.inl (QuadraticAlgebra.ext hr hz)
    · exact Or.inr (QuadraticAlgebra.ext hr (by simpa using hz))
  · rintro (eq | eq) <;> simp [eq]

private theorem frobenius_norm {p : ℕ} [Fact p.Prime] (hout : p % 8 = 3 ∨ p % 8 = 5) :
    u p ^ (p + 1) = -1 := by
  have hp2 : 2 < p := by omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  have he : (2 : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p h2 with h | h
    · exact (hns ((ZMod.euler_criterion p h2).mpr h)).elim
    · exact h
  letI : CharP (Q p) p := charP_of_injective_ringHom
    (f := algebraMap (ZMod p) (Q p)) (fun _ _ h => congrArg QuadraticAlgebra.re h) p
  let w : Q p := omega
  have hw : w ^ 2 = algebraMap (ZMod p) (Q p) 2 := by
    ext <;> simp [w, pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
  have hwp : w ^ p = -w := by
    calc
      w ^ p = w ^ (2 * (p / 2) + 1) := congrArg (w ^ ·) (by omega)
      _ = -w := by rw [pow_succ, pow_mul, hw, ← map_pow, he, map_neg, map_one, neg_one_mul]
  have hU : u p = 1 + w := by ext <;> simp [u, w]
  rw [pow_succ, hU, add_pow_char, one_pow, hwp]
  ext <;> simp [w, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private theorem two_zeros (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 3) : zeros p = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2 < p) := ⟨by omega⟩
  let j := (p + 1) % orderOf (u p)
  have hjpow : u p ^ j = -1 := (pow_mod_orderOf _ _).trans (frobenius_norm (.inl h8))
  have hn1 : (-1 : Q p) ≠ 1 := fun h => (CharP.neg_one_ne_one (ZMod p) p) (congrArg QuadraticAlgebra.re h)
  have hj0 : j ≠ 0 := by
    intro h
    apply hn1
    simpa [h] using hjpow.symm
  have hpos : 0 < orderOf (u p) := by
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * (p+1), by omega, ?_⟩)
    rw [Nat.mul_comm, pow_mul, frobenius_norm (.inl h8), neg_sq, one_pow]
  have hjlt : j < orderOf (u p) := Nat.mod_lt _ hpos
  unfold zeros
  rw [period_eq p hpos]
  have hset : ((Finset.range (orderOf (u p))).filter (fun i => p ∣ pell i)) = {0, j} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rw [← ZMod.natCast_eq_zero_iff, ← coeff, scalar_iff (by omega : p % 4 = 3)]
    constructor
    · rintro ⟨hn, heq | heq⟩
      · exact Or.inl (pow_injOn_Iio_orderOf hn hpos (by simpa using heq))
      · exact Or.inr (pow_injOn_Iio_orderOf hn hjlt (heq.trans hjpow.symm))
    · rintro (rfl | rfl)
      · exact ⟨hpos, Or.inl (by simp)⟩
      · exact ⟨hjlt, Or.inr hjpow⟩
  rw [hset, Finset.card_insert_of_notMem (by simpa using Ne.symm hj0), Finset.card_singleton]
end Dec02Pell

theorem OMA.solution : OMA.R_oeis_a309581_R1.H1 := Dec02Pell.two_zeros
