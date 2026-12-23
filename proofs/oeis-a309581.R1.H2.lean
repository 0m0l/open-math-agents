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

end Dec02Pell

namespace Dec02Pell
open QuadraticAlgebra

private theorem order_pos (p : ℕ) [Fact p.Prime] : 0 < orderOf (u p) := by
  letI : Finite (Q p) := Finite.of_injective (fun z : Q p => (z.re,z.im))
    (fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  apply IsOfFinOrder.orderOf_pos
  apply IsUnit.isOfFinOrder
  apply isUnit_iff_norm_isUnit.mpr
  rw [norm_u]
  exact isUnit_one.neg

private theorem zeros_two_modulus : zeros 2 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : orderOf (u 2) = 2 := by
    apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
    constructor
    · ext <;> decide
    · intro m hm hm0
      have hm1 : m = 1 := by omega
      subst m
      intro h
      have hc : (1 : ZMod 2) = 0 := by simpa [u] using congrArg QuadraticAlgebra.im h
      exact one_ne_zero hc
  unfold zeros
  rw [period_eq 2 (order_pos 2), he]
  have he' : (Finset.range 2).filter (fun n => 2 ∣ pell n) = {0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hl,hd⟩
      interval_cases n
      · rfl
      · norm_num [pell] at hd
    · intro h
      subst n
      norm_num [pell]
  simp [he']

private theorem zeros_of_seven (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) : zeros p = 1 := by
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (.inr h8)
  let φ : Q p →ₐ[ZMod p] ZMod p := QuadraticAlgebra.lift
    ⟨r, by simpa [pow_two, smul_eq_mul] using hr.symm⟩
  have scalar (n : ℕ) (hz : (u p ^ n).im = 0) : u p ^ n = 1 := by
    have h4 : p % 4 = 3 := by omega
    rcases (scalar_iff h4 n).mp hz with h | h
    · exact h
    · obtain ⟨j,hj⟩ := odd_power_not_scalar h4 hz
      have hf : (φ (u p ^ j)) ^ 2 = -1 := by
        simpa [hj, pow_add, pow_two] using congrArg φ h
      exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hf h4).elim
  unfold zeros
  rw [period_eq p (order_pos p)]
  have hset : ((Finset.range (orderOf (u p))).filter (fun i => p ∣ pell i)) = {0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    rw [← ZMod.natCast_eq_zero_iff, ← coeff]
    constructor
    · rintro ⟨hn, hz⟩
      exact pow_injOn_Iio_orderOf hn (order_pos p) (by simpa using scalar n hz)
    · rintro rfl
      exact ⟨order_pos p, by simp⟩
  simp [hset]

private theorem zeros_at_least_three (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 5) : 3 ≤ zeros p := by
  classical
  letI : Fact (2 < p) := ⟨by omega⟩
  letI : Fact (∀ r : ZMod p, r ^ 2 ≠ (2 : ZMod p) + 0 * r) := ⟨by
    intro r hr
    have h := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp
      (show IsSquare (2 : ZMod p) from ⟨r, by simpa [pow_two] using hr.symm⟩)
    omega⟩
  have hn1 : (-1 : Q p) ≠ 1 := fun h => (CharP.neg_one_ne_one (ZMod p) p) (congrArg QuadraticAlgebra.re h)
  let a := (p+1)/2
  have ha : a*2 = p+1 := by omega
  have hav : (u p ^ a) ^ 2 = -1 := by rw [← pow_mul, ha, frobenius_norm (.inr h8)]
  obtain ⟨i,hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p%4 ≠ 3)
  let C := algebraMap (ZMod p) (Q p)
  have hiQ : C i ^ 2 = (-1 : Q p) := by rw [← map_pow, pow_two, ← hi, map_neg, map_one]
  have hzi : (u p ^ a).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hav.trans hiQ.symm) with h | h <;> simp [h,C]
  have hi1 : u p ^ a ≠ 1 := fun h => hn1 (by simpa [h] using hav.symm)
  have hiN : u p ^ a ≠ -1 := fun h => hn1 (by simpa [h] using hav.symm)
  let T := (Finset.range (orderOf (u p))).filter fun n => p ∣ pell n
  have memImage (n : ℕ) (hz : (u p ^ n).im = 0) : u p ^ n ∈ T.image (u p ^ ·) := by
    apply Finset.mem_image.mpr
    refine ⟨n % orderOf (u p), ?_, pow_mod_orderOf _ _⟩
    simp only [T, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ (order_pos p), true_and]
    rw [← ZMod.natCast_eq_zero_iff, ← coeff, pow_mod_orderOf]
    exact hz
  have hsub : ({1, -1, u p ^ a} : Finset (Q p)) ⊆ T.image (u p ^ ·) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using memImage 0 (by simp)
    · simpa [frobenius_norm (.inr h8)] using memImage (p+1) (by simp [frobenius_norm (.inr h8)])
    · exact memImage a hzi
  have hcard : ({1,-1,u p ^ a} : Finset (Q p)).card = 3 := by
    have hnmem : (-1 : Q p) ∉ ({u p ^ a} : Finset (Q p)) := by simpa using Ne.symm hiN
    have h1mem : (1 : Q p) ∉ ({-1,u p ^ a} : Finset (Q p)) := by simp [Ne.symm hn1, Ne.symm hi1]
    rw [Finset.card_insert_of_notMem h1mem, Finset.card_insert_of_notMem hnmem, Finset.card_singleton]
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  unfold zeros
  rw [period_eq p (order_pos p)]
  exact hcard ▸ h

private theorem exclude (p : ℕ) (hp : p.Prime) (hz : zeros p = 2) : p % 8 = 1 ∨ p % 8 = 3 := by
  by_cases he : p = 2
  · subst p; rw [zeros_two_modulus] at hz; omega
  letI : Fact p.Prime := ⟨hp⟩
  have ho : p%2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr he
  have cases' : (p % 8 = 1 ∨ p % 8 = 3) ∨ (p%8=5 ∨ p%8=7) := by omega
  rcases cases' with h | h | h
  · exact h
  · have := zeros_at_least_three p h
    omega
  · have := zeros_of_seven p h
    omega
end Dec02Pell

theorem OMA.solution : OMA.R_oeis_a309581_R1.H2 := Dec02Pell.exclude
