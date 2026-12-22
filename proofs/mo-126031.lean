import OMAStatements.S_mo_126031
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Rat.Cast.Order

namespace OMA.S_mo_126031_Sol

open OMA.S_mo_126031

private lemma rem_lt {d : ℕ} (i a : ℕ) (hd : 0 < d) : evRem d i a < d :=
  Nat.mod_lt _ hd

private lemma rem_add (d i j a : ℕ) :
    evRem d (i + j) a = (evRem d i a + evRem d j a) % d := by
  simp only [evRem, add_mul]
  exact Nat.add_mod _ _ _

private lemma rem_add_reduce (d i j a : ℕ) :
    evRem d ((i + j) % d) a = (evRem d i a + evRem d j a) % d := by
  rw [← rem_add]
  unfold evRem
  rw [Nat.mul_mod ((i + j) % d) a d, Nat.mod_mod, ← Nat.mul_mod]

private lemma floor_add {d : ℕ} (i j a : ℕ) (hd : 0 < d) :
    evFloor d (i + j) a = evFloor d i a + evFloor d j a + evCocycle d i j a := by
  have hsum : (i + j) * a =
      d * (evFloor d i a + evFloor d j a) + (evRem d i a + evRem d j a) := by
    calc
      (i + j) * a = i * a + j * a := add_mul _ _ _
      _ = (d * evFloor d i a + evRem d i a) +
          (d * evFloor d j a + evRem d j a) :=
        congrArg₂ (· + ·) (Nat.div_add_mod (i * a) d).symm
          (Nat.div_add_mod (j * a) d).symm
      _ = _ := by ring
  change (i + j) * a / d = _
  rw [hsum, Nat.mul_add_div hd]
  rfl

private lemma divisor (d i a : ℕ) (hd : 1 ≤ d) (_ : 1 ≤ i) (hi : i < d) :
    evRem d i a < d ∧
    d * evFloor d i a + evRem d i a = i * a ∧
    inPolarDiv d (d - i) a = inPolarDiv d i a ∧
    (evRem d i a ≠ 0 → evRem d i a + evRem d (d - i) a = d) ∧
    evFloor d i a + evFloor d (d - i) a + inPolarDiv d i a = a := by
  have hindices : i + (d - i) = d := Nat.add_sub_of_le hi.le
  have hx := rem_lt i a hd
  have hy := rem_lt (d - i) a hd
  have hmod : (evRem d i a + evRem d (d - i) a) % d = 0 := by
    rw [← rem_add, hindices]
    exact Nat.mul_mod_right d a
  have hcases : evRem d i a + evRem d (d - i) a = 0 ∨
      evRem d i a + evRem d (d - i) a = d := by
    by_cases hlt : evRem d i a + evRem d (d - i) a < d
    · exact Or.inl (by simpa only [Nat.mod_eq_of_lt hlt] using hmod)
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hlt),
        Nat.mod_eq_of_lt (by omega)] at hmod
      exact Or.inr (by omega)
  have hzero : evRem d (d - i) a = 0 ↔ evRem d i a = 0 := by omega
  have hcarry : evCocycle d i (d - i) a = inPolarDiv d i a := by
    unfold evCocycle inPolarDiv
    rcases hcases with h | h
    · have hz : evRem d i a = 0 := by omega
      rw [h, if_pos hz, Nat.zero_div]
    · have hn : evRem d i a ≠ 0 := by omega
      rw [h, if_neg hn, Nat.div_self hd]
  have hfloor : evFloor d d a = a := by
    simpa [evFloor, Nat.mul_comm] using (Nat.mul_div_cancel_left a hd)
  refine ⟨hx, Nat.div_add_mod _ _, ?_, by omega, ?_⟩
  · simp only [inPolarDiv, hzero]
  · simpa only [hindices, hcarry, hfloor] using (floor_add i (d - i) a hd).symm

private lemma carry_spec (d i j a : ℕ) :
    d * evCocycle d i j a + (evRem d i a + evRem d j a) % d =
      evRem d i a + evRem d j a :=
  Nat.div_add_mod _ _

private lemma multiplication (d i j m a : ℕ) (hd : 1 ≤ d)
    (_ : i < d) (_ : j < d) (_ : m < d) :
    evCocycle d i j a ≤ 1 ∧
    (i + j < d → evFloor d (i + j) a = evFloor d i a + evFloor d j a + evCocycle d i j a) ∧
    (d ≤ i + j → a + evFloor d (i + j - d) a = evFloor d i a + evFloor d j a + evCocycle d i j a) ∧
    evCocycle d i j a = evCocycle d j i a ∧
    evCocycle d i j a + evCocycle d ((i + j) % d) m a =
      evCocycle d i ((j + m) % d) a + evCocycle d j m a := by
  refine ⟨?_, fun _ => floor_add i j a hd, ?_, ?_, ?_⟩
  · have hx := rem_lt i a hd
    have hy := rem_lt j a hd
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  · intro h
    rw [← floor_add i j a hd]
    have hsplit : (i + j) * a = d * a + (i + j - d) * a := by
      rw [← add_mul, Nat.add_sub_of_le h]
    change a + (i + j - d) * a / d = (i + j) * a / d
    rw [hsplit, Nat.mul_add_div hd]
  · simp only [evCocycle, add_comm]
  · apply Nat.eq_of_mul_eq_mul_left hd
    simp only [Nat.mul_add]
    have hij := carry_spec d i j a
    have hjm := carry_spec d j m a
    have hl := carry_spec d ((i + j) % d) m a
    have hr := carry_spec d i ((j + m) % d) a
    rw [rem_add_reduce, Nat.mod_add_mod] at hl
    rw [rem_add_reduce, Nat.add_mod_mod, ← add_assoc] at hr
    omega

private lemma residues (d i a : ℕ) (hd : 1 ≤ d) :
    (-1 : ℚ) < evResidue d i a ∧
    evResidue d i a ≤ 0 ∧
    (evResidue d i a = 0 ↔ d ∣ i * a) := by
  have hdq : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hr : (evRem d i a : ℚ) < d := Nat.cast_lt.mpr (rem_lt i a hd)
  unfold evResidue
  refine ⟨?_, neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hdq.le), ?_⟩
  · exact neg_lt_neg ((div_lt_one₀ hdq).mpr hr)
  · rw [neg_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero]
    simp only [Nat.ne_of_gt hd, or_false, evRem, ← Nat.dvd_iff_mod_eq_zero]

private lemma sum_le {f g : ℕ → ℕ} :
    ∀ m, (∀ t, t < m → f t ≤ g t) → sumNat f m ≤ sumNat g m
  | 0, _ => Nat.le_refl 0
  | m + 1, h =>
    Nat.add_le_add (sum_le m (fun t ht => h t (Nat.lt_succ_of_lt ht)))
      (h m (Nat.lt_succ_self m))

private lemma dimensions (m : ℕ) (f g : ℕ → ℕ)
    (hle : ∀ t, t < m → f t ≤ g t) :
    sumNat f m = sumNat g m ↔ ∀ t, t < m → f t = g t := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have hprev : ∀ t, t < m → f t ≤ g t := fun t ht => hle t (Nat.lt_succ_of_lt ht)
    have hsum := sum_le m hprev
    have hlast := hle m (Nat.lt_succ_self m)
    simp only [sumNat]
    constructor
    · intro heq t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact (ih hprev).mp (by omega) t ht
      · omega
    · intro heq
      have hp := (ih hprev).mpr (fun t ht => heq t (Nat.lt_succ_of_lt ht))
      have hm := heq m (Nat.lt_succ_self m)
      omega

private lemma cube (ζ : ℚ) : ζ ^ 3 = 1 ↔ ζ = 1 := by
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  simpa only [one_pow] using (hodd.pow_inj (a := ζ) (b := 1))

end OMA.S_mo_126031_Sol

theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  open OMA.S_mo_126031_Sol in
  refine ⟨divisor, multiplication, ⟨residues, ?_, ?_⟩, dimensions, cube⟩
  · intros
    unfold OMA.S_mo_126031.logCovDeriv
    ring
  · intros
    unfold OMA.S_mo_126031.logCovDeriv
    ring
