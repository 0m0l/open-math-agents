import OMAStatements.S_mo_455317
import Mathlib.Tactic

open OMA.S_mo_455317

namespace FermatHelpers

variable {K : Type} [Field K]

lemma cube {w : K} (h : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * h

lemma doubleAct {w x y : K} (h : w ^ 3 = 1) (n : ℕ)
    (a : w ^ n * x = y) (b : w ^ n * y = x) : x = y := by
  have c : (w ^ n) ^ 3 = 1 := by rw [pow_right_comm, h, one_pow]
  calc
    x = (w ^ n) ^ 3 * x := by rw [c, one_mul]
    _ = y := by rw [show (w ^ n) ^ 3 * x = w ^ n * (w ^ n * (w ^ n * x)) by ring, a, b, a]

lemma nonzero [CharZero K] {I : K} (h : I ^ 2 = -1) : 2 * I ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  intro e
  simp [e] at h

end FermatHelpers

open FermatHelpers

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_455317.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ I w hi hw
    have h3 := cube hw
    have h6 : w ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]
    have hn := nonzero hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨x,y⟩ hp
      simp only [FermatCurve, DiagConic, Set.mem_ofPred_eq, mul_pow, h6, h3,
        one_mul, ← pow_mul, show 3 * 2 = 6 by rfl] at hp ⊢
      exact ⟨hp, hp, hp, trivial, trivial⟩
    · rintro ⟨x,y⟩ hp
      simp only [FermatCurve, DiagConic, Set.mem_ofPred_eq, neg_sq,
        show (-x) ^ 4 = x ^ 4 by ring, show (-y) ^ 4 = y ^ 4 by ring,
        ← pow_mul, show 2 * 2 = 4 by rfl] at hp ⊢
      exact ⟨hp, hp, hp, trivial, trivial⟩
    · intro t ht
      have e : I - I * (t ^ 2 - 1) / (t ^ 2 + 1) = 2 * I / (t ^ 2 + 1) := by
        field_simp
        ring
      simp only [DiagConic, Set.mem_ofPred_eq, conicParam]
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        linear_combination (t ^ 2 + 1) ^ 2 * hi
      · intro he
        have hx := congrArg Prod.fst he
        dsimp at hx
        exact div_ne_zero hn ht (e.symm.trans (sub_eq_zero.mpr hx.symm))
      · rw [e, div_eq_iff (div_ne_zero hn ht)]
        ring
    · rintro ⟨x,y⟩ hp hne
      change x ^ 2 + y ^ 2 + 1 = 0 at hp
      have hx : I - x ≠ 0 := by
        intro he
        have ex := sub_eq_zero.mp he
        apply hne
        refine Prod.ext ex.symm ?_
        change y = 0
        apply sq_eq_zero_iff.mp
        rw [← ex] at hp
        linear_combination hp - hi
      have e : (y / (I - x)) ^ 2 + 1 = 2 * I / (I - x) := by
        field_simp
        linear_combination hp - hi
      simp only [conicParam, e]
      refine ⟨div_ne_zero hn hx, Prod.ext ?_ ?_⟩
      · dsimp
        rw [div_eq_iff (div_ne_zero hn hx)]
        field_simp
        linear_combination I * hp - I * hi
      · dsimp
        rw [div_eq_iff (div_ne_zero hn hx)]
        ring
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
    · intro K _ _ w hw a b p q act h k
      exact Prod.ext (doubleAct (cube hw) a.val (congrArg Prod.fst h) (congrArg Prod.fst k))
        (doubleAct (cube hw) b.val (congrArg Prod.snd h) (congrArg Prod.snd k))
    · intro K _ w hw i j h
      rw [ZMod.natCast_eq_zero_iff] at h
      refine ⟨by omega, by omega, ?_⟩
      intro x y
      obtain ⟨k,hk⟩ := h
      calc
        _ = w ^ (i + j + 2) * (x ^ i * y ^ j) := by simp only [mul_pow, pow_add]; ring
        _ = _ := by rw [hk, pow_mul, hw, one_pow, one_mul]
    · intro K _ w hw i j h x y
      rw [ZMod.natCast_eq_zero_iff] at h
      obtain ⟨k,hk⟩ := h
      calc
        _ = w ^ (i + 2 * j) * w ^ 3 * (x ^ i * y ^ j) := by
          rw [pow_add, pow_mul, mul_pow, mul_pow]
          ring
        _ = _ := by rw [hk, pow_mul, hw, one_pow, one_mul, one_mul]
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro K _ _ x y z a b c
      change (z - x) ^ 2 + y ^ 2 = 0 at a
      change (z + x) ^ 2 - y ^ 2 = 0 at b
      change z * x = 0 at c
      have hy : y = 0 := by
        apply sq_eq_zero_iff.mp
        linear_combination a / 2 - b / 2 + 2 * c
      subst y
      rcases mul_eq_zero.mp c with h | h <;> subst_vars <;> simp_all
    · intro K _ _ I hi p q hp hq
      change p.1 ^ 4 + p.2 ^ 4 + 1 = 0 at hp
      change q.1 ^ 4 + q.2 ^ 4 + 1 = 0 at hq
      simp only [enriquesFactor, neg_sq]
      refine ⟨trivial, trivial, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination hp + hq
      · linear_combination hp
      · linear_combination hp
      · linear_combination hp
      · linear_combination hp
      intro t u ht hu a b
      simp only [conicParam, Prod.mk.injEq] at a b
      simp only [quarticBranch, Fin.val_zero, Fin.val_one, mul_pow,
        a.1, a.2, b.1, b.2]
      constructor
      · field_simp
        linear_combination (t ^ 2 - 1) * (u ^ 2 - 1) * ((t * u - 1) ^ 2 + (t + u) ^ 2) * hi
      constructor
      · field_simp
        linear_combination 4 * t * u * ((t * u - 1) ^ 2 + (t + u) ^ 2) * hi
      · field_simp
        linear_combination ((t ^ 2 - 1) * (u ^ 2 - 1) + 4 * t * u) *
          ((t * u - 1) ^ 2 + (t + u) ^ 2) * hi
