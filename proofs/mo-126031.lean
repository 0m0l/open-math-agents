import OMAStatements.S_mo_126031
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_126031

namespace OMA.P_mo_126031

theorem splitDiv {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    (x + y) / d = x / d + y / d + (x % d + y % d) / d := by
  calc
    (x + y) / d =
        ((d * (x / d) + x % d) + (d * (y / d) + y % d)) / d := by
      rw [Nat.div_add_mod, Nat.div_add_mod]
    _ = (d * (x / d + y / d) + (x % d + y % d)) / d := by
      congr 1
      ring
    _ = _ := Nat.mul_add_div hd _ _

theorem remAdd (d i j a : ℕ) :
    evRem d ((i + j) % d) a = (evRem d i a + evRem d j a) % d := by
  unfold evRem
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

theorem divDual (d i a : ℕ) (hd : 0 < d) (hi : i < d) :
    inPolarDiv d (d - i) a = inPolarDiv d i a ∧
    (evRem d i a ≠ 0 → evRem d i a + evRem d (d - i) a = d) ∧
    evFloor d i a + evFloor d (d - i) a + inPolarDiv d i a = a := by
  unfold inPolarDiv evRem evFloor
  have ht : i * a + (d - i) * a = d * a := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hi.le]
  have hr := Nat.mod_lt (i * a) hd
  have hs := Nat.mod_lt ((d - i) * a) hd
  have hm := Nat.add_mod_add_ite (i * a) ((d - i) * a) d
  rw [ht, Nat.mul_mod_right, Nat.zero_add] at hm
  have hq := Nat.add_div (a := i * a) (b := (d - i) * a) hd
  rw [ht, Nat.mul_div_cancel_left a hd] at hq
  by_cases h : d ≤ i * a % d + (d - i) * a % d
  · rw [if_pos h] at hm hq
    have hn : i * a % d ≠ 0 := by omega
    have hn' : (d - i) * a % d ≠ 0 := by omega
    refine ⟨by simp [hn, hn'], fun _ => hm.symm, ?_⟩
    simpa [hn] using hq.symm
  · rw [if_neg h] at hm hq
    have hz : i * a % d = 0 := by omega
    have hz' : (d - i) * a % d = 0 := by omega
    refine ⟨by simp [hz, hz'], fun hne => (hne hz).elim, ?_⟩
    simpa [hz] using hq.symm

theorem carryAssoc (d i j m a : ℕ) (hd : 0 < d) :
    evCocycle d i j a + evCocycle d ((i + j) % d) m a =
      evCocycle d i ((j + m) % d) a + evCocycle d j m a := by
  have hr (k : ℕ) : evRem d k a < d := Nat.mod_lt _ hd
  unfold evCocycle
  rw [remAdd, remAdd]
  have hl := splitDiv hd (evRem d i a + evRem d j a) (evRem d m a)
  have hh := splitDiv hd (evRem d i a) (evRem d j a + evRem d m a)
  rw [Nat.div_eq_of_lt (hr m), Nat.mod_eq_of_lt (hr m), Nat.add_zero, Nat.add_assoc] at hl
  rw [Nat.div_eq_of_lt (hr i), Nat.mod_eq_of_lt (hr i), Nat.zero_add] at hh
  omega

end OMA.P_mo_126031

open OMA.P_mo_126031

theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d i a hd _ hi
    exact ⟨Nat.mod_lt _ hd, Nat.div_add_mod _ _, divDual d i a hd hi⟩
  · intro d i j m a hd _ _ _
    have hq : evFloor d (i + j) a =
        evFloor d i a + evFloor d j a + evCocycle d i j a := by
      unfold evFloor evCocycle evRem
      rw [Nat.add_mul]
      exact splitDiv hd _ _
    refine ⟨?_, fun _ => hq, ?_, ?_, carryAssoc d i j m a hd⟩
    · have hi : evRem d i a < d := Nat.mod_lt _ hd
      have hj : evRem d j a < d := Nat.mod_lt _ hd
      have hlt : evCocycle d i j a < 2 := by
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.two_mul]
        omega
      omega
    · intro h
      have he : (i + j) * a = (i + j - d) * a + d * a := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h]
      rw [← hq]
      unfold evFloor
      rw [he, Nat.add_mul_div_left _ _ hd, Nat.add_comm]
    · unfold evCocycle
      rw [Nat.add_comm]
  · intro d i a hd
    have hdq : (0 : ℚ) < d := by exact_mod_cast (show 0 < d from hd)
    have hr : (evRem d i a : ℚ) < d := by
      exact_mod_cast (show evRem d i a < d from Nat.mod_lt _ hd)
    have hn : (0 : ℚ) ≤ evRem d i a := by positivity
    unfold evResidue
    refine ⟨?_, neg_nonpos.mpr (div_nonneg hn hdq.le), ?_⟩
    · have hlt : (evRem d i a : ℚ) / d < 1 := (div_lt_one₀ hdq).mpr hr
      linarith
    · rw [neg_eq_zero, div_eq_zero_iff, or_iff_left hdq.ne', Nat.cast_eq_zero,
        Nat.dvd_iff_mod_eq_zero]
      rfl
  · intros
    unfold logCovDeriv
    ring
  · intros
    unfold logCovDeriv
    ring
  · intro m f g
    induction m with
    | zero => simp [sumNat]
    | succ m ih =>
      intro h
      have hl : ∀ t, t < m → f t ≤ g t := fun t ht => h t (by omega)
      have hle : sumNat f m ≤ sumNat g m := by
        clear ih h
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [sumNat, sumNat]
          exact Nat.add_le_add (ih (fun t ht => hl t (by omega))) (hl m (by omega))
      have hm := h m (by omega)
      constructor
      · intro he t ht
        rw [sumNat, sumNat] at he
        by_cases htm : t = m
        · subst t
          omega
        · exact (ih hl).mp (by omega) t (by omega)
      · intro he
        rw [sumNat, sumNat, (ih hl).mpr (fun t ht => he t (by omega)), he m (by omega)]
  · intro z
    constructor
    · intro h
      have ho : Odd (3 : ℕ) := ⟨1, by decide⟩
      have hs : StrictMono (fun x : ℚ => x ^ (3 : ℕ)) := ho.strictMono_pow
      apply hs.injective
      simpa using h
    · rintro rfl
      norm_num
