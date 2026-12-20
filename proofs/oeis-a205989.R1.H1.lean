import OMAReductions.R_oeis_a205989_R1

-- David W. Wilson's A205989. Statement by Sudharsan Rajendiran,
-- reduction by @ddanila. Use fixed-width decimal words, including leading zeros.
open OMA.S_oeis_a205989

namespace Decimal227

def unpack {n : ℕ} (x : Fin (10^n)) (t : Fin n) : Fin 10 :=
  ⟨x.val / 10^(n-1-t.val) % 10, Nat.mod_lt _ (by decide)⟩

lemma words (n : ℕ) : Function.Bijective (@unpack n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro a b h
  have go (m : ℕ) (hm : m ≤ n) :
      a.val / 10^(n-m) = b.val / 10^(n-m) := by
    induction m with
    | zero => simp [Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt]
    | succ m ih =>
      have hd := congrArg Fin.val (congrFun h ⟨m, hm⟩)
      change a.val / 10^(n-1-m) % 10 = b.val / 10^(n-1-m) % 10 at hd
      have hp := ih (by omega)
      rw [show n-m = (n-1-m)+1 by omega, pow_succ,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hp
      rw [show n-m.succ = n-1-m by omega]
      omega
  exact Fin.ext (by simpa using go n le_rfl)

def window (n k i : ℕ) : Fin (10^n) :=
  ⟨10^(i+n) / k % 10^n, Nat.mod_lt _ (by positivity)⟩

lemma value (n k i : ℕ) :
    (window n k i).val = 10^n * (10^i % k) / k := by
  unfold window
  dsimp only
  rw [← Nat.mod_mul_left_div_self, Nat.add_comm i n, pow_add, Nat.mul_mod_mul_left]

lemma place (n k i : ℕ) (t : Fin n) :
    (unpack (window n k i) t).val = digit k (i+1+t.val) := by
  let s := n-1-t.val
  have hs : 10^s * 10 ∣ (10:ℕ)^n := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow _ (by unfold s; omega)
  change (10^(i+n) / k % 10^n) / 10^s % 10 = 10^(i+1+t.val) / k % 10
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hs, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, show i+n = i+1+t.val+s by unfold s; omega,
    pow_add, Nat.mul_div_mul_right _ _ (by positivity)]

end Decimal227

open Decimal227

theorem OMA.solution : OMA.R_oeis_a205989_R1.H1 := by
  intro n k _ _
  constructor
  · intro cover a ha
    let x : Fin (10^n) := ⟨a, ha⟩
    obtain ⟨j, hj, hit⟩ := cover (fun t => (unpack x t).val) (fun t => (unpack x t).isLt)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have he : window n k i = x := by
      apply (words n).injective
      funext t
      exact Fin.ext ((place n k i t).trans (hit t))
    exact ⟨i, (value n k i).symm.trans (congrArg Fin.val he)⟩
  · intro cover b hb
    obtain ⟨x, hx⟩ := (words n).surjective (fun t => ⟨b t, hb t⟩)
    obtain ⟨i, hi⟩ := cover x.val x.isLt
    have he : window n k i = x := Fin.ext ((value n k i).trans hi)
    refine ⟨i+1, by omega, fun t => ?_⟩
    rw [← place, he, hx]

