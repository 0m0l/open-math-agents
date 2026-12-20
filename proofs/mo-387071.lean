import OMAStatements.S_mo_387071
import Mathlib

private lemma iterC {G : Type} [Group G] (c a : G) (h : c*a*c⁻¹=a^2) (k : ℕ) : c^k*a*(c^k)⁻¹=a^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_inv_rev, show c^k*c*a*(c⁻¹*(c^k)⁻¹) = c^k*(c*a*c⁻¹)*(c^k)⁻¹ by group, h, ← conj_pow, ih, ← pow_mul, pow_succ]

private lemma numC (n : ℕ) (hn : 0 < n) (h : n ∣ 2^n-1) : n=1 := by
  by_contra H
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime H
  have hd : p ∣ n := Nat.minFac_dvd n
  have he : (2 : ZMod p)^n=1 := by
    have hh := (ZMod.natCast_eq_zero_iff (2^n-1) p).mpr (hd.trans h)
    rw [Nat.cast_sub (Nat.two_pow_pos n : 1 ≤ 2^n)] at hh
    push_cast at hh
    exact sub_eq_zero.mp hh
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ≠ 0 := by intro e; simp [e, hn.ne'] at he
  let d := orderOf (2 : ZMod p)
  have hdn : d ∣ n := orderOf_dvd_of_pow_eq_one he
  have hdp : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hdo : d ≠ 1 := by
    intro e
    have eq := orderOf_eq_one_iff.mp e
    have : (1 : ZMod p)=0 := by linear_combination eq
    exact one_ne_zero this
  have hm := Nat.minFac_le_of_dvd (Nat.minFac_prime hdo).two_le ((Nat.minFac_dvd d).trans hdn)
  have hl := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) ((Nat.minFac_dvd d).trans hdp)
  change p ≤ d.minFac at hm
  exact (Nat.not_lt_of_ge (hm.trans hl)) (Nat.sub_lt hp.pos (by decide))

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  let c := b⁻¹*a*b
  let n := orderOf a
  have hc : c^n=1 := by
    change (b⁻¹*a*b)^orderOf a=1
    simpa using (conj_pow (a := b⁻¹) (b := a) (i := orderOf a)).trans (by simp)
  have hh := iterC c a h n
  rw [hc] at hh
  simp only [one_mul, inv_one, mul_one] at hh
  have he : a^(2^n-1)=1 := by
    apply mul_right_cancel (b := a)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.two_pow_pos n), ← hh]
  have hn := numC n (orderOf_pos a) (orderOf_dvd_of_pow_eq_one he)
  have ha := orderOf_eq_one_iff.mp hn
  refine ⟨ha, fun hg => ?_⟩
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  exact ⟨b, by simpa [ha, Subgroup.zpowers_eq_closure] using hg⟩
