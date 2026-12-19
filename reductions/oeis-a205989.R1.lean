import OMAStatements.S_oeis_a205989
import Mathlib

/-!
# An unconditional interval for Wilson's decimal block conjecture

In the interval k < 3N/2, a composite denominator coprime to ten has
a nonunit remainder alone in its block. This excludes even prime powers
whose period might exceed N. Here N is the number of decimal blocks.

Source: https://oeis.org/A205989
-/

namespace OMA.R_oeis_a205989_R1
open OMA.S_oeis_a205989

private theorem cop_mod {a k : ℕ} : (a % k).Coprime k ↔ a.Coprime k := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm k a]

private theorem last_block {N k : ℕ} (hn : 10 ≤ N) (hk : 0 < k)
    (small : 2*k < 3*N) (cover : (∀ a < N, ∃ i : ℕ, N * (10^i % k) / k = a)) : N ≤ k ∧ Nat.Coprime 10 k := by
  obtain ⟨i,hi⟩ := cover (N-1) (by omega)
  have hlo := (Nat.le_div_iff_mul_le hk).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (10^i) hk
  have h : N * k ≤ N * (10^i % k) + k := by omega
  have hr' : 10^i % k + 1 = k := by
    by_contra ne
    have := Nat.mul_le_mul_left N (show 10^i % k + 2 ≤ k by omega)
    nlinarith
  have nk : N ≤ k := by nlinarith [congrArg (N * ·) hr']
  refine ⟨nk, ?_⟩
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hr'
    omega
  apply Nat.Coprime.of_dvd_left (dvd_pow_self 10 nz)
  rw [← cop_mod, show 10^i % k = k-1 by omega, Nat.coprime_self_sub_left hk]
  exact Nat.coprime_one_left k

private theorem middle {N m : ℕ} (hm : 2 ≤ m) (co : N.Coprime m) :
    ∃ j < m, m ≤ 3*(N*j % m) ∧ 3*(N*j % m) ≤ 2*m := by
  let _ : NeZero m := ⟨by omega⟩
  let z : ZMod m := (N : ZMod m)⁻¹ * ↑(m/2)
  refine ⟨z.val, ZMod.val_lt _, ?_⟩
  have inv : (N : ZMod m)⁻¹ * N = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul co
  have eq : N * z.val % m = m/2 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, mul_comm (N : ZMod m), inv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : m/2 < m)]
  rw [eq]
  omega

/-- The nonunit d*j is the sole integer in the block with index N*j/m. -/
private theorem isolate {N d m j r : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (small : 2*(d*m) < 3*N) (lo : m ≤ 3*(N*j % m)) (hi : 3*(N*j % m) ≤ 2*m)
    (eq : N*r/(d*m) = N*j/m) : r = d*j := by
  have pos : 0 < d*m := by positivity
  have l := (Nat.le_div_iff_mul_le pos).mp eq.ge
  have h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le eq.le)
  have id := congrArg (d * ·) (Nat.mod_add_div (N*j) m)
  have l' := Nat.mul_le_mul_left d lo
  have h' := Nat.mul_le_mul_left d hi
  rcases lt_trichotomy r (d*j) with hr | hr | hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, h', id, l]
  · exact hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, l', id, h]

theorem prime_of_cover {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : 2*k < 3*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k.Prime := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  by_contra np
  obtain ⟨d,dvd,hd,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ k)).mp np
  obtain ⟨m,rfl⟩ := dvd
  have hm : 2 ≤ m := by
    by_contra! h
    nlinarith
  obtain ⟨j,hj,lo,hi⟩ := middle hm ((co.pow_left n).of_dvd_right (dvd_mul_left _ _))
  have a : 10^n*j/m < 10^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  obtain ⟨i,eq⟩ := cover _ a
  have unit := cop_mod.mpr (co.pow_left i)
  rw [isolate hm hd small lo hi eq] at unit
  have dd := (unit.of_dvd_left (dvd_mul_right d j)).eq_one_of_dvd (dvd_mul_right d m)
  omega

private theorem rem_pow (p i : ℕ) : ((10 : ZMod p)^i).val = 10^i % p := by
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem candidate_of_small {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : 2*k < 3*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k ∈ Cands n := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  have pr := prime_of_cover hn hk small cover
  let _ : Fact k.Prime := ⟨pr⟩
  have ten : (10 : ZMod k) ≠ 0 := by
    intro h
    have := ZMod.val_inv_mul co
    rw [Nat.cast_ofNat, h, mul_zero] at this
    exact zero_ne_one this
  refine ⟨pr,nk,?_⟩
  let D := orderOf (10 : ZMod k)
  have dvd : D ∣ k-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ten)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos dvd (by omega)
  let f := fun i : ℕ => 10^n * (10^i % k) / k
  have sub : Finset.range (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    refine Finset.mem_image.mpr ⟨i % D, Finset.mem_range.mpr (Nat.mod_lt i dp), ?_⟩
    unfold f D
    rw [← rem_pow, pow_mod_orderOf, rem_pow]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_range] at bound
  obtain ⟨m,hm⟩ := dvd
  change D = _
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left D (show 2 ≤ m+1+1 by omega)
    omega

private theorem residue {p r : ℕ} (hp : p.Prime) (hp' : 10 < p)
    (full : orderOf (10 : ZMod p) = p-1) (hr : 0 < r) (rp : r < p) :
    ∃ i : ℕ, 10^i % p = r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ten : (10 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast p 10
    rw [Nat.cast_ofNat, Nat.mod_eq_of_lt hp'] at h
    intro hz
    simp [hz] at h
  let f := fun i : ℕ => ((10 : ZMod p)^i).val
  have sub : (Finset.range (p-1)).image f ⊆ Finset.Ico 1 p := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have ne : f i ≠ 0 := by
      intro he
      have hh := ZMod.natCast_zmod_val ((10 : ZMod p)^i)
      rw [show ((10 : ZMod p)^i).val = 0 from he, Nat.cast_zero] at hh
      exact pow_ne_zero i ten hh.symm
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ne, ZMod.val_lt _⟩
  have inj : Set.InjOn f ↑(Finset.range (p-1)) := by
    intro i hi j hj eq
    apply pow_injOn_Iio_orderOf (x := (10 : ZMod p))
    · rw [full]; exact Finset.mem_range.mp hi
    · rw [full]; exact Finset.mem_range.mp hj
    · simpa only [f, ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod p) eq
  have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj,
    Finset.card_range, Nat.card_Ico])
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e.symm ▸ (Finset.mem_Ico.mpr ⟨hr,rp⟩) :
    r ∈ (Finset.range (p-1)).image f)
  exact ⟨i,(rem_pow p i).symm.trans hi⟩

theorem covers_candidate {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ Cands n) :
    (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % p) / p = a) := by
  obtain ⟨pr,ge,full⟩ := hp
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have lt : 10^n < p := by
    refine lt_of_le_of_ne ge ?_
    intro e
    have dv : 2 ∣ p := e ▸ dvd_pow (by decide : 2 ∣ 10) (by omega : n ≠ 0)
    have := (Nat.dvd_prime pr).mp dv
    omega
  intro a ha
  let r := a*p / 10^n + 1
  have base : a*p < 10^n*r := by
    unfold r
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (a*p) (10^n)
    have := Nat.mod_lt (a*p) (by positivity : 0 < 10^n)
    omega
  have upper : 10^n*r < (a+1)*p := by
    unfold r
    rw [mul_add,mul_one,add_mul,one_mul]
    have := Nat.mul_div_le (a*p) (10^n)
    omega
  have rp : r < p := by
    have hh := Nat.mul_le_mul_right p ha
    by_contra! h
    have := Nat.mul_le_mul_left (10^n) h
    exact (upper.trans_le hh).not_ge this
  obtain ⟨i,hi⟩ := residue (r := r) pr (by omega) full (Nat.succ_pos _) rp
  refine ⟨i, ?_⟩
  rw [hi]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pr.pos).mpr upper))
    ((Nat.le_div_iff_mul_le pr.pos).mpr base.le)

/-- Long division, including the initial block and any nonrepeating prefix. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → 0 < k → (AllBlocks n k ↔ (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a))

/-- Only a gap reaching at least half the block count can cause trouble. -/
def H2 : Prop := ∀ n p : ℕ, 1 ≤ n → IsLeast (Cands n) p →
  ∀ k : ℕ, 3 * 10^n ≤ 2*k → k < p → ¬ (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205989.main := by
  intro bridge large n hn p hp
  have pp := hp.1.1.pos
  refine ⟨⟨pp, (bridge n p hn pp).mpr (covers_candidate hn hp.1)⟩, ?_⟩
  intro k hk
  have cover := (bridge n k hn hk.1).mp hk.2
  by_cases small : 2*k < 3*10^n
  · exact hp.2 (candidate_of_small hn hk.1 small cover)
  · exact le_of_not_gt fun lt => large n p hn hp k (by omega) lt cover

end OMA.R_oeis_a205989_R1
