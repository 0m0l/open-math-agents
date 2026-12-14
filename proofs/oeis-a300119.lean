import OMAStatements.S_oeis_a300119
import Mathlib

namespace OMA.P_oeis_a300119

open OMA.S_oeis_a300119

private lemma height_hits (h : Converges) (n : ℕ+) : (collatz^[height n]) n = 1 :=
  Nat.sInf_mem (h n)

private lemma height_one : height 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {i | (collatz^[i]) (1 : ℕ+) = 1}) rfl)

private lemma height_pos (h : Converges) {n : ℕ+} (hn : n ≠ 1) : 0 < height n := by
  by_contra! hzero
  have hh := height_hits h n
  rw [Nat.eq_zero_of_le_zero hzero] at hh
  exact hn hh

private lemma height_iterate {n : ℕ+} {j : ℕ} (hj : j ≤ height n) :
    height ((collatz^[j]) n) = height n - j := by
  have he := Nat.sInf_add (p := fun i => (collatz^[i]) n = 1) hj
  simp only [Function.iterate_add_apply] at he
  change height ((collatz^[j]) n) + j = height n at he
  omega

private lemma ancestor_height {n : ℕ+} {d : ℕ} (hd : d ≤ height n) :
    height (ancestor n d) = d := by
  rw [ancestor, height_iterate (Nat.sub_le _ _)]
  omega

private lemma ancestor_root (h : Converges) (n : ℕ+) : ancestor n 0 = 1 := by
  simpa only [ancestor, Nat.sub_zero] using height_hits h n

private lemma ancestor_self (n : ℕ+) : ancestor n (height n) = n := by
  simp [ancestor]

private lemma ancestor_ancestor {n : ℕ+} {c d : ℕ} (hc : c ≤ d) (hd : d ≤ height n) :
    ancestor (ancestor n d) c = ancestor n c := by
  change (collatz^[height (ancestor n d) - c]) (ancestor n d) = ancestor n c
  rw [ancestor_height hd]
  change (collatz^[d - c]) ((collatz^[height n - d]) n) = (collatz^[height n - c]) n
  rw [← Function.iterate_add_apply, show d - c + (height n - d) = height n - c by omega]

private lemma levels_bdd (n k : ℕ+) : BddAbove (meetingLevels n k) :=
  ⟨height n, fun _ hd => hd.1⟩

private lemma zero_mem (h : Converges) (n k : ℕ+) : 0 ∈ meetingLevels n k :=
  ⟨Nat.zero_le _, Nat.zero_le _, (ancestor_root h n).trans (ancestor_root h k).symm⟩

private noncomputable def depth (n k : ℕ+) : ℕ := sSup (meetingLevels n k)

private lemma depth_mem (h : Converges) (n k : ℕ+) : depth n k ∈ meetingLevels n k :=
  Nat.sSup_mem ⟨0, zero_mem h n k⟩ (levels_bdd n k)

private lemma le_depth {n k : ℕ+} {d : ℕ} (hd : d ∈ meetingLevels n k) : d ≤ depth n k :=
  le_csSup (levels_bdd n k) hd

private lemma height_T (h : Converges) (n k : ℕ+) : height (T n k) = depth n k :=
  ancestor_height (depth_mem h n k).1

private lemma ancestors_T (h : Converges) {n k : ℕ+} {d : ℕ} (hd : d ≤ depth n k) :
    ancestor (T n k) d = ancestor n d ∧ ancestor (T n k) d = ancestor k d := by
  have hm := depth_mem h n k
  refine ⟨ancestor_ancestor hd hm.1, ?_⟩
  change ancestor (ancestor n (depth n k)) d = ancestor k d
  rw [hm.2.2]
  exact ancestor_ancestor hd hm.2.1

private lemma levels_symm (n k : ℕ+) : meetingLevels n k = meetingLevels k n := by
  ext d
  constructor <;> rintro ⟨hn, hk, he⟩ <;> exact ⟨hk, hn, he.symm⟩

private lemma T_comm (h : Converges) (n k : ℕ+) : T n k = T k n := by
  have he := congrArg sSup (levels_symm n k)
  change depth n k = depth k n at he
  change ancestor n (depth n k) = ancestor k (depth k n)
  rw [← he]
  exact (depth_mem h n k).2.2

private lemma T_self (h : Converges) (n : ℕ+) : T n n = n := by
  have ht : height n ∈ meetingLevels n n := ⟨le_rfl, le_rfl, rfl⟩
  have he := le_antisymm (depth_mem h n n).1 (le_depth ht)
  change ancestor n (depth n n) = n
  rw [he, ancestor_self]

private lemma T_one (h : Converges) (n : ℕ+) : T n 1 = 1 := by
  have ht := (depth_mem h n 1).2.1
  rw [height_one] at ht
  change ancestor n (depth n 1) = 1
  rw [Nat.eq_zero_of_le_zero ht, ancestor_root h]

private lemma levels_through (h : Converges) (m n k : ℕ+) (d : ℕ) :
    d ∈ meetingLevels m (T n k) ↔ d ∈ meetingLevels m n ∧ d ∈ meetingLevels m k := by
  have hm := depth_mem h n k
  constructor
  · rintro ⟨hdm, ht, he⟩
    rw [height_T h] at ht
    obtain ⟨hen, hek⟩ := ancestors_T h ht
    exact ⟨⟨hdm, ht.trans hm.1, he.trans hen⟩, ⟨hdm, ht.trans hm.2.1, he.trans hek⟩⟩
  · rintro ⟨⟨hdm, hdn, hen⟩, ⟨_, hdk, hek⟩⟩
    have hnk : d ∈ meetingLevels n k := ⟨hdn, hdk, hen.symm.trans hek⟩
    have hd := le_depth hnk
    exact ⟨hdm, (height_T h n k).symm ▸ hd, hen.trans (ancestors_T h hd).1.symm⟩

private lemma T_assoc (h : Converges) (m n k : ℕ+) : T m (T n k) = T (T m n) k := by
  have hs : meetingLevels m (T n k) = meetingLevels (T m n) k := by
    ext d
    rw [levels_through h, levels_symm (T m n) k, levels_through h]
    constructor
    · rintro ⟨⟨hm, hn, hmn⟩, ⟨_, hk, hmk⟩⟩
      exact ⟨⟨hk, hm, hmk.symm⟩, ⟨hk, hn, hmk.symm.trans hmn⟩⟩
    · rintro ⟨⟨hk, hm, hkm⟩, ⟨_, hn, hkn⟩⟩
      exact ⟨⟨hm, hn, hkm.symm.trans hkn⟩, ⟨hm, hk, hkm.symm⟩⟩
  have he := congrArg sSup hs
  change depth m (T n k) = depth (T m n) k at he
  change ancestor m (depth m (T n k)) = ancestor (T m n) (depth (T m n) k)
  rw [← he]
  have hm := (levels_through h m n k _).mp (depth_mem h m (T n k))
  exact (ancestors_T h (le_depth hm.1)).1.symm

private lemma collatz_mul_two (n : ℕ+) : collatz (n * 2) = n := by
  apply PNat.coe_inj.mp
  change (if ((n * 2 : ℕ+) : ℕ) % 2 = 0 then ((n * 2 : ℕ+) : ℕ) / 2
    else 3 * ((n * 2 : ℕ+) : ℕ) + 1) = (n : ℕ)
  rw [PNat.mul_coe]
  simp only [PNat.val_ofNat, Nat.mul_mod_left, if_true]
  omega

private lemma mul_two_ne_one (n : ℕ+) : n * 2 ≠ 1 := by
  have hp := n.pos
  intro h
  have hv := PNat.coe_inj.mpr h
  simp only [PNat.mul_coe, PNat.val_ofNat] at hv
  omega

private lemma height_mul_two (h : Converges) (n : ℕ+) :
    height (n * 2) = height n + 1 := by
  have hp : 1 ≤ height (n * 2) := height_pos h (mul_two_ne_one n)
  have he := height_iterate hp
  simp only [Function.iterate_one, collatz_mul_two] at he
  omega

private lemma height_mul_power (h : Converges) (n : ℕ+) (j : ℕ) :
    height (n * 2 ^ j) = height n + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, height_mul_two h, ih, Nat.add_assoc]

private lemma iterate_mul_power (n : ℕ+) (j : ℕ) : (collatz^[j]) (n * 2 ^ j) = n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply, collatz_mul_two, ih]

private lemma T_mul_power (h : Converges) (n : ℕ+) (j : ℕ) : T (n * 2 ^ j) n = n := by
  have hh := height_mul_power h n j
  have he : ancestor (n * 2 ^ j) (height n) = n := by
    rw [ancestor, hh, Nat.add_sub_cancel_left, iterate_mul_power]
  have hd : height n ∈ meetingLevels (n * 2 ^ j) n :=
    ⟨by omega, le_rfl, he.trans (ancestor_self n).symm⟩
  have hdepth := le_antisymm (depth_mem h (n * 2 ^ j) n).2.1 (le_depth hd)
  change ancestor (n * 2 ^ j) (depth (n * 2 ^ j) n) = n
  rw [hdepth, he]

private lemma collatz_eq_one {n : ℕ+} (h : collatz n = 1) : n = 2 := by
  have he := PNat.coe_inj.mpr h
  change (if (n : ℕ) % 2 = 0 then (n : ℕ) / 2 else 3 * (n : ℕ) + 1) = 1 at he
  apply PNat.coe_inj.mp
  change (n : ℕ) = 2
  have hp := n.pos
  split at he <;> omega

private lemma ancestor_two (h : Converges) {n : ℕ+} (hn : n ≠ 1) : ancestor n 1 = 2 := by
  have hp : 1 ≤ height n := height_pos h hn
  have he := ancestor_root h (ancestor n 1)
  rw [ancestor, ancestor_height hp, Nat.sub_zero, Function.iterate_one] at he
  exact collatz_eq_one he

private lemma T_eq_one_iff (h : Converges) (n k : ℕ+) : T n k = 1 ↔ n = 1 ∨ k = 1 := by
  constructor
  · intro he
    by_contra! hn
    have hd : 1 ∈ meetingLevels n k :=
      ⟨height_pos h hn.1, height_pos h hn.2, (ancestor_two h hn.1).trans (ancestor_two h hn.2).symm⟩
    have hl := le_depth hd
    rw [← height_T h, he, height_one] at hl
    omega
  · rintro (rfl | rfl)
    · rw [T_comm h, T_one h]
    · exact T_one h n

end OMA.P_oeis_a300119

theorem OMA.solution : type_of% @OMA.S_oeis_a300119.main := by
  intro h m n k
  open OMA.P_oeis_a300119 in
  exact ⟨T_self h n, T_comm h n k, T_assoc h m n k, T_one h n,
    T_mul_power h n k, T_eq_one_iff h n k⟩
