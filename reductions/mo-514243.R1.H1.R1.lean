import OMAReductions.R_mo_514243_R1
import Mathlib

/-!
Let q be the first row with an omitted interior entry and a the last cutoff.
The vertical profile with cutoff q-2 bounds every earlier row from above.
Reflection in the last row then forces R-a < q.

For every prime power w = p^e in [R-a,q] above the first cutoff, the
polynomial (1+X)^r has just one copy of (1+X)^(r-w) in the selected
prefix modulo p, and that copy is complete. Summing gives p | 2^d-d,
where d = q-w. In particular neither q nor q-1 can be a prime power.
The two residual problems concern the tail only. They differ according
to whether the bottom row or the first incomplete row limits this interval.

Credit: @para1lel. The prime-power method was inspired by @wtho704's
notes #2409485 and #2409497 on mo-514243 for straight lines. Here the
interval and obstruction apply to arbitrary down-sets. The vertical sum
and reflection lemmas are from @wispiANt's parent reduction #118547.
-/

namespace OMA.R_mo_514243_R1_H1_R1

open Finset Polynomial OMA.R_mo_514243_R1

/-- Every cutoff in the tail is smaller than the bottom reflected width. -/
def H1 : Prop :=
  ∀ R q : ℕ, R % 2 = 0 → 2 ≤ q → q < R → ∀ k : ℕ → ℕ,
    k q + 2 ≤ q → (∀ r, q ≤ r → r < R → k (r+1) ≤ k r) →
    k R + k (R-1) + 3 ≤ R → R < q + k R → k q + k R < R →
    (∀ p e : ℕ, p.Prime → 0 < e → R ≤ p^e + k R → p^e ≤ q →
      let d := q - p^e
      p + d ≤ 2^d ∧ p ∣ 2^d - d) →
    (∑ r ∈ Icc q R, ∑ j ∈ range (k r + 1), r.choose j) + 2^q ≠ 2^R + q

/-- The first incomplete row extends to or beyond the bottom reflected width. -/
def H2 : Prop :=
  ∀ R q : ℕ, R % 2 = 0 → 2 ≤ q → q < R → ∀ k : ℕ → ℕ,
    k q + 2 ≤ q → (∀ r, q ≤ r → r < R → k (r+1) ≤ k r) →
    k R + k (R-1) + 3 ≤ R → R < q + k R → R ≤ k q + k R →
    (∀ p e : ℕ, p.Prime → 0 < e → k q < p^e → p^e ≤ q →
      let d := q - p^e
      p + d ≤ 2^d ∧ p ∣ 2^d - d) →
    (∑ r ∈ Icc q R, ∑ j ∈ range (k r + 1), r.choose j) + 2^q ≠ 2^R + q

lemma prefix_mod {p e r k : ℕ} [Fact p.Prime] (hw : p^e ≤ r)
    (hl : r ≤ p^e + k) (hk : k < p^e) :
    (∑ j ∈ range (k+1), (r.choose j : ZMod p)) = 2^(r-p^e) := by
  have hpoly : (X + 1 : (ZMod p)[X])^r =
      X^(p^e) * (X + 1)^(r-p^e) + (X + 1)^(r-p^e) := by
    conv_lhs => rw [← Nat.add_sub_of_le hw, pow_add, add_pow_expChar_pow _ _ p e]
    rw [one_pow, add_mul, one_mul]
  calc
    _ = ∑ j ∈ range (k+1), ((r-p^e).choose j : ZMod p) := by
      refine sum_congr rfl fun j hj => ?_
      have hjw : j < p^e := (Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hk
      rw [← coeff_X_add_one_pow, hpoly, coeff_add, coeff_X_pow_mul',
        if_neg (not_le.mpr hjw), zero_add, coeff_X_add_one_pow]
    _ = ∑ j ∈ range (r-p^e+1), ((r-p^e).choose j : ZMod p) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp only [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    _ = _ := by
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

lemma geom_tail {S : Type} [CommRing S] (m q R : ℕ) (hm : m ≤ q) (hq : q ≤ R) :
    (∑ r ∈ Icc q R, (2 : S)^(r-m)) = 2^(R-m+1) - 2^(q-m) := by
  induction R, hq using Nat.le_induction with
  | base => rw [Icc_self, sum_singleton, pow_succ]; ring
  | succ R hR ih =>
    rw [sum_Icc_succ_top (by omega), ih, show R + 1 - m = R - m + 1 by omega, pow_succ _ (R-m+1)]
    ring

lemma gap {R q : ℕ} {k : ℕ → ℕ} (hq : q ≤ R)
    (hb : ∀ r, q ≤ r → r ≤ R → k R ≤ k r ∧ k r ≤ k q)
    (heq : (∑ r ∈ Icc q R, ∑ j ∈ range (k r + 1), r.choose j) + 2^q = 2^R + q)
    (p e : ℕ) (hp : p.Prime) (he : 0 < e) (hlo : R ≤ p^e + k R)
    (hhi : k q < p^e) (hw : p^e ≤ q) :
    let d := q - p^e
    p + d ≤ 2^d ∧ p ∣ 2^d - d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (∑ r ∈ Icc q R, ∑ j ∈ range (k r + 1), (r.choose j : ZMod p)) =
      (2 : ZMod p)^(R-p^e+1) - 2^(q-p^e) := by
    rw [← geom_tail _ _ _ hw hq]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨hrq, hrR⟩ := mem_Icc.mp hr
    obtain ⟨h₁, h₂⟩ := hb r hrq hrR
    exact prefix_mod (hw.trans hrq) (by omega) (h₂.trans_lt hhi)
  have hpow (r : ℕ) (hr : p^e ≤ r) : (2 : ZMod p)^r = 2^(r-p^e+1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add, ZMod.pow_card_pow]
    rw [pow_succ]
  have hz := congrArg (fun n : ℕ => (n : ZMod p)) heq
  push_cast at hz
  rw [ht, hpow q hw, hpow R (hw.trans hq), pow_succ _ (q-p^e)] at hz
  have hzero : ((p^e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self _ he.ne')
  have heq' : q-p^e ≡ 2^(q-p^e) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sub hw, hzero, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination -hz
  have hlt : q-p^e < 2^(q-p^e) := Nat.lt_two_pow_self
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp heq'
  exact ⟨by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd; omega, hd⟩

lemma width {R q : ℕ} {k : ℕ → ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hqr : q < R)
    (hcap : ∀ r, 2 ≤ r → r ≤ R → k r ≤ r-1)
    (hmax : ∀ r, q ≤ r → r ≤ R → k r ≤ q-2)
    (hz : (∑ r ∈ Icc 2 R, ((∑ j ∈ range (k r+1), (r.choose j : ℤ)) - 2^(r-1))) = 0) :
    R < q + k R := by
  by_contra! h
  have hm := sum_mono (R-1) k (fun r => min (r-1) (q-2)) (by
    intro r hr hrR
    have hc := hcap r hr (by omega)
    by_cases hh : q ≤ r
    · have := hmax r hh (by omega); omega
    · omega)
  rw [sum_vert (R-1) (q-2) (by omega), min_eq_right (by omega),
    Nat.sub_add_cancel (by omega), show q-2+1 = q-1 by omega] at hm
  have hs := Q_succ (R-1) (by omega) k
  rw [Nat.sub_add_cancel (by omega), hz] at hs
  have hd := D_le R (q-1) (R-1-k R) (by omega)
  rw [D_anti R (k R) (by omega)] at hd
  omega

lemma tail_mass {R q : ℕ} {k : ℕ → ℕ} (hq : 2 ≤ q) (hqr : q ≤ R)
    (hfull : ∀ r, 2 ≤ r → r < q → k r = r-1)
    (hz : (∑ r ∈ Icc 2 R, ((∑ j ∈ range (k r+1), (r.choose j : ℤ)) - 2^(r-1))) = 0) :
    (∑ r ∈ Icc q R, ∑ j ∈ range (k r+1), r.choose j) + 2^q = 2^R + q := by
  let f := fun r : ℕ => (∑ j ∈ range (k r+1), (r.choose j : ℤ)) - 2^(r-1)
  have hsplit := sum_Ico_consecutive f hq (show q ≤ R+1 by omega)
  rw [Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc, hz] at hsplit
  have hearly : ∑ r ∈ Ico 2 q, f r = (2 : ℤ)^(q-1) - ↑(q-1 : ℕ) - 1 := by
    rw [← sum_full (q-1) (by omega), ← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega)]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨hl, hu⟩ := mem_Ico.mp hr
    simp only [f, hfull r hl hu]
  rw [hearly] at hsplit
  dsimp only [f] at hsplit
  rw [sum_sub_distrib, geom_tail 1 q R (by omega) hqr, Nat.sub_add_cancel (by omega),
    Nat.cast_sub (by omega), Nat.cast_one] at hsplit
  have hp : (2 : ℤ)^q = 2^(q-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  linarith only [hsplit, hp]

theorem main : H1 → H2 → OMA.R_mo_514243_R1.H1 := by
  intro h₁ h₂ R hR heven k hcap hstep hlast _ hz
  have hex : ∃ r, 2 ≤ r ∧ r ≤ R ∧ k r < r-1 := ⟨R-1, by omega⟩
  let q := Nat.find hex
  obtain ⟨hq, hqr, hd⟩ : 2 ≤ q ∧ q ≤ R ∧ k q < q-1 := Nat.find_spec hex
  have hlt : q < R := lt_of_le_of_lt (Nat.find_min' hex (m := R-1) (by omega)) (by omega)
  have hfull (r : ℕ) (hr : 2 ≤ r) (hrq : r < q) : k r = r-1 := by
    have hm := Nat.find_min hex (m := r) hrq
    have := hcap r hr (by omega)
    omega
  have hmax (r : ℕ) (h : q ≤ r) : r ≤ R → k r ≤ k q := by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r hr ih =>
      intro hrR
      have := ih (by omega)
      rcases hstep r (by omega) (by omega) with h | h <;> omega
  have hdec (r : ℕ) (h : q ≤ r) (hr : r < R) : k (r+1) ≤ k r := by
    have := hmax r h hr.le
    rcases hstep r (by omega) hr with hs | hs <;> omega
  have hb (r : ℕ) (h : q ≤ r) (hr : r ≤ R) : k R ≤ k r ∧ k r ≤ k q := by
    refine ⟨?_, hmax r h hr⟩
    revert h
    exact Nat.decreasingInduction (motive := fun i _ => q ≤ i → k R ≤ k i)
      (fun i hi ih hqi => (ih (by omega)).trans (hdec i hqi hi)) (fun _ => le_rfl) hr
  have bound := width hR hq hlt hcap (fun r h hr => (hmax r h hr).trans (by omega)) hz
  have mass := tail_mass hq hqr hfull hz
  have sieve := gap hqr hb mass
  rcases lt_or_ge (k q + k R) R with h | h
  · apply h₁ R q heven hq hlt k (by omega) hdec hlast bound h _ mass
    exact fun p e hp he hw hq' => sieve p e hp he hw (by omega) hq'
  · apply h₂ R q heven hq hlt k (by omega) hdec hlast bound h _ mass
    exact fun p e hp he hw hq' => sieve p e hp he (by omega) hw hq'

end OMA.R_mo_514243_R1_H1_R1
