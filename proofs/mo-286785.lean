/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement: Sudharsan Rajendiran (@SudharsanAnimations, 86a094429c196842bc691da5286954cabde4a3c5).
Original problem: Taras Banakh, https://mathoverflow.net/questions/286785.
Proof adapted from @bufoproover, lefttosolve2/open-math-agents PR #226644.
PR commit credit: @bufoproover.
Source: https://github.com/bufoproover/open-math-agents/blob/e74db13824073ba0b3367fd866ad1b49a2f0bb92/proofs/mo-286785.lean
Source commit: e74db13824073ba0b3367fd866ad1b49a2f0bb92
Changes: added attribution, normalized line endings, and removed a redundant tactic.
-/

import OMAStatements.S_mo_286785

open OMA.S_mo_286785
open scoped BigOperators

namespace GolombInterpolation

def Good (q u : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ x < n, ∀ y < n, ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ,
    x ≡ y [MOD q p ^ k] → u x ≡ u y [MOD p ^ k]

lemma extend_value {q u : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hq : ∀ p, Nat.Prime (q p)) (hq' : ∀ p, p ≤ q p) (hu : Good q u n) :
    ∃ w ≥ n, ∀ x < n, ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ,
      x ≡ n [MOD q p ^ k] → u x ≡ w [MOD p ^ k] := by
  classical
  let e (p x : ℕ) := (n - x).factorization (q p)
  have hex (p : ℕ) : ∃ t < n, ∀ x < n, e p x ≤ e p t := by
    obtain ⟨t, ht, h⟩ := (Finset.range n).exists_max_image (e p)
      ⟨0, Finset.mem_range.mpr hn⟩
    exact ⟨t, Finset.mem_range.mp ht, fun x hx => h x (Finset.mem_range.mpr hx)⟩
  choose t ht hmax using hex
  let s := (Finset.range (n+1)).filter Nat.Prime
  let d (p : ℕ) := p ^ e p (t p)
  have hp {p : ℕ} (h : p ∈ s) : Nat.Prime p := (Finset.mem_filter.mp h).2
  have hd : ∀ p ∈ s, d p ≠ 0 := fun p h => pow_ne_zero _ (hp h).ne_zero
  have hpair : (↑s : Set ℕ).Pairwise (Function.onFun Nat.Coprime d) := by
    intro p hps r hrs hpr
    exact ((Nat.coprime_primes (hp hps) (hp hrs)).2 hpr).pow _ _
  let c := Nat.chineseRemainderOfFinset (fun p => u (t p)) d s hd hpair
  let D := ∏ p ∈ s, d p
  have hD : 0 < D := Finset.prod_pos (fun p h => Nat.pos_of_ne_zero (hd p h))
  let w := c.val + D * n
  have hw : n ≤ w := by
    have hh := Nat.mul_le_mul_right n (show 1 ≤ D from hD)
    simp only [one_mul] at hh
    exact hh.trans (Nat.le_add_left _ _)
  refine ⟨w, hw, ?_⟩
  intro x hx p hp' k hxn
  by_cases hk : k = 0
  · simp only [hk, pow_zero, Nat.ModEq, Nat.mod_one]
  have hqpow : q p ∣ q p ^ k := by
    simpa using (pow_dvd_pow (q p) (show 1 ≤ k by omega))
  have hsub : q p ^ k ∣ n - x := hxn.dvd'
  have hple : p ≤ n := (hq' p).trans <|
    (Nat.le_of_dvd (by omega : 0 < n - x) (hqpow.trans hsub)).trans (Nat.sub_le _ _)
  have hps : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'⟩
  have hke : k ≤ e p (t p) :=
    ((hq p).pow_dvd_iff_le_factorization (by omega : n - x ≠ 0)).mp hsub |>.trans (hmax p x hx)
  have htn : t p ≡ n [MOD q p ^ k] := by
    apply Nat.modEq_of_dvd' (Nat.le_of_lt (ht p))
    exact ((hq p).pow_dvd_iff_le_factorization (by have := ht p; omega)).mpr hke
  have hxt := hu x hx (t p) (ht p) p hp' k (hxn.trans htn.symm)
  have hc : c.val ≡ u (t p) [MOD d p] := c.property p hps
  have hdD : d p ∣ D := Finset.dvd_prod_of_mem d hps
  have hcw : c.val ≡ w [MOD d p] :=
    (Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr (by
      obtain ⟨a, ha⟩ := hdD
      refine ⟨a * n, ?_⟩
      show c.val + D * n = c.val + d p * (a * n)
      rw [ha, Nat.mul_assoc])
  exact hxt.trans ((hc.symm.trans hcw).of_dvd (pow_dvd_pow p hke))

lemma extend_step {q u : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hq : ∀ p, Nat.Prime (q p)) (hq' : ∀ p, p ≤ q p) (hu : Good q u n) :
    ∃ v : ℕ → ℕ, Good q v (n+1) ∧ (∀ x < n, v x = u x) ∧ n ≤ v n := by
  obtain ⟨w, hw, hc⟩ := extend_value hn hq hq' hu
  let v (x : ℕ) := if x = n then w else u x
  have hsame (x : ℕ) (hx : x < n) : v x = u x := if_neg (Nat.ne_of_lt hx)
  have hvn : v n = w := if_pos rfl
  refine ⟨v, ?_, hsame, hvn ▸ hw⟩
  intro x hx y hy p hp k hxy
  by_cases hx' : x = n
  · subst x
    by_cases hy' : y = n
    · subst y
      exact Nat.ModEq.rfl
    · have hylt : y < n := by omega
      rw [hvn, hsame y hylt]
      exact (hc y hylt p hp k hxy.symm).symm
  · have hxlt : x < n := by omega
    rw [hsame x hxlt]
    by_cases hy' : y = n
    · subst y
      rw [hvn]
      exact hc x hxlt p hp k hxy
    · have hylt : y < n := by omega
      rw [hsame y hylt]
      exact hu x hxlt y hylt p hp k hxy

lemma extend_all {q u : ℕ → ℕ} {m : ℕ} (hm : 0 < m)
    (hq : ∀ p, Nat.Prime (q p)) (hq' : ∀ p, p ≤ q p) (hu : Good q u m) :
    ∃ v : ℕ → ℕ, (∀ n, Good q v n) ∧ (∀ x < m, v x = u x) ∧ (∀ x ≥ m, x ≤ v x) := by
  let ex (j : ℕ) (a : {w : ℕ → ℕ // Good q w (m+j)}) :=
    extend_step (Nat.add_pos_left hm j) hq hq' a.property
  let step (j : ℕ) (a : {w : ℕ → ℕ // Good q w (m+j)}) :
      {w : ℕ → ℕ // Good q w (m+(j+1))} :=
    ⟨(ex j a).choose, (ex j a).choose_spec.1⟩
  let seq (j : ℕ) : {w : ℕ → ℕ // Good q w (m+j)} :=
    Nat.rec ⟨u, hu⟩ step j
  have hstep (j x : ℕ) (hx : x < m+j) : (seq (j+1)).val x = (seq j).val x :=
    (ex j (seq j)).choose_spec.2.1 x hx
  have hlarge (j : ℕ) : m+j ≤ (seq (j+1)).val (m+j) :=
    (ex j (seq j)).choose_spec.2.2
  have stable (x j k : ℕ) (hx : x < m+j) (hjk : j ≤ k) :
      (seq k).val x = (seq j).val x := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjk
    clear hjk
    induction l with
    | zero => rfl
    | succ l ih => exact (hstep (j+l) x (by omega)).trans ih
  let v (x : ℕ) := (seq (x+1)).val x
  have hagree (j x : ℕ) (hx : x < m+j) : v x = (seq j).val x :=
    (stable x (x+1) (max (x+1) j) (by omega) (le_max_left _ _)).symm.trans
      (stable x j (max (x+1) j) hx (le_max_right _ _))
  refine ⟨v, ?_, ?_, ?_⟩
  · intro n x hx y hy p hp k hxy
    rw [hagree n x (by omega), hagree n y (by omega)]
    exact (seq n).property x (by omega) y (by omega) p hp k hxy
  · intro x hx
    exact hagree 0 x (by omega)
  · intro x hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [hagree (j+1) (m+j) (by omega)]
    exact hlarge j

def AP (a b : ℕ+) : Set ℕ+ :=
  {x | ∃ n : ℕ, (x : ℕ) = (a : ℕ) + (b : ℕ) * n}

lemma continuous_interp {q v : ℕ → ℕ} {m : ℕ} (hq : ∀ p, Nat.Prime (q p))
    (hv : ∀ n, Good q v n) (hv0 : v 0 = 0) (hgrow : ∀ x ≥ m, x ≤ v x)
    (hpos : ∀ x > 0, 0 < v x) :
    @Continuous ℕ+ ℕ+ golomb golomb
      (fun x => ⟨v x, hpos x x.property⟩) := by
  let : TopologicalSpace ℕ+ := golomb
  let g : ℕ+ → ℕ+ := fun x => ⟨v x, hpos x x.property⟩
  change Continuous g
  refine continuous_generateFrom_iff.mpr ?_
  intro U hU
  change ∃ a b : ℕ+, Nat.Coprime a b ∧ U = AP a b at hU
  obtain ⟨a, b, hab, rfl⟩ := hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨j, hj⟩ : g x ∈ AP a b := hx
  change v x = (a : ℕ) + (b : ℕ) * j at hj
  have hax : (a : ℕ) ≤ v x := by omega
  have ham : (a : ℕ) ≡ v x [MOD (b : ℕ)] :=
    (Nat.modEq_iff_exists_eq_add hax).mpr ⟨j, hj⟩
  have hxb : (v x).Coprime (b : ℕ) := by
    change (v x).gcd (b : ℕ) = 1
    rw [← ham.gcd_eq]
    exact hab
  let s := (b : ℕ).primeFactors
  let e := (b : ℕ).factorization
  let Q := ∏ p ∈ s, q p ^ e p
  have hs (p : ℕ) (hp : p ∈ s) : Nat.Prime p ∧ p ∣ (b : ℕ) :=
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hrel (p : ℕ) (hp : p ∈ s) : (x : ℕ).Coprime (q p) := by
    apply Nat.Coprime.symm
    apply (hq p).coprime_iff_not_dvd.mpr
    intro hd
    have hmod : (0 : ℕ) ≡ (x : ℕ) [MOD q p ^ 1] := by
      rw [pow_one]
      exact hd.zero_modEq_nat
    have hout := hv ((x : ℕ)+1) 0 (by omega) x (by omega) p (hs p hp).1 1 hmod
    rw [hv0, pow_one] at hout
    exact ((hs p hp).1.coprime_iff_not_dvd.mp
      (hxb.symm.coprime_dvd_left (hs p hp).2)) (Nat.modEq_zero_iff_dvd.mp hout.symm)
  have hQ : (x : ℕ).Coprime Q :=
    Nat.Coprime.prod_right (fun p hp => (hrel p hp).pow_right _)
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes ((x : ℕ) + m + (a : ℕ) + 1)
  have hxr : (x : ℕ).Coprime r := by
    apply ((hrp.coprime_iff_not_dvd).2 ?_).symm
    intro h
    have hle : r ≤ (x : ℕ) := Nat.le_of_dvd x.property h
    omega
  have hQpos : 0 < Q := Finset.prod_pos (fun p _ => pow_pos (hq p).pos _)
  let d : ℕ+ := ⟨r * Q, Nat.mul_pos hrp.pos hQpos⟩
  have hxd : Nat.Coprime x d := hxr.mul_right hQ
  have hopen : @IsOpen ℕ+ golomb (AP x d) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, d, hxd, rfl⟩
  apply Filter.mem_of_superset (hopen.mem_nhds (show x ∈ AP x d from ⟨0, by simp⟩))
  intro y hy
  obtain ⟨i, hi⟩ : y ∈ AP x d := hy
  have hxy : (x : ℕ) ≤ (y : ℕ) := by omega
  have hay : (a : ℕ) ≤ v y := by
    by_cases hi0 : i = 0
    · have he : (y : ℕ) = (x : ℕ) := by
        simpa only [hi0, Nat.mul_zero, Nat.add_zero] using hi
      rw [he]
      exact hax
    · have hdle : r ≤ (d : ℕ) := by
        change r ≤ r * Q
        simpa using Nat.mul_le_mul_left r (show 1 ≤ Q from hQpos)
      have hile : (d : ℕ) ≤ (d : ℕ) * i := by
        simpa using Nat.mul_le_mul_left (d : ℕ) (show 1 ≤ i by omega)
      exact (show (a : ℕ) ≤ (y : ℕ) by omega).trans (hgrow y (by omega))
  have hb0 : (b : ℕ) ≠ 0 := Nat.ne_of_gt b.property
  have hpow (p : ℕ) (hp : p ∈ s) : (a : ℕ) ≡ v y [MOD p ^ e p] := by
    have hqQ : q p ^ e p ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hqd : q p ^ e p ∣ (d : ℕ) := hqQ.trans (dvd_mul_left _ _)
    have hxy' := ((Nat.modEq_iff_exists_eq_add hxy).mpr ⟨i, hi⟩).of_dvd hqd
    have hvxy := hv ((y : ℕ)+1) x (by omega) y (by omega) p (hs p hp).1 (e p) hxy'
    have hpb : p ^ e p ∣ (b : ℕ) := ((hs p hp).1.pow_dvd_iff_le_factorization hb0).mpr le_rfl
    exact (ham.of_dvd hpb).trans hvxy
  have haby : (a : ℕ) ≡ v y [MOD (b : ℕ)] := by
    by_cases hdif : v y - (a : ℕ) = 0
    · have he : v y = (a : ℕ) := by omega
      rw [he]
    apply Nat.modEq_of_dvd' hay
    apply (Nat.factorization_le_iff_dvd hb0 hdif).mp
    intro p
    by_cases hp : p ∈ s
    · exact ((hs p hp).1.pow_dvd_iff_le_factorization hdif).mp (hpow p hp).dvd'
    · have he : (b : ℕ).factorization p = 0 := by
        simpa only [s, ← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
      rw [he]
      exact Nat.zero_le _
  exact (Nat.modEq_iff_exists_eq_add hay).mp haby

end GolombInterpolation

open GolombInterpolation

theorem OMA.solution : type_of% @OMA.S_mo_286785.main := by
  classical
  let u (n : ℕ) := if n = 1 then 2 else if n = 2 then 1 else n
  have hex (p : ℕ) : ∃ q ≥ 3 + p, Nat.Prime q := Nat.exists_infinite_primes _
  choose q hqle hq using hex
  have hu : Good q u 3 := by
    intro x hx y hy p hp k hxy
    by_cases hk : k = 0
    · simp only [hk, pow_zero, Nat.ModEq, Nat.mod_one]
    have hd : q p ∣ q p ^ k := by
      simpa using (pow_dvd_pow (q p) (show 1 ≤ k by omega))
    have hqmp := hqle p
    have h := hxy.of_dvd hd
    have hxe : x % q p = x := Nat.mod_eq_of_lt (by omega)
    have hye : y % q p = y := Nat.mod_eq_of_lt (by omega)
    change x % q p = y % q p at h
    rw [hxe, hye] at h
    rw [h]
  obtain ⟨v, hv, hvu, hvgrow⟩ := extend_all (by decide : 0 < 3) hq
    (fun p => by have := hqle p; omega) hu
  have hv0 : v 0 = 0 := (hvu 0 (by decide)).trans (by decide)
  have hv1 : v 1 = 2 := (hvu 1 (by decide)).trans (by decide)
  have hv2 : v 2 = 1 := (hvu 2 (by decide)).trans (by decide)
  have hvpos (n : ℕ) (hn : 0 < n) : 0 < v n := by
    by_cases h : 3 ≤ n
    · exact hn.trans_le (hvgrow n h)
    · have he : n = 1 ∨ n = 2 := by omega
      rcases he with rfl | rfl
      · rw [hv1]; decide
      · rw [hv2]; decide
  let g : ℕ+ → ℕ+ := fun x => ⟨v x, hvpos x x.property⟩
  refine ⟨g, continuous_interp hq hv hv0 hvgrow hvpos, ?_, ?_⟩
  · refine ⟨1, 2, ?_⟩
    intro h
    have he := congrArg (fun x : ℕ+ => (x : ℕ)) h
    change v 1 = v 2 at he
    omega
  · refine ⟨2, by decide, ?_⟩
    apply Subtype.ext
    exact hv2
