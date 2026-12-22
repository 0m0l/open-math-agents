import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1
import Mathlib

/-! Local constraints on primitive equal sums with an even exponent. -/

namespace EulerPowerLocal

open Finset

private theorem valuation_window {k : ℕ} (hk : 6 ≤ k) :
    padicValNat 2 k + 2 ≤ k := by
  let s := padicValNat 2 k
  have hpow : 2^s ≤ k := Nat.le_of_dvd (by omega : 0 < k) (pow_padicValNat_dvd)
  have hs (v : ℕ) : 2 ≤ v → v+2 ≤ 2^v := by
    induction v with
    | zero => omega
    | succ v ih =>
      intro hv
      by_cases hv' : 2 ≤ v
      · have h := ih hv'
        rw [pow_succ]
        omega
      · have h : v = 1 := by omega
        subst v
        decide
  by_cases h : 2 ≤ s
  · exact (hs s h).trans hpow
  · change s+2 ≤ k
    omega

private theorem power_mod_two_window (k x : ℕ) (hk : 6 ≤ k) (he : Even k) :
    x^k % 2^(padicValNat 2 k+2) = if Odd x then 1 else 0 := by
  let M := 2^(padicValNat 2 k+2)
  have hM : 1 < M := by
    dsimp [M]
    exact Nat.one_lt_pow (by omega) (by decide)
  change x^k % M = _
  split_ifs with hx
  · by_cases hx1 : x = 1
    · simp [hx1,Nat.mod_eq_of_lt hM]
    have hxgt : 1 < x := by
      have := Nat.odd_iff.mp hx
      omega
    have hxd : ¬ 2 ∣ x := by have := Nat.odd_iff.mp hx; omega
    have hk0 : k ≠ 0 := by omega
    have hnon : x^k - 1 ≠ 0 := by
      have hh : 1 < x^k := Nat.one_lt_pow hk0 hxgt
      omega
    have hdiv : M ∣ x^k-1 :=
      (padicValNat_dvd_iff_le hnon).mpr (padicValNat.pow_two_sub_one_ge hxgt hxd hk0 he)
    have hsum : x^k-1+1 = x^k := Nat.sub_add_cancel
      (Nat.one_le_pow k x (by omega))
    rw [← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hM]
  · have hd : 2 ∣ x := (Nat.not_odd_iff_even.mp hx).two_dvd
    have hw := valuation_window hk
    exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hd _).trans (pow_dvd_pow x hw))

private theorem count_residue {n k m : ℕ} (a : Fin n → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hm : 1 < m) (cases : ∀ x, x^k % m = if P x then 1 else 0) :
    (∑ i, (a i)^k) % m = (univ.filter (fun i : Fin n => P (a i))).card % m := by
  have generic (s : Finset (Fin n)) :
      (∑ i ∈ s, (a i)^k) % m = (s.filter (fun i => P (a i))).card % m := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, filter_insert]
      have hd := cases (a i)
      split_ifs with h
      · rw [if_pos h] at hd
        rw [card_insert_of_notMem (by simp [hi]), Nat.add_mod, hd, ih, add_comm]
        simpa only [Nat.mod_eq_of_lt hm] using
          (Nat.add_mod (s.filter (fun i => P (a i))).card 1 m).symm
      · rw [if_neg h] at hd
        rw [Nat.add_mod, hd, zero_add, ih, Nat.mod_mod]
  exact generic univ

private theorem has_nonmultiple {n q : ℕ} (hq : 1 < q) (a : Fin n → ℕ)
    (hg : (univ : Finset (Fin n)).gcd a = 1) : ∃ i, ¬ q ∣ a i := by
  by_contra! hf
  have hd : q ∣ (univ : Finset (Fin n)).gcd a :=
    dvd_gcd_iff.mpr (fun i _ => hf i)
  rw [hg] at hd
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hd)

private theorem unique_residue {n k b m : ℕ} (a : Fin n → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hm : n < m) (hm1 : 1 < m)
    (hpos : ∃ i, P (a i)) (hpow : ∀ x, x^k % m = if P x then 1 else 0)
    (hsum : ∑ i, (a i)^k = b^k) :
    P b ∧ ∃! i : Fin n, P (a i) := by
  let s := univ.filter (fun i : Fin n => P (a i))
  have hs : s.card < m := (card_filter_le _ _).trans_lt (by simpa)
  have hs0 : 0 < s.card := card_pos.mpr (by
    obtain ⟨i,hip⟩ := hpos
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hip⟩⟩)
  have heq := count_residue a P hm1 hpow
  rw [hsum,hpow b] at heq
  change (if P b then 1 else 0) = s.card % m at heq
  rw [Nat.mod_eq_of_lt hs] at heq
  by_cases hb : P b
  · refine ⟨hb, ?_⟩
    rw [if_pos hb] at heq
    obtain ⟨i,hi⟩ := card_eq_one.mp heq.symm
    have himem : i ∈ s := by rw [hi]; simp
    refine ⟨i, (mem_filter.mp himem).2, ?_⟩
    intro j hj
    have hjmem : j ∈ s := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [hi] at hjmem
    exact mem_singleton.mp hjmem
  · rw [if_neg hb] at heq
    omega

/-- The full two-adic congruence forces a unique odd base below its modulus. -/
theorem unique_odd {n k b : ℕ} (a : Fin n → ℕ) (hk : 6 ≤ k) (he : Even k)
    (hn : n < 2^(padicValNat 2 k+2))
    (hg : (univ : Finset (Fin n)).gcd a = 1)
    (hsum : ∑ i, (a i)^k = b^k) :
    Odd b ∧ ∃! i : Fin n, Odd (a i) := by
  apply unique_residue a Odd hn
    (Nat.one_lt_pow (by omega) (by decide))
    ?_ (fun x => power_mod_two_window k x hk he) hsum
  obtain ⟨j,hj⟩ := has_nonmultiple (by decide : 1 < 2) a hg
  exact ⟨j,Nat.not_even_iff_odd.mp (fun h => hj h.two_dvd)⟩

/-- The exact count congruence still holds when the short window is exceeded. -/
theorem odd_count {n k b : ℕ} (a : Fin n → ℕ) (hk : 6 ≤ k) (he : Even k)
    (hsum : ∑ i, (a i)^k = b^k) :
    (univ.filter (fun i : Fin n => Odd (a i))).card % 2^(padicValNat 2 k+2) =
      if Odd b then 1 else 0 := by
  have hm : 1 < (2 : ℕ)^(padicValNat 2 k+2) := Nat.one_lt_pow (by omega) (by decide)
  have h := count_residue a Odd hm (fun x => power_mod_two_window k x hk he)
  rw [hsum, power_mod_two_window k b hk he] at h
  exact h.symm

/-- If all other bases are even, the distinguished odd base is congruent
to the right hand base or its negative modulo `2^(k-v2(k))`. -/
theorem matched_odd {n k b : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (hk : 0 < k) (hke : Even k) (hi : a i < b)
    (hb : Odd b) (ha : Odd (a i)) (hrest : ∀ j, j ≠ i → Even (a j))
    (hsum : ∑ j, (a j)^k = b^k) :
    2^(k-padicValNat 2 k) ∣ b+a i ∨ 2^(k-padicValNat 2 k) ∣ b-a i := by
  have hbalance : (∑ j ∈ univ.erase i, (a j)^k) + (a i)^k = b^k := by
    rw [sum_erase_add _ _ (mem_univ i),hsum]
  have hd : 2^k ∣ b^k-(a i)^k := by
    have hdiv : 2^k ∣ ∑ j ∈ univ.erase i, (a j)^k := by
      exact dvd_sum (fun j hj => pow_dvd_pow_of_dvd (hrest j (mem_erase.mp hj).1).two_dvd k)
    have heq : b^k-(a i)^k = ∑ j ∈ univ.erase i, (a j)^k := by omega
    exact heq ▸ hdiv
  have hdiff : b^k-(a i)^k ≠ 0 := by
    have hh := Nat.pow_lt_pow_left hi hk.ne'
    omega
  have hplus : b+a i ≠ 0 := by omega
  have hminus : b-a i ≠ 0 := by omega
  have hob := Nat.odd_iff.mp hb
  have hoa := Nat.odd_iff.mp ha
  have hp2 : 2 ∣ b+a i := by omega
  have hm2 : 2 ∣ b-a i := by omega
  have hnot2 : ¬ 2 ∣ b := by omega
  have hmultiplicity := padicValNat.pow_two_sub_pow hi hm2 hnot2 hk.ne' hke
  have hlarge := (padicValNat_dvd_iff_le hdiff).mp hd
  have hfour : ¬ 4 ∣ b+a i ∨ ¬ 4 ∣ b-a i := by omega
  have one_of {x : ℕ} (hx : x ≠ 0) (h₂ : 2 ∣ x) (h₄ : ¬ 4 ∣ x) :
      padicValNat 2 x = 1 := by
    have hl := (padicValNat_dvd_iff_le hx).mp (show 2^1 ∣ x from h₂)
    have hu : ¬ 2 ≤ padicValNat 2 x := fun h => h₄ ((padicValNat_dvd_iff_le hx).mpr h)
    omega
  rcases hfour with h | h
  · have h1 := one_of hplus hp2 h
    right
    apply (padicValNat_dvd_iff_le hminus).mpr
    omega
  · have h1 := one_of hminus hm2 h
    left
    apply (padicValNat_dvd_iff_le hplus).mpr
    omega

/-- An exponential lower bound for the right-hand base in the small-support
two-adic regime. -/
theorem base_lower {n k b : ℕ} (a : Fin n → ℕ) (hk : 6 ≤ k) (hke : Even k)
    (hn : n < 2^(padicValNat 2 k+2)) (ha : ∀ i, a i < b)
    (hg : (univ : Finset (Fin n)).gcd a = 1)
    (hsum : ∑ i, (a i)^k = b^k) :
    2^(k-padicValNat 2 k) < 2*b := by
  obtain ⟨hb,i,hi,huniq⟩ := unique_odd a hk hke hn hg hsum
  have hrest (j : Fin n) (hj : j ≠ i) : Even (a j) :=
    Nat.not_odd_iff_even.mp (fun h => hj (huniq j h))
  rcases matched_odd a i (by omega) hke (ha i) hb hi hrest hsum with h | h
  · exact (Nat.le_of_dvd (by have := ha i; omega) h).trans_lt (by have := ha i; omega)
  · exact (Nat.le_of_dvd (by have := ha i; omega) h).trans_lt (by have := ha i; omega)

/-- Each of the moduli 8, 9, and 7 detects the corresponding unit sixth powers. -/
theorem sixth_detection {q : ℕ} (hq : q = 2 ∨ q = 3 ∨ q = 7) (x : ℕ) :
    x^6 % (if q = 2 then 8 else if q = 3 then 9 else 7) = if q ∣ x then 0 else 1 := by
  rcases hq with rfl | rfl | rfl
  · have h : ∀ z : Fin 8, z.val^6 % 8 = if 2 ∣ z.val then 0 else 1 := by decide +kernel
    have hrel : (2 ∣ x%8) = (2 ∣ x) := propext (by omega)
    simpa [hrel, ← Nat.pow_mod] using h (⟨x%8, Nat.mod_lt _ (by decide)⟩)
  · have h : ∀ z : Fin 9, z.val^6 % 9 = if 3 ∣ z.val then 0 else 1 := by decide +kernel
    have hrel : (3 ∣ x%9) = (3 ∣ x) := propext (by omega)
    simpa [hrel, ← Nat.pow_mod] using h (⟨x%9, Nat.mod_lt _ (by decide)⟩)
  · have h : ∀ z : Fin 7, z.val^6 % 7 = if 7 ∣ z.val then 0 else 1 := by decide +kernel
    have hrel : (7 ∣ x%7) = (7 ∣ x) := propext (by omega)
    simpa [hrel, ← Nat.pow_mod] using h (⟨x%7, Nat.mod_lt _ (by decide)⟩)

/-- In a primitive sum of fewer than six sixth powers, the right-hand base
and exactly one left-hand base are nonmultiples of each of 2, 3 and 7. -/
theorem sixth_unique {n b q : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (hq : q = 2 ∨ q = 3 ∨ q = 7) (hg : (univ : Finset (Fin n)).gcd a = 1)
    (hsum : ∑ i, (a i)^6 = b^6) : ¬ q ∣ b ∧ ∃! i, ¬ q ∣ a i := by
  let m := if q = 2 then 8 else if q = 3 then 9 else 7
  have hm : 7 ≤ m := by dsimp [m]; split_ifs <;> omega
  have hqp : 1 < q := by omega
  refine unique_residue a (fun x => ¬ q ∣ x) (by omega : n < m) (by omega)
    (has_nonmultiple hqp a hg) ?_ hsum
  intro x
  have h := sixth_detection hq x
  change x^6 % m = _ at h ⊢
  by_cases hd : q ∣ x <;> simp_all

/-- The unique nonmultiple must match the right-side power also modulo
the full sixth power of the prime. -/
theorem sixth_matches {n b q : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (hothers : ∀ j, j ≠ i → q ∣ a j) (hsum : ∑ j, (a j)^6 = b^6) :
    q^6 ∣ b^6-(a i)^6 := by
  have hbalance : (∑ j ∈ univ.erase i, (a j)^6) + (a i)^6 = b^6 := by
    rw [sum_erase_add _ _ (mem_univ i), hsum]
  have heq : b^6-(a i)^6 = ∑ j ∈ univ.erase i, (a j)^6 := by omega
  rw [heq]
  exact dvd_sum (fun j hj => pow_dvd_pow_of_dvd (hothers j (mem_erase.mp hj).1) 6)

end EulerPowerLocal

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R2

open Finset EulerPowerLocal

/-- Primitive normalization from the merged reduction by galkatz373. -/
private theorem primitive_form {n k b : ℕ} (hn : 2 < n) (hk : 5 < k)
    (a : Fin n → ℕ) (ha : ∀ i, a i > 0) (hsum : ∑ i, (a i)^k = b^k) :
    ∃ (b' : ℕ) (a' : Fin n → ℕ), (∀ i, 0 < a' i) ∧ (∀ i, a' i < b') ∧
      univ.gcd a' = 1 ∧ ∑ i, (a' i)^k = b'^k := by
  set g := (Finset.univ : Finset (Fin n)).gcd a
  have hga : ∀ i : Fin n, g ∣ a i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := by
    have hi0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hne : g ≠ 0 := fun h0 => by
      have := hga ⟨0, by omega⟩
      rw [h0, zero_dvd_iff] at this
      have := ha ⟨0, by omega⟩
      omega
    omega
  have hgb : g ∣ b := by
    apply (Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp
    rw [← hsum]
    exact Finset.dvd_sum (fun i _ => pow_dvd_pow_of_dvd (hga i) k)
  let a' : Fin n → ℕ := fun i => a i / g
  set b' := b / g
  have ha' : ∀ i : Fin n, 0 < a' i := fun i =>
    Nat.div_pos (Nat.le_of_dvd (ha i) (hga i)) hg_pos
  have hsum' : ∑ i : Fin n, (a' i) ^ k = b' ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos k)
    rw [Finset.mul_sum, ← mul_pow, Nat.mul_div_cancel' hgb, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, Nat.mul_div_cancel' (hga i)]
  have hgcd' : (Finset.univ : Finset (Fin n)).gcd a' = 1 := by
    set d := (Finset.univ : Finset (Fin n)).gcd a'
    have hdg : ∀ i ∈ (Finset.univ : Finset (Fin n)), g * d ∣ a i := by
      intro i hi
      have h1 : d ∣ a i / g := Finset.gcd_dvd hi
      have h2 := Nat.mul_dvd_mul_left g h1
      rwa [Nat.mul_div_cancel' (hga i)] at h2
    have hmul_dvd : g * d ∣ g := (Finset.dvd_gcd_iff).mpr hdg
    have hd_dvd_one : d ∣ 1 := by
      have : g * d ∣ g * 1 := by simpa using hmul_dvd
      exact (mul_dvd_mul_iff_left hg_pos.ne').mp this
    exact Nat.dvd_one.mp hd_dvd_one
  have hlt_b' : ∀ i : Fin n, a' i < b' := by
    intro i
    have hpow_lt : (a' i) ^ k < b' ^ k := by
      rw [← hsum']
      have hj : ∃ j : Fin n, j ≠ i := by
        by_cases hi0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      obtain ⟨j, hji⟩ := hj
      have h2le : (a' i) ^ k + (a' j) ^ k ≤ ∑ x : Fin n, (a' x) ^ k := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun x => (a' x) ^ k) hsub
        rw [Finset.sum_pair hji.symm] at hs
        exact hs
      have hposj : 0 < (a' j) ^ k := pow_pos (ha' j) k
      omega
    exact (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp hpow_lt
  exact ⟨b',a',ha',hlt_b',hgcd',hsum'⟩

/-- The short parity window forces one odd summand, an exponential lower
bound, and an exact congruence with the right-hand base. -/
def H1 : Prop :=
  ∀ n k b : ℕ, 3 ≤ n → n < k → 6 ≤ k → Even k →
    n < 2^(padicValNat 2 k+2) → 2^(k-padicValNat 2 k) < 2*b →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    Odd b → (∃! i, Odd (a i)) →
    (∀ i, Odd (a i) →
      2^(k-padicValNat 2 k) ∣ b+a i ∨ 2^(k-padicValNat 2 k) ∣ b-a i) →
    (k = 6 → ∀ q : ℕ, q = 2 ∨ q = 3 ∨ q = 7 →
      ¬ q ∣ b ∧ ∃ i : Fin n, ¬ q ∣ a i ∧ q^6 ∣ b^6-(a i)^6 ∧
        ∀ j, j ≠ i → q ∣ a j) →
    ∑ i, (a i)^k ≠ b^k

/-- In the longer window, keep the exact count congruence rather than
just its reduction modulo eight. -/
def H2 : Prop :=
  ∀ n k b : ℕ, 3 ≤ n → n < k → 6 ≤ k → Even k → 2^(padicValNat 2 k+2) ≤ n →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    1 ≤ (univ.filter (fun i => Odd (a i))).card →
    (univ.filter (fun i => Odd (a i))).card % 2^(padicValNat 2 k+2) =
      (if Odd b then 1 else 0) →
    ∑ i, (a i)^k ≠ b^k

/-- Primitive odd-exponent case inherited from the previous reduction. -/
def H3 : Prop :=
  ∀ n k b : ℕ, 3 ≤ n → n < k → 7 ≤ k → Odd k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    ∑ i, (a i)^k ≠ b^k

theorem main : H1 → H2 → H3 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1.H3 := by
  intro hlow hhigh hodd
  have even_case (n k b : ℕ) (hn : 3 ≤ n) (hnk : n < k) (hk : 6 ≤ k) (he : Even k)
      (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b) (hg : univ.gcd a = 1)
      (hcount : 1 ≤ (univ.filter (fun i => Odd (a i))).card) :
      ∑ i, (a i)^k ≠ b^k := by
    intro hsum
    by_cases hw : n < 2^(padicValNat 2 k+2)
    · obtain ⟨hb,hunique⟩ := unique_odd a hk he hw hg hsum
      have hnear (i : Fin n) (hi : Odd (a i)) :
          2^(k-padicValNat 2 k) ∣ b+a i ∨ 2^(k-padicValNat 2 k) ∣ b-a i := by
        obtain ⟨j,_,hjuniq⟩ := hunique
        have hr (j' : Fin n) (h : j' ≠ i) : Even (a j') :=
          Nat.not_odd_iff_even.mp (fun ho => h ((hjuniq j' ho).trans (hjuniq i hi).symm))
        exact matched_odd a i (by omega) he (hab i) hb hi hr hsum
      have hsix : k = 6 → ∀ q : ℕ, q = 2 ∨ q = 3 ∨ q = 7 →
          ¬ q ∣ b ∧ ∃ i : Fin n, ¬ q ∣ a i ∧ q^6 ∣ b^6-(a i)^6 ∧
            ∀ j, j ≠ i → q ∣ a j := by
        intro h6 q hq
        subst k
        obtain ⟨hbq,i,hiq,huniq⟩ := sixth_unique a hnk hq hg hsum
        have hothers (j : Fin n) (hj : j ≠ i) : q ∣ a j := by
          by_contra h
          exact hj (huniq j h)
        exact ⟨hbq,i,hiq,sixth_matches a i hothers hsum,hothers⟩
      exact hlow n k b hn hnk hk he hw (base_lower a hk he hw hab hg hsum)
        a ha hab hg hb hunique hnear hsix hsum
    · exact hhigh n k b hn hnk hk he (by omega) a ha hab hg hcount
        (odd_count a hk he hsum) hsum
  intro n k b hn hk a ha hsum
  by_contra! hnk
  obtain ⟨b',a',ha',hab,hg,hs⟩ := primitive_form hn hk a ha hsum
  rcases Nat.even_or_odd k with he | ho
  · have hsome : ∃ i, Odd (a' i) := by
      by_contra! hnone
      have hdiv : 2 ∣ univ.gcd a' :=
        dvd_gcd_iff.mpr (fun i _ => (Nat.not_odd_iff_even.mp (hnone i)).two_dvd)
      rw [hg] at hdiv
      exact (by decide : ¬ 2 ∣ (1 : ℕ)) hdiv
    obtain ⟨i,hi⟩ := hsome
    have hcount : 1 ≤ (univ.filter (fun j => Odd (a' j))).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact even_case n k b' hn hnk hk he a' ha' hab hg hcount hs
  · have hk7 : 7 ≤ k := by obtain ⟨m,hm⟩ := ho; omega
    exact hodd n k b' hn hnk hk7 ho a' ha' hab hg hs

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R2
