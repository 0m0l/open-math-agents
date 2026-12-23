import OMAReductions.R_mo_450427_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
The even case with b = n reduces to n - 1 by appending n. There
are two possible last edges, so their odd neighbors cannot both equal a.
The append argument adapts the odd case credited to @bigdegenenergy
in upstream R2. The elementary prime count adapts the Mathlib Bertrand
proof credited to Patrick Stevens and Bolton Bailey under Apache-2.0.
The classical two-prime-in-a-dyadic-interval fact is weaker than the
second Ramanujan prime result described by Sondow, arXiv:0907.5232.
-/

namespace OMA.R_mo_450427_R2_H2_R1
open Nat
open OMA.S_mo_450427 (HasPrimeSumPath Admissible)
open scoped BigOperators

/-- Quantitative counterpart of Mathlib's Bertrand factorization bound:
keep the primes in (n,2n] and charge each of them at most 2n.
The factorization argument adapts Mathlib.NumberTheory.Bertrand (Apache-2.0,
Patrick Stevens and Bolton Bailey). -/
private theorem central_le_with_count (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤
      (2*n) ^ (sqrt (2*n) + (primeCounting (2*n) - primeCounting n)) * 4^(2*n/3) := by
  have hn0 : 0 < n := by omega
  have hb : 1 ≤ 2*n := by omega
  let S := primesLE (2*n)
  let X := primesLE (2*n/3)
  let f := fun p : ℕ => p ^ (centralBinom n).factorization p
  have he : (∏ p ∈ S, f p) = centralBinom n := by
    rw [← n.prod_pow_factorization_centralBinom]
    change (∏ p ∈ (Finset.range (2*n+1)).filter Nat.Prime, f p) = _
    apply Finset.prod_filter_of_ne
    intro p _ hp
    by_contra hnp
    exact hp (by simp [f, factorization_eq_zero_of_not_prime _ hnp])
  have hX : X ⊆ S.filter (· ≤ n) := by
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_primesLE.mpr ⟨by omega, h.2⟩, by omega⟩
  have hlow : (∏ p ∈ S.filter (· ≤ n), f p) = ∏ p ∈ X, f p := by
    symm
    apply Finset.prod_subset hX
    intro p hp hnot
    obtain ⟨hs, hpn⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.mem_primesLE.mp hs
    have hbig : 2*n < 3*p := by
      have hh : ¬ p ≤ 2*n/3 := fun hh => hnot (Nat.mem_primesLE.mpr ⟨hh, hp'.2⟩)
      omega
    simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn hbig]
  have hsmall : (∏ p ∈ X, f p) ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not X (· ≤ sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' (fun p _ => (?_ : f p ≤ 2*n))).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos hn0)
      have heq : (Finset.Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      apply pow_right_mono₀ hb
      refine le_trans ?_ heq.le
      apply Finset.card_le_card
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h₁).2.one_lt.le,h₂⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' (fun p hp => (?_ : f p ≤ p))).trans ?_
      · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Nat.mem_primesLE.mp h₁).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h₂))
      change _ ≤ ∏ p ∈ X, p
      exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        (fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_lt.le)
  have hP : S.filter (fun p => ¬ p ≤ n) = S \ primesLE n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, S, Nat.mem_primesLE]
    tauto
  have hC : (S.filter (fun p => ¬ p ≤ n)).card = primeCounting (2*n)-primeCounting n := by
    rw [hP, Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega : n ≤ 2*n))]
    simp
  have hhigh : (∏ p ∈ S.filter (fun p => ¬ p ≤ n), f p) ≤
      (2*n)^(primeCounting (2*n)-primeCounting n) := by
    refine (Finset.prod_le_prod' (fun p _ => (?_ : f p ≤ 2*n))).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hn0)
    · rw [Finset.prod_const, hC]
  rw [← he, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ n), hlow]
  calc
    _ ≤ ((2*n)^sqrt (2*n) * 4^(2*n/3)) * (2*n)^(primeCounting (2*n)-primeCounting n) :=
      mul_le_mul' hsmall hhigh
    _ = _ := by rw [pow_add]; ac_rfl

/-- An explicit integer inequality certifies a prime-count lower bound,
without evaluating or enumerating primes. -/
private theorem count_gt_of_binomial_bound (n q : ℕ) (hn : 4 ≤ n)
    (cert : n * ((2*n)^(sqrt (2*n)+q) * 4^(2*n/3)) ≤ 4^n) :
    q < primeCounting (2*n) - primeCounting n := by
  by_contra! h
  have hm : (2*n)^(sqrt (2*n) + (primeCounting (2*n)-primeCounting n)) ≤
      (2*n)^(sqrt (2*n)+q) := pow_right_mono₀ (by omega : 1 ≤ 2*n) (by omega)
  have hu := (central_le_with_count n (by omega)).trans (Nat.mul_le_mul_right (4^(2*n/3)) hm)
  have hle := (Nat.mul_le_mul_left n hu).trans cert
  exact (Nat.not_lt_of_ge hle) (Nat.four_pow_lt_mul_centralBinom n (by omega))

/-- A compact version of the effective certificate: compare the exponents
of two, rather than constructing the potentially huge prime-count test. -/
private theorem count_gt_of_log_budget (n q : ℕ) (hn : 4 ≤ n)
    (budget : (Nat.log 2 (2*n)+1) * (1 + sqrt (2*n) + q) + 2*(2*n/3) ≤ 2*n) :
    q < primeCounting (2*n) - primeCounting n := by
  apply count_gt_of_binomial_bound n q hn
  let L := Nat.log 2 (2*n)+1
  let a := sqrt (2*n)+q
  let b := 2*n/3
  have h₁ : 2*n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le
  have h₂ : n ≤ 2^L := le_trans (by omega) h₁
  change n * ((2*n)^a * 4^b) ≤ 4^n
  calc
    _ ≤ 2^L * ((2^L)^a * 4^b) := by
      exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _))
    _ = 2^(L*(1+a)+2*b) := by
      rw [Nat.mul_add L 1 a, Nat.mul_one L, pow_add 2 (L+L*a) (2*b),
          pow_add 2 L (L*a), pow_mul 2 L a, pow_mul 2 2 b]
      change 2^L * ((2^L)^a * 4^b) = (2^L * (2^L)^a) * 4^b
      ac_rfl
    _ ≤ 2^(2*n) := by
      apply pow_right_mono₀ (by decide : 1 ≤ (2 : ℕ))
      dsimp [L,a,b]
      simpa [Nat.add_assoc] using budget
    _ = 4^n := by rw [pow_mul]; rfl

private theorem dyadic (k : ℕ) (hk : 8 ≤ k) :
    3 * ((2*k+3)*(1+2^(k+2))) ≤ 4^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ 4 k]
    have ha : 2*(k+1)+3 ≤ 2*(2*k+3) := by omega
    have hb : 1+2^((k+1)+2) ≤ 2*(1+2^(k+2)) := by
      rw [show (k+1)+2 = (k+2)+1 by omega, Nat.pow_succ]
      omega
    calc
      _ ≤ 3 * ((2*(2*k+3))*(2*(1+2^(k+2)))) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha hb)
      _ = (3*((2*k+3)*(1+2^(k+2))))*4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 4 ih

private theorem sqrt_budget (n : ℕ) (hn : 65536 ≤ n) :
    3 * ((Nat.log 2 (2*n)+1)*(1+sqrt (2*n))) ≤ n := by
  let k := Nat.log 4 n
  have hk : 8 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 4)
    (show 4^8 ≤ n from hn)
  have hlo : 4^k ≤ n := Nat.pow_le_of_le_log (by omega : n ≠ 0) le_rfl
  have hup : n < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  have hpow : 2*n < 2^(2*k+3) := by
    rw [show 2*k+3 = 2*(k+1)+1 by omega, Nat.pow_succ, pow_mul]
    change 2*n < 4^(k+1)*2
    omega
  have hlog : Nat.log 2 (2*n)+1 ≤ 2*k+3 := by
    have hp := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : 2*n ≠ 0)).2 hpow
    omega
  have hs : sqrt (2*n) ≤ 2^(k+2) := by
    have hh : 2*n < 2^(k+2)*2^(k+2) := by
      rw [← pow_add]
      exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact ((Nat.sqrt_lt).2 hh).le
  exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hlog (by omega))).trans ((dyadic k hk).trans hlo)

private theorem count_gt_one (n : ℕ) (hn : 65536 ≤ n) :
    1 < primeCounting (2*n) - primeCounting n := by
  apply count_gt_of_log_budget n 1 (by omega)
  have h := sqrt_budget n hn
  have hh : Nat.log 2 (2*n)+1 ≤ (Nat.log 2 (2*n)+1)*(1+sqrt (2*n)) := by
    simp
  have hd := Nat.div_mul_le_self (2*n) 3
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bounds_of_card (n : ℕ) (hc : 1 < primeCounting (2*n)-primeCounting n) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ 2*n ∧ n < q ∧ q ≤ 2*n := by
  let s := primesLE (2*n) \ primesLE n
  have hsub : primesLE n ⊆ primesLE (2*n) := primesLE_mono (by omega)
  have hs : 1 < s.card := by
    simpa only [s, Finset.card_sdiff_of_subset hsub, primesLE_card_eq_primeCounting] using hc
  obtain ⟨p,hp,q,hq,hnq⟩ := Finset.one_lt_card.mp hs
  simp only [s, Finset.mem_sdiff, mem_primesLE] at hp hq
  exact ⟨p,q,hnq,hp.1.2,hq.1.2,Nat.lt_of_not_ge (fun h => hp.2 ⟨h,hp.1.2⟩), hp.1.1,
    Nat.lt_of_not_ge (fun h => hq.2 ⟨h,hq.1.2⟩),hq.1.1⟩

private theorem pair_below (n : ℕ) (hn : 13 ≤ n) (hhi : n < 65536) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ 2*n ∧ n < q ∧ q ≤ 2*n := by
  by_cases h19 : n < 19
  · exact ⟨19,23,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h31 : n < 31
  · exact ⟨31,37,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h59 : n < 59
  · exact ⟨59,61,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h109 : n < 109
  · exact ⟨109,113,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h199 : n < 199
  · exact ⟨199,211,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h389 : n < 389
  · exact ⟨389,397,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h769 : n < 769
  · exact ⟨769,773,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h1523 : n < 1523
  · exact ⟨1523,1531,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h3037 : n < 3037
  · exact ⟨3037,3041,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h6067 : n < 6067
  · exact ⟨6067,6073,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h12113 : n < 12113
  · exact ⟨12113,12119,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h24203 : n < 24203
  · exact ⟨24203,24223,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h48383 : n < 48383
  · exact ⟨48383,48397,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  exact ⟨96757,96763,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩

/-- Above the upstream finite base, every even top vertex has two candidates
for the last edge. The smaller branch is finite interval certificates,
not enumeration of paths. -/
private theorem two_primes (n : ℕ) (hn : 13 ≤ n) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ 2*n ∧ n < q ∧ q ≤ 2*n := by
  by_cases h : n < 65536
  · exact pair_below n hn h
  · exact bounds_of_card n (count_gt_one n (by omega))

private theorem append_vertex {n a c : ℕ} (h : HasPrimeSumPath (n-1) a c)
    (hn : 1 ≤ n) (hc : (c+n).Prime) : HasPrimeSumPath n a n := by
  obtain ⟨l, hp, ha, hl, hs⟩ := h
  refine ⟨l ++ [n], ?_, ?_, by simp, ?_⟩
  · have h' := hp.append_right [n]
    have he : List.range' 1 n = List.range' 1 (n-1) ++ [n] := by
      conv_lhs => rw [show n = n - 1 + 1 by omega]
      rw [List.range'_concat]
      congr 2
      omega
    rwa [he]
  · cases l with
    | nil => simp at ha
    | cons x xs => exact ha
  · rw [List.isChain_append]
    refine ⟨hs, by simp, ?_⟩
    intro x hx y hy
    have ex : x = c := Option.some.inj (hx.symm.trans hl)
    have ey : y = n := by simpa using hy.symm
    simpa [ex, ey] using hc

/-- Discharge the even-order branch with endpoint n using the exact R2
induction hypothesis, even when the first prime would reuse endpoint a. -/
private theorem even_last {n a : ℕ} (hn : 13 ≤ n) (he : Even n)
    (ha : a ∈ Finset.Icc 1 n) (han : a < n) (had : Admissible n a n)
    (ih : ∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
      c ≠ d → Admissible m c d → HasPrimeSumPath m c d) :
    HasPrimeSumPath n a n := by
  have hne := Nat.even_iff.mp he
  have hao : Odd a := by
    rcases had.1 with ⟨ho,_,_⟩ | ⟨_,hh⟩
    · have hno := Nat.odd_iff.mp ho
      omega
    · exact hh.mpr he
  obtain ⟨p,q,hpq,hp,hq,hpn,hp2,hqn,hq2⟩ := two_primes n hn
  have pick : ∃ r, r.Prime ∧ n < r ∧ r ≤ 2*n ∧ a ≠ r-n := by
    by_cases hh : a = p-n
    · exact ⟨q,hq,hqn,hq2,by omega⟩
    · exact ⟨p,hp,hpn,hp2,hh⟩
  obtain ⟨r,hr,hlo,hhi,har⟩ := pick
  have hro := hr.eq_two_or_odd.resolve_left (by omega)
  have hrt : r < 2*n := by omega
  have hca : Odd (r-n) := Nat.odd_iff.mpr (by omega)
  have hno : Odd (n-1) := Nat.odd_iff.mpr (by omega)
  have ha' := Finset.mem_Icc.mp ha
  have hpath : HasPrimeSumPath (n-1) a (r-n) :=
    ih (n-1) a (r-n) (by omega) (by omega) (Finset.mem_Icc.mpr ⟨ha'.1,by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) har
      ⟨Or.inl ⟨hno,hao,hca⟩, fun h => by omega, fun h => by omega⟩
  exact append_vertex hpath (by omega) (by simpa [Nat.sub_add_cancel hlo.le] using hr)

def H1 : Prop :=
  ∀ n a b : ℕ, 13 ≤ n → Even n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → b < n → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
       c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

def H2 : Prop :=
  ∀ n a b : ℕ, 13 ≤ n → Odd n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → b < n → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
       c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

theorem main : H1 → H2 → OMA.R_mo_450427_R2.H2 := by
  intro even_internal odd_internal
  intro n a b hn ha hb hab hbranch had ih
  by_cases hlt : b < n
  · by_cases hp : Even n
    · exact even_internal n a b hn hp ha hb hab hlt had ih
    · exact odd_internal n a b hn (Nat.not_even_iff_odd.mp hp) ha hb hab hlt had ih
  · have hb' := (Finset.mem_Icc.mp hb).2
    have he := hbranch.resolve_right hlt
    have heq : b = n := by omega
    subst b
    exact even_last hn he ha hab had ih

end OMA.R_mo_450427_R2_H2_R1
