import OMAReductions.R_oeis_a330077_R1
import Mathlib

/-!
# oeis-a330077.R1.H1: Finite verification for 5040 < n ≤ 20000

For every `5041 ≤ n ≤ 20000`, we compute the strictly increasing divisor list `ds` of `n`
by peeling prime factors `≤ 139` (`smallPrimes`, `142^2 = 20164 > 20000`) with early exit
when `m ≤ 1` or `m < p^2` and linear `mergeLt` merging, skip `d(n) ≤ 3` and odd `n` with
`d(n) ≤ 10` analytically, and verify `H(n) < d(n)` via cutoff upper bounds (`T = k`, `4k`,
and exact `20001`) across 30 `decide +kernel` blocks.
-/

namespace A330077H1

open OMA.S_oeis_a330077

def noDiv6 (m d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if m < d * d then true
    else if m % d == 0 || m % (d + 2) == 0 then false
    else noDiv6 m (d + 6) f

def isPrimeBool (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 || m == 3 then true
  else if m % 2 == 0 || m % 3 == 0 then false
  else noDiv6 m 5 (m + 1)

lemma noDiv6_complete (m : ℕ) (hm : m.Prime) :
    ∀ f d, 5 ≤ d → m < (d + 6 * f) ^ 2 → noDiv6 m d (f + 1) = true := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt
    simp only [Nat.mul_zero, Nat.add_zero, Nat.pow_two] at hlt
    simp [noDiv6, hlt]
  | succ f ih =>
    intro d hd hlt
    unfold noDiv6
    split_ifs with hsq hdiv
    · rfl
    · exfalso
      have hdsq : d * d ≤ m := Nat.le_of_not_lt hsq
      simp only [Bool.or_eq_true, beq_iff_eq] at hdiv
      rcases hdiv with hd0 | hd20
      · rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd0) with rfl | rfl
        · omega
        · nlinarith
      · rcases hm.eq_one_or_self_of_dvd (d + 2) (Nat.dvd_of_mod_eq_zero hd20) with h1 | hm2
        · omega
        · nlinarith
    · exact ih (d + 6) (by omega) (by convert hlt using 2; ring)

lemma isPrimeBool_complete (m : ℕ) (hm : m.Prime) : isPrimeBool m = true := by
  unfold isPrimeBool
  split_ifs with hm2 hm23 hm6
  · have := hm.two_le; omega
  · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq] at hm6 hm23
    exfalso
    rcases hm6 with h2 | h3
    · rcases hm.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · exact hm23 (Or.inl h.symm)
    · rcases hm.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h
      · omega
      · exact hm23 (Or.inr h.symm)
  · exact noDiv6_complete m hm m 5 (by decide) (by nlinarith)

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide +kernel
private lemma smallPrimes_sorted : smallPrimes.Pairwise (· < ·) := by decide +kernel
private lemma smallPrimes_le139 : ∀ p ∈ smallPrimes, p ≤ 139 := by decide +kernel
private lemma smallPrimes_cover : ∀ q ≤ 141, isPrimeBool q = true → q ∈ smallPrimes := by decide +kernel

lemma prime_of_lt_sq (n p : ℕ) (hn2 : 2 ≤ n) (hp_mem : p ∈ smallPrimes) (hlt : n < p * p)
    (hno : ∀ q ∈ smallPrimes, q < p → ¬ q ∣ n) : n.Prime := by
  by_contra hnp
  have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : n.minFac ∣ n := Nat.minFac_dvd n
  have hqsq : n.minFac * n.minFac ≤ n := by
    simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt_p : n.minFac < p := by nlinarith
  have hp139 : p ≤ 139 := smallPrimes_le139 p hp_mem
  have hq141 : n.minFac ≤ 141 := by omega
  have hqmem : n.minFac ∈ smallPrimes := smallPrimes_cover _ hq141 (isPrimeBool_complete _ hqp)
  exact hno _ hqmem hq_lt_p hqd

lemma prime_of_no_small_dvd (n : ℕ) (hn2 : 2 ≤ n) (hn20k : n ≤ 20000)
    (hdvd : ∀ p ∈ smallPrimes, ¬ p ∣ n) : n.Prime := by
  by_contra hnp
  have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : n.minFac ∣ n := Nat.minFac_dvd n
  have hqsq : n.minFac * n.minFac ≤ n := by
    simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hq141 : n.minFac ≤ 141 := by nlinarith
  have hqmem : n.minFac ∈ smallPrimes := smallPrimes_cover _ hq141 (isPrimeBool_complete _ hqp)
  exact hdvd _ hqmem hqd

def mergeLt : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeLt xs (y :: ys)
    else y :: mergeLt (x :: xs) ys
termination_by a b => a.length + b.length

lemma mergeLt_perm : ∀ a b : List ℕ, (mergeLt a b).Perm (a ++ b) := by
  intro a b
  induction hn : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    cases a with
    | nil => simp [mergeLt]
    | cons x xs =>
      cases b with
      | nil => simp [mergeLt]
      | cons y ys =>
        unfold mergeLt
        split_ifs with hxy
        · have hperm := ih (xs.length + (y :: ys).length) (by simp at hn ⊢; omega) xs (y :: ys) rfl
          simpa [List.cons_append] using List.Perm.cons x hperm
        · have hperm := ih ((x :: xs).length + ys.length) (by simp at hn ⊢; omega) (x :: xs) ys rfl
          have h1 : (y :: mergeLt (x :: xs) ys).Perm (y :: (x :: xs ++ ys)) := List.Perm.cons y hperm
          have h2 : (y :: (x :: xs ++ ys)).Perm (x :: xs ++ y :: ys) := List.perm_middle.symm
          exact h1.trans h2

lemma mergeLt_sorted : ∀ a b : List ℕ, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x ∈ a, ∀ y ∈ b, x ≠ y) → (mergeLt a b).Pairwise (· < ·) := by
  intro a b
  induction hn : a.length + b.length using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    intro ha hb hdisj
    cases a with
    | nil => simpa [mergeLt] using hb
    | cons x xs =>
      cases b with
      | nil => simpa [mergeLt] using ha
      | cons y ys =>
        unfold mergeLt
        have ha' := List.pairwise_cons.mp ha
        have hb' := List.pairwise_cons.mp hb
        split_ifs with hxy
        · have hlt : x < y := lt_of_le_of_ne hxy (hdisj x (by simp) y (by simp))
          have htail := ih (xs.length + (y :: ys).length) (by simp at hn ⊢; omega) xs (y :: ys) rfl
            ha'.2 hb (fun u hu v hv => hdisj u (by simp [hu]) v hv)
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, htail⟩
          have hz_mem : z ∈ xs ++ y :: ys := (mergeLt_perm xs (y :: ys)).mem_iff.mp hz
          simp only [List.mem_append, List.mem_cons] at hz_mem
          rcases hz_mem with hxs | rfl | hys
          · exact ha'.1 z hxs
          · exact hlt
          · exact lt_trans hlt (hb'.1 z hys)
        · have hlt : y < x := by omega
          have htail := ih ((x :: xs).length + ys.length) (by simp at hn ⊢; omega) (x :: xs) ys rfl
            ha hb'.2 (fun u hu v hv => hdisj u hu v (by simp [hv]))
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, htail⟩
          have hz_mem : z ∈ x :: xs ++ ys := (mergeLt_perm (x :: xs) ys).mem_iff.mp hz
          simp only [List.mem_append, List.mem_cons] at hz_mem
          rcases hz_mem with (rfl | hxs) | hys
          · exact hlt
          · exact lt_trans hlt (ha'.1 z hxs)
          · exact hb'.1 z hys

def peelExp (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 0)
  | f + 1, m =>
    if m % p == 0 then
      let res := peelExp p f (m / p)
      (res.1, res.2 + 1)
    else (m, 0)

lemma peelExp_spec (p : ℕ) (hp : 2 ≤ p) : ∀ f m, 0 < m → m < 2 ^ f →
    let res := peelExp p f m
    m = res.1 * p ^ res.2 ∧ ¬ p ∣ res.1 ∧ 0 < res.1 ∧ res.1 ≤ m := by
  intro f
  induction f with
  | zero =>
    intro m hm hlt
    simp at hlt
    omega
  | succ f ih =>
    intro m hm hlt
    unfold peelExp
    by_cases hdiv : (m % p == 0) = true
    · rw [if_pos hdiv]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hdiv_lt : m / p < 2 ^ f := by
        have h1 : m / p ≤ m / 2 := Nat.div_le_div_left hp (by decide)
        have h2 : m / 2 < 2 ^ f := by
          rw [Nat.pow_succ] at hlt
          omega
        omega
      obtain ⟨h_eq, hnd, hpos, hle⟩ := ih (m / p) hdiv_pos hdiv_lt
      refine ⟨?_, hnd, hpos, ?_⟩
      · have hm_eq : m = (m / p) * p := by rw [Nat.div_mul_cancel hdvd]
        conv_lhs => rw [hm_eq, h_eq, mul_assoc, ← Nat.pow_succ]
      · exact le_trans hle (Nat.div_le_self m p)
    · rw [if_neg hdiv]
      refine ⟨by simp, ?_, hm, le_rfl⟩
      intro hd
      exact hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))

def mulPows (p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | e + 1, ds => mergeLt ds ((mulPows p e ds).map (· * p))

lemma mulPows_spec (p : ℕ) (hp : p.Prime) : ∀ (e : ℕ) (ds : List ℕ),
    ds.Pairwise (· < ·) → (∀ d ∈ ds, ¬ p ∣ d) →
    (mulPows p e ds).Pairwise (· < ·) ∧
    (∀ x, x ∈ mulPows p e ds ↔ ∃ u ∈ ds, ∃ i ≤ e, x = u * p ^ i) := by
  intro e
  induction e with
  | zero =>
    intro ds hpw _
    refine ⟨hpw, fun x => ⟨fun hx => ⟨x, hx, 0, le_rfl, by simp⟩, ?_⟩⟩
    rintro ⟨u, hu, i, hi, rfl⟩
    have : i = 0 := by omega
    subst this
    simpa [mulPows] using hu
  | succ e ih =>
    intro ds hpw hnd
    obtain ⟨hpw_e, hmem_e⟩ := ih ds hpw hnd
    have hmap_pw : ((mulPows p e ds).map (· * p)).Pairwise (· < ·) := by
      refine List.pairwise_map.mpr ?_
      exact hpw_e.imp fun {a b} hab => Nat.mul_lt_mul_of_pos_right hab hp.pos
    have hdisj : ∀ x ∈ ds, ∀ y ∈ (mulPows p e ds).map (· * p), x ≠ y := by
      intro x hx y hy hxy
      simp only [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      exact hnd x hx ⟨z, by rw [hxy, mul_comm]⟩
    refine ⟨mergeLt_sorted ds _ hpw hmap_pw hdisj, fun x => ?_⟩
    rw [mulPows, (mergeLt_perm ds _).mem_iff, List.mem_append, List.mem_map]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨x, hx, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨u, hu, i, hi, rfl⟩ := (hmem_e y).mp hy
        exact ⟨u, hu, i + 1, Nat.succ_le_succ hi, by rw [Nat.pow_succ]; ring⟩
    · rintro ⟨u, hu, i, hi, rfl⟩
      cases i with
      | zero => left; simpa using hu
      | succ i =>
        right
        refine ⟨u * p ^ i, (hmem_e _).mpr ⟨u, hu, i, by omega, rfl⟩, ?_⟩
        rw [Nat.pow_succ]; ring

def divsFast (m : ℕ) : List ℕ → List ℕ
  | [] => if m ≤ 1 then [1] else [1, m]
  | p :: ps =>
    if m ≤ 1 then [1]
    else if m < p * p then [1, m]
    else if m % p == 0 then
      let res := peelExp p 15 m
      mulPows p res.2 (divsFast res.1 ps)
    else divsFast m ps

private lemma divs_of_prime {m : ℕ} (hm : m.Prime) :
    ([1, m] : List ℕ).Pairwise (· < ·) ∧ ([1, m] : List ℕ).toFinset = m.divisors := by
  refine ⟨by simp [hm.one_lt], ?_⟩
  ext d
  simp [Nat.mem_divisors]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨one_dvd m, hm.ne_zero⟩
    · exact ⟨dvd_rfl, hm.ne_zero⟩
  · rintro ⟨hd, _⟩
    exact hm.eq_one_or_self_of_dvd d hd

lemma divsFast_spec (ps : List ℕ) :
    ∀ n, ps.Pairwise (· < ·) → (∀ p ∈ ps, p ∈ smallPrimes) →
    (∀ p ∈ smallPrimes, p ∉ ps → ¬ p ∣ n) →
    1 ≤ n → n ≤ 20000 →
    (divsFast n ps).Pairwise (· < ·) ∧ (divsFast n ps).toFinset = n.divisors := by
  induction ps with
  | nil =>
    intro n _ _ hno hn1 hn20k
    unfold divsFast
    split_ifs with hn_le1
    · have : n = 1 := by omega
      subst this
      simp
    · have hm2 : 2 ≤ n := by omega
      have hnp : n.Prime := prime_of_no_small_dvd n hm2 hn20k (fun p hp => hno p hp (by simp))
      exact divs_of_prime hnp
  | cons p ps ih =>
    intro n hps_pw hps_sub hno hn1 hn20k
    have hp_mem : p ∈ smallPrimes := hps_sub p (by simp)
    have hp : p.Prime := smallPrimes_prime p hp_mem
    have hps_pw_pair := List.pairwise_cons.mp hps_pw
    have hps_pw' : ps.Pairwise (· < ·) := hps_pw_pair.2
    have hps_sub' : ∀ q ∈ ps, q ∈ smallPrimes := fun q hq => hps_sub q (by simp [hq])
    unfold divsFast
    split_ifs with hn_le1 hlt_sq hdiv
    · have : n = 1 := by omega
      subst this
      simp
    · have hm2 : 2 ≤ n := by omega
      have hno_lt : ∀ q ∈ smallPrimes, q < p → ¬ q ∣ n := by
        intro q hq hqp
        apply hno q hq
        simp only [List.mem_cons, not_or]
        refine ⟨by omega, fun hqps => ?_⟩
        have := hps_pw_pair.1 q hqps
        omega
      exact divs_of_prime (prime_of_lt_sq n p hm2 hp_mem hlt_sq hno_lt)
    · have h2p : 2 ≤ p := hp.two_le
      have hn_lt : n < 2 ^ 15 := by omega
      obtain ⟨h_eq, hnd_p, hpos, hle⟩ := peelExp_spec p h2p 15 n hn1 hn_lt
      have hno' : ∀ q ∈ smallPrimes, q ∉ ps → ¬ q ∣ (peelExp p 15 n).1 := by
        intro q hq hqn hqd
        by_cases hqp : q = p
        · exact hnd_p (hqp ▸ hqd)
        · have hqn' : q ∉ p :: ps := by
            simp only [List.mem_cons, not_or]
            exact ⟨hqp, hqn⟩
          exact hno q hq hqn' (dvd_trans hqd ⟨p ^ (peelExp p 15 n).2, h_eq⟩)
      obtain ⟨hpw_sub, hfin_sub⟩ := ih (peelExp p 15 n).1 hps_pw' hps_sub' hno' hpos (le_trans hle hn20k)
      set ds := divsFast (peelExp p 15 n).1 ps
      have hnd_ds : ∀ d ∈ ds, ¬ p ∣ d := by
        intro d hd hpd
        have hd_mem : d ∈ (peelExp p 15 n).1.divisors := by
          rw [← hfin_sub]
          exact List.mem_toFinset.mpr hd
        exact hnd_p (dvd_trans hpd (Nat.dvd_of_mem_divisors hd_mem))
      obtain ⟨hpw_mul, hmem_mul⟩ := mulPows_spec p hp (peelExp p 15 n).2 ds hpw_sub hnd_ds
      refine ⟨hpw_mul, ?_⟩
      ext d
      rw [List.mem_toFinset, hmem_mul, Nat.mem_divisors]
      constructor
      · rintro ⟨u, hu, i, hi, rfl⟩
        have hu_mem : u ∈ (peelExp p 15 n).1.divisors := hfin_sub ▸ List.mem_toFinset.mpr hu
        have hu_dvd : u ∣ (peelExp p 15 n).1 := Nat.dvd_of_mem_divisors hu_mem
        refine ⟨?_, by omega⟩
        rw [h_eq]
        exact mul_dvd_mul hu_dvd (Nat.pow_dvd_pow p hi)
      · rintro ⟨hd_dvd, _⟩
        rw [h_eq] at hd_dvd
        rcases Nat.dvd_mul.mp hd_dvd with ⟨u, v, hu, hv, rfl⟩
        have hu_mem : u ∈ ds := List.mem_toFinset.mp (hfin_sub ▸ Nat.mem_divisors.mpr ⟨hu, by omega⟩)
        rcases (Nat.dvd_prime_pow hp).mp hv with ⟨i, hi, rfl⟩
        exact ⟨u, hu_mem, i, hi, rfl⟩
    · have hndiv : n % p ≠ 0 := fun h => hdiv (beq_iff_eq.mpr h)
      have hno' : ∀ q ∈ smallPrimes, q ∉ ps → ¬ q ∣ n := by
        intro q hq hqn hqn_dvd
        by_cases hqp : q = p
        · exact hndiv (Nat.mod_eq_zero_of_dvd (hqp ▸ hqn_dvd))
        · refine hno q hq ?_ hqn_dvd
          simp only [List.mem_cons, not_or]
          exact ⟨hqp, hqn⟩
      exact ih n hps_pw' hps_sub' hno' hn1 hn20k

def pairRat (d e : ℕ) : ℚ :=
  if d < e then 1 / ((e : ℚ) - (d : ℚ))
  else if e < d then 1 / ((d : ℚ) - (e : ℚ))
  else 0

def sumWithRat (d : ℕ) : List ℕ → ℚ
  | [] => 0
  | e :: es => pairRat d e + sumWithRat d es

def sumPairsRat : List ℕ → ℚ
  | [] => 0
  | d :: ds => sumWithRat d ds + sumPairsRat ds

lemma sumWithRat_eq_finset (d : ℕ) (ds : List ℕ) (hnd : ds.Nodup) (hnot : d ∉ ds) :
    sumWithRat d ds = ∑ e ∈ ds.toFinset.filter (fun e => d < e), 1 / ((e : ℚ) - (d : ℚ)) +
      ∑ e ∈ ds.toFinset.filter (fun e => e < d), 1 / ((d : ℚ) - (e : ℚ)) := by
  induction ds with
  | nil => simp [sumWithRat]
  | cons e es ih =>
    have hnd_pair := List.nodup_cons.mp hnd
    have hnot_es : d ∉ es := fun h => hnot (by simp [h])
    have ih' := ih hnd_pair.2 hnot_es
    have hne : d ≠ e := fun h => hnot (by simp [h])
    have he_not_mem : e ∉ es.toFinset := by simpa [List.mem_toFinset] using hnd_pair.1
    rw [sumWithRat, ih', List.toFinset_cons]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpair : pairRat d e = 1 / ((e : ℚ) - (d : ℚ)) := by simp [pairRat, hlt]
      have hf1 : (insert e es.toFinset).filter (fun x => d < x) =
          insert e (es.toFinset.filter (fun x => d < x)) := by
        ext x; simp; constructor <;> rintro (rfl | h) <;> simp_all
      have hf2 : (insert e es.toFinset).filter (fun x => x < d) =
          es.toFinset.filter (fun x => x < d) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | h, hx⟩
          · omega
          · exact ⟨h, hx⟩
        · rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩
      rw [hpair, hf1, hf2, Finset.sum_insert (by simp [he_not_mem])]
      ring
    · have hnotlt : ¬ d < e := by omega
      have hpair : pairRat d e = 1 / ((d : ℚ) - (e : ℚ)) := by simp [pairRat, hnotlt, hgt]
      have hf1 : (insert e es.toFinset).filter (fun x => d < x) =
          es.toFinset.filter (fun x => d < x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | h, hx⟩
          · omega
          · exact ⟨h, hx⟩
        · rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩
      have hf2 : (insert e es.toFinset).filter (fun x => x < d) =
          insert e (es.toFinset.filter (fun x => x < d)) := by
        ext x; simp; constructor <;> rintro (rfl | h) <;> simp_all
      rw [hpair, hf1, hf2, Finset.sum_insert (by simp [he_not_mem])]
      ring

lemma H_finset_eq_sumPairsRat (ds : List ℕ) (hnd : ds.Nodup) :
    ∑ p ∈ (ds.toFinset ×ˢ ds.toFinset).filter (fun p => p.1 < p.2), 1 / ((p.2 : ℚ) - (p.1 : ℚ)) =
      sumPairsRat ds := by
  induction ds with
  | nil => simp [sumPairsRat]
  | cons d ds ih =>
    have hnd_pair := List.nodup_cons.mp hnd
    have ih' := ih hnd_pair.2
    have hd_not : d ∉ ds.toFinset := by simpa [List.mem_toFinset] using hnd_pair.1
    rw [sumPairsRat, ← ih', List.toFinset_cons]
    have hsplit : ((insert d ds.toFinset ×ˢ insert d ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2)) =
        ((ds.toFinset ×ˢ ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2)) ∪
        ((ds.toFinset.filter (fun e => d < e)).image (fun e => (d, e))) ∪
        ((ds.toFinset.filter (fun e => e < d)).image (fun e => (e, d))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | ha, rfl | hb⟩, hab⟩
        · omega
        · left; right; exact ⟨b, ⟨hb, hab⟩, rfl, rfl⟩
        · right; exact ⟨a, ⟨ha, hab⟩, rfl, rfl⟩
        · left; left; exact ⟨⟨ha, hb⟩, hab⟩
      · rintro ((⟨⟨ha, hb⟩, hab⟩ | ⟨e, ⟨he, hde⟩, rfl, rfl⟩) | ⟨e, ⟨he, hed⟩, rfl, rfl⟩)
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
        · exact ⟨⟨Or.inl rfl, Or.inr he⟩, hde⟩
        · exact ⟨⟨Or.inr he, Or.inl rfl⟩, hed⟩
    have hdisj12 : Disjoint ((ds.toFinset ×ˢ ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2))
        ((ds.toFinset.filter (fun e => d < e)).image (fun e => (d, e))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨e, _, rfl, rfl⟩
      exact hd_not h1.1.1
    have hdisj12_3 : Disjoint (((ds.toFinset ×ˢ ds.toFinset).filter (fun p : ℕ × ℕ => p.1 < p.2)) ∪
        ((ds.toFinset.filter (fun e => d < e)).image (fun e => (d, e))))
        ((ds.toFinset.filter (fun e => e < d)).image (fun e => (e, d))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h12 h3
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq] at h12 h3
      rcases h3 with ⟨e, ⟨he, hed⟩, rfl, rfl⟩
      rcases h12 with ⟨⟨_, hb⟩, _⟩ | ⟨e', ⟨_, hde'⟩, hdeq, _⟩
      · exact hd_not hb
      · subst hdeq; omega
    rw [hsplit, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    have himg1 : ∑ x ∈ (ds.toFinset.filter (fun e => d < e)).image (fun e => (d, e)),
        1 / ((x.2 : ℚ) - (x.1 : ℚ)) =
        ∑ e ∈ ds.toFinset.filter (fun e => d < e), 1 / ((e : ℚ) - (d : ℚ)) := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).2
    have himg2 : ∑ x ∈ (ds.toFinset.filter (fun e => e < d)).image (fun e => (e, d)),
        1 / ((x.2 : ℚ) - (x.1 : ℚ)) =
        ∑ e ∈ ds.toFinset.filter (fun e => e < d), 1 / ((d : ℚ) - (e : ℚ)) := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).1
    rw [himg1, himg2, sumWithRat_eq_finset d ds hnd_pair.2 hnd_pair.1]
    ring

lemma sumPairsRat_le_three (ds : List ℕ) (hpw : ds.Pairwise (· < ·)) (hlen : ds.length ≤ 3)
    (hne : 1 ≤ ds.length) : sumPairsRat ds < (ds.length : ℚ) := by
  rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hne
  · simp [sumPairsRat, sumWithRat]
  · simp only [sumPairsRat, sumWithRat, add_zero]
    have hlt : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hdiff : (1 : ℚ) ≤ (b : ℚ) - a := by
      have : (a : ℚ) + 1 ≤ b := by exact_mod_cast hlt
      linarith
    have h1 : pairRat a b ≤ 1 := by
      simp only [pairRat, hlt, ↓reduceIte]
      rw [div_le_one (by linarith)]
      linarith
    have hlen2 : ([a, b] : List ℕ).length = 2 := rfl
    rw [hlen2, Nat.cast_ofNat]
    linarith
  · have h1 := List.pairwise_cons.mp hpw
    have h2 := List.pairwise_cons.mp h1.2
    have hab : a < b := h1.1 b (by simp)
    have hac : a < c := h1.1 c (by simp)
    have hbc : b < c := h2.1 c (by simp)
    have p1 : pairRat a b ≤ 1 := by
      simp only [pairRat, hab, ↓reduceIte]
      have hsub1 : (0 : ℚ) < (b : ℚ) - a := by
        have : (a : ℚ) < b := by exact_mod_cast hab
        linarith
      rw [div_le_one hsub1]
      have : (a : ℚ) + 1 ≤ b := by exact_mod_cast hab
      linarith
    have p2 : pairRat a c ≤ 1 / 2 := by
      simp only [pairRat, hac, ↓reduceIte]
      have hsub : (2 : ℚ) ≤ (c : ℚ) - a := by
        have : a + 2 ≤ c := by omega
        have : (a : ℚ) + 2 ≤ c := by exact_mod_cast this
        linarith
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hsub
    have p3 : pairRat b c ≤ 1 := by
      simp only [pairRat, hbc, ↓reduceIte]
      have hsub3 : (0 : ℚ) < (c : ℚ) - b := by
        have : (b : ℚ) < c := by exact_mod_cast hbc
        linarith
      rw [div_le_one hsub3]
      have : (b : ℚ) + 1 ≤ c := by exact_mod_cast hbc
      linarith
    have hlen3 : ([a, b, c] : List ℕ).length = 3 := rfl
    rw [hlen3]
    simp only [sumPairsRat, sumWithRat, add_zero, Nat.cast_ofNat]
    linarith
  · simp at hlen
    omega

def halfHarmTail : ℕ → ℕ → ℚ
  | _, 0 => 0
  | gap, m + 1 => 1 / (2 * (gap : ℚ)) + halfHarmTail (gap + 1) m

lemma sumWithRat_odd_le : ∀ (xs : List ℕ) (gap d : ℕ), 1 ≤ gap → xs.Pairwise (· < ·) →
    (∀ y ∈ xs, y % 2 = 1) → d % 2 = 1 → (∀ y ∈ xs, d + 2 * gap ≤ y) →
    sumWithRat d xs ≤ halfHarmTail gap xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ _ _ _ _
    simp [sumWithRat, halfHarmTail]
  | cons y ys ih =>
    intro gap d hgap hpw hys_odd hd_odd hbd
    have hy_odd : y % 2 = 1 := hys_odd y (by simp)
    have hys_odd' : ∀ z ∈ ys, z % 2 = 1 := fun z hz => hys_odd z (by simp [hz])
    have hy_bd : d + 2 * gap ≤ y := hbd y (by simp)
    have hlt : d < y := by omega
    have hpair : pairRat d y ≤ 1 / (2 * (gap : ℚ)) := by
      simp only [pairRat, hlt, ↓reduceIte]
      have hg : (0 : ℚ) < 2 * (gap : ℚ) := by
        have : (1 : ℚ) ≤ gap := by exact_mod_cast hgap
        linarith
      have hy_sub : 2 * (gap : ℚ) ≤ (y : ℚ) - d := by
        have : (d : ℚ) + 2 * gap ≤ y := by exact_mod_cast hy_bd
        linarith
      exact one_div_le_one_div_of_le hg hy_sub
    have hpw_pair := List.pairwise_cons.mp hpw
    have hbd' : ∀ z ∈ ys, d + 2 * (gap + 1) ≤ z := by
      intro z hz
      have hyz : y < z := hpw_pair.1 z hz
      have hz_odd : z % 2 = 1 := hys_odd' z hz
      omega
    have htail := ih (gap + 1) d (by omega) hpw_pair.2 hys_odd' hd_odd hbd'
    simp only [sumWithRat, List.length_cons, halfHarmTail]
    linarith

def oddSumBound : ℕ → ℚ
  | 0 => 0
  | k + 1 => halfHarmTail 1 k + oddSumBound k

lemma sumPairsRat_odd_le : ∀ ds : List ℕ, ds.Pairwise (· < ·) →
    (∀ d ∈ ds, d % 2 = 1) → sumPairsRat ds ≤ oddSumBound ds.length := by
  intro ds
  induction ds with
  | nil =>
    intro _ _
    simp [sumPairsRat, oddSumBound]
  | cons d rest ih =>
    intro hpw hodd
    have hd_odd : d % 2 = 1 := hodd d (by simp)
    have hrest_odd : ∀ y ∈ rest, y % 2 = 1 := fun y hy => hodd y (by simp [hy])
    have hpw_pair := List.pairwise_cons.mp hpw
    have hbd : ∀ y ∈ rest, d + 2 * 1 ≤ y := by
      intro y hy
      have hdy : d < y := hpw_pair.1 y hy
      have hy_odd : y % 2 = 1 := hrest_odd y hy
      omega
    have hw := sumWithRat_odd_le rest 1 d (by omega) hpw_pair.2 hrest_odd hd_odd hbd
    have ht := ih hpw_pair.2 hrest_odd
    simp only [sumPairsRat, List.length_cons, oddSumBound]
    linarith

private lemma oddSumBound_lt : ∀ k, 1 ≤ k → k ≤ 10 → oddSumBound k < (k : ℚ) := by
  intro k hk1 hk10
  interval_cases k <;> simp [oddSumBound, halfHarmTail] <;> norm_num

lemma sumPairsRat_odd_le_ten (n : ℕ) (hn_odd : n % 2 = 1) (ds : List ℕ)
    (hpw : ds.Pairwise (· < ·)) (hfin : ds.toFinset = n.divisors)
    (hlen : ds.length ≤ 10) (hne : 1 ≤ ds.length) : sumPairsRat ds < (ds.length : ℚ) := by
  have hodd : ∀ d ∈ ds, d % 2 = 1 := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors (hfin ▸ List.mem_toFinset.mpr hd)
    by_contra hne_odd
    have hd2 : d % 2 = 0 := by omega
    have h2n : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hd2) hd_dvd
    omega
  exact lt_of_le_of_lt (sumPairsRat_odd_le ds hpw hodd) (oddSumBound_lt ds.length hne hlen)

def sumWithAcc (S T bound d rem acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | e :: es =>
    if T ≤ e - d then acc + rem * bound
    else sumWithAcc S T bound d (rem - 1) (acc + (S / (e - d) + 1)) es

def sumPairsAcc (S T bound : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc
  | rem, acc, d :: ds =>
    sumPairsAcc S T bound (rem - 1) (sumWithAcc S T bound d (rem - 1) acc ds) ds

private lemma inv_diff_le (S T : ℕ) (hS : 1 ≤ S) (hT : 1 ≤ T) (diff : ℕ) (hdiff : T ≤ diff) :
    (1 : ℚ) / (diff : ℚ) ≤ ((S / T + 1 : ℕ) : ℚ) / (S : ℚ) := by
  have hdiff_pos : 0 < diff := by omega
  have hdiff_q : (0 : ℚ) < diff := by exact_mod_cast hdiff_pos
  have hS_q : (0 : ℚ) < S := by exact_mod_cast hS
  have hdm := Nat.div_add_mod S T
  have hml := Nat.mod_lt S hT
  have hnat : S ≤ (S / T + 1) * diff := by nlinarith
  have hq : (S : ℚ) ≤ ((S / T + 1 : ℕ) : ℚ) * (diff : ℚ) := by exact_mod_cast hnat
  rw [div_le_div_iff₀ hdiff_q hS_q]
  linarith

private lemma sumWithRat_tail_le (S T : ℕ) (hS : 1 ≤ S) (hT : 1 ≤ T) (d : ℕ) :
    ∀ xs : List ℕ, (∀ y ∈ xs, d < y ∧ T ≤ y - d) →
    sumWithRat d xs ≤ ((xs.length * (S / T + 1) : ℕ) : ℚ) / (S : ℚ) := by
  intro xs
  induction xs with
  | nil => intro _; simp [sumWithRat]
  | cons y ys ih =>
    intro hbd
    obtain ⟨hdy, hTdy⟩ := hbd y (by simp)
    have ih' := ih (fun z hz => hbd z (by simp [hz]))
    have hy_sub : ((y - d : ℕ) : ℚ) = (y : ℚ) - d := Nat.cast_sub (le_of_lt hdy)
    have hp : pairRat d y ≤ ((S / T + 1 : ℕ) : ℚ) / (S : ℚ) := by
      simp only [pairRat, hdy, ↓reduceIte]
      rw [← hy_sub]
      exact inv_diff_le S T hS hT (y - d) hTdy
    simp only [sumWithRat, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.cast_add, add_div]
    linarith

lemma sumWithAcc_le (S T : ℕ) (hS : 1 ≤ S) (hT : 1 ≤ T) (d : ℕ) :
    ∀ (xs : List ℕ) (acc : ℕ), xs.Pairwise (· < ·) → (∀ y ∈ xs, d < y) →
    (acc : ℚ) / S + sumWithRat d xs ≤
      (sumWithAcc S T (S / T + 1) d xs.length acc xs : ℚ) / S := by
  intro xs
  induction xs with
  | nil =>
    intro acc _ _
    simp [sumWithRat, sumWithAcc]
  | cons e es ih =>
    intro acc hpw hlt
    have hpw_pair := List.pairwise_cons.mp hpw
    have hde : d < e := hlt e (by simp)
    have hlt_es : ∀ y ∈ es, d < y := fun y hy => hlt y (by simp [hy])
    unfold sumWithAcc
    simp only [List.length_cons]
    split_ifs with hcut
    · have hbd : ∀ y ∈ e :: es, d < y ∧ T ≤ y - d := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_es
        · exact ⟨hde, hcut⟩
        · have hey := hpw_pair.1 y hy_es
          exact ⟨lt_trans hde hey, by omega⟩
      have htail := sumWithRat_tail_le S T hS hT d (e :: es) hbd
      simp only [List.length_cons] at htail ⊢
      rw [Nat.cast_add, add_div]
      linarith
    · rw [Nat.add_sub_cancel]
      have hpair : pairRat d e ≤ ((S / (e - d) + 1 : ℕ) : ℚ) / S := by
        simp only [pairRat, hde, ↓reduceIte]
        have he_sub : ((e - d : ℕ) : ℚ) = (e : ℚ) - d := Nat.cast_sub (le_of_lt hde)
        rw [← he_sub]
        exact inv_diff_le S (e - d) hS (by omega) (e - d) le_rfl
      have ih' := ih (acc + (S / (e - d) + 1)) hpw_pair.2 hlt_es
      simp only [sumWithRat] at ih' ⊢
      rw [Nat.cast_add, add_div] at ih'
      linarith

lemma sumPairsAcc_le (S T : ℕ) (hS : 1 ≤ S) (hT : 1 ≤ T) :
    ∀ (ds : List ℕ) (acc : ℕ), ds.Pairwise (· < ·) →
    (acc : ℚ) / S + sumPairsRat ds ≤
      (sumPairsAcc S T (S / T + 1) ds.length acc ds : ℚ) / S := by
  intro ds
  induction ds with
  | nil =>
    intro acc _
    simp [sumPairsRat, sumPairsAcc]
  | cons d ds ih =>
    intro acc hpw
    have hpw_pair := List.pairwise_cons.mp hpw
    unfold sumPairsAcc
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hw := sumWithAcc_le S T hS hT d ds acc hpw_pair.2 hpw_pair.1
    have ih' := ih (sumWithAcc S T (S / T + 1) d ds.length acc ds) hpw_pair.2
    simp only [sumPairsRat]
    linarith

def checkCut (T : ℕ) (ds : List ℕ) (k : ℕ) : Bool :=
  decide (sumPairsAcc 10000 T (10000 / T + 1) k 0 ds < k * 10000)

lemma checkCut_sound (T : ℕ) (hT : 1 ≤ T) (ds : List ℕ) (hpw : ds.Pairwise (· < ·))
    (h : checkCut T ds ds.length = true) : sumPairsRat ds < (ds.length : ℚ) := by
  dsimp [checkCut] at h
  rw [decide_eq_true_eq] at h
  have hle := sumPairsAcc_le 10000 T (by decide) hT ds 0 hpw
  simp only [Nat.cast_zero, zero_div, zero_add] at hle
  have hlt_q : (sumPairsAcc 10000 T (10000 / T + 1) ds.length 0 ds : ℚ) < (ds.length : ℚ) * 10000 := by
    exact_mod_cast h
  have hdiv : (sumPairsAcc 10000 T (10000 / T + 1) ds.length 0 ds : ℚ) / 10000 < (ds.length : ℚ) := by
    linarith
  linarith

def checkOne (n : ℕ) : Bool :=
  let ds := divsFast n smallPrimes
  let k := ds.length
  if k ≤ 3 then true
  else if n % 2 == 1 then
    if k ≤ 10 then true
    else checkCut k ds k || checkCut (4 * k) ds k || checkCut 20001 ds k
  else checkCut k ds k || checkCut (4 * k) ds k || checkCut 20001 ds k

lemma checkOne_sound (n : ℕ) (hn1 : 1 ≤ n) (hn20k : n ≤ 20000) (h : checkOne n = true) :
    H n < (n.divisors.card : ℚ) := by
  obtain ⟨hpw, hfin⟩ := divsFast_spec smallPrimes n smallPrimes_sorted (fun _ hp => hp)
    (fun q hq hq_not => absurd hq hq_not) hn1 hn20k
  set ds := divsFast n smallPrimes
  have hnd : ds.Nodup := hpw.nodup
  have hH : H n = sumPairsRat ds := by
    dsimp [H]
    rw [← hfin]
    exact H_finset_eq_sumPairsRat ds hnd
  have hcard : n.divisors.card = ds.length := by
    rw [← hfin, List.toFinset_card_of_nodup hnd]
  have hne : 1 ≤ ds.length := by
    have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
    rw [← hfin, List.mem_toFinset] at h1_mem
    exact List.length_pos_of_mem h1_mem
  rw [hH, hcard]
  dsimp [checkOne] at h
  by_cases hk3 : ds.length ≤ 3
  · exact sumPairsRat_le_three ds hpw hk3 hne
  · rw [if_neg hk3] at h
    by_cases hodd : (n % 2 == 1) = true
    · rw [if_pos hodd] at h
      by_cases hk10 : ds.length ≤ 10
      · exact sumPairsRat_odd_le_ten n (beq_iff_eq.mp hodd) ds hpw hfin hk10 hne
      · rw [if_neg hk10] at h
        simp only [Bool.or_eq_true] at h
        rcases h with (hc1 | hc2) | hc3
        · exact checkCut_sound ds.length hne ds hpw hc1
        · exact checkCut_sound (4 * ds.length) (by omega) ds hpw hc2
        · exact checkCut_sound 20001 (by decide) ds hpw hc3
    · rw [if_neg hodd] at h
      simp only [Bool.or_eq_true] at h
      rcases h with (hc1 | hc2) | hc3
      · exact checkCut_sound ds.length hne ds hpw hc1
      · exact checkCut_sound (4 * ds.length) (by omega) ds hpw hc2
      · exact checkCut_sound 20001 (by decide) ds hpw hc3

def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkRange (lo + 1) len

lemma checkRange_spec (lo : ℕ) : ∀ len, checkRange lo len = true →
    1 ≤ lo → lo + len ≤ 20001 →
    ∀ n, lo ≤ n → n < lo + len → H n < (n.divisors.card : ℚ) := by
  intro len
  induction len generalizing lo with
  | zero => intro _ _ _ n hn1 hn2; omega
  | succ len ih =>
    intro h hlo hhi n hn1 hn2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · exact checkOne_sound _ hlo (by omega) h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega) n hgt (by omega)

private lemma ok0 : checkRange 5041 500 = true := by decide +kernel
private lemma ok1 : checkRange 5541 500 = true := by decide +kernel
private lemma ok2 : checkRange 6041 500 = true := by decide +kernel
private lemma ok3 : checkRange 6541 500 = true := by decide +kernel
private lemma ok4 : checkRange 7041 500 = true := by decide +kernel
private lemma ok5 : checkRange 7541 500 = true := by decide +kernel
private lemma ok6 : checkRange 8041 500 = true := by decide +kernel
private lemma ok7 : checkRange 8541 500 = true := by decide +kernel
private lemma ok8 : checkRange 9041 500 = true := by decide +kernel
private lemma ok9 : checkRange 9541 500 = true := by decide +kernel
private lemma ok10 : checkRange 10041 500 = true := by decide +kernel
private lemma ok11 : checkRange 10541 500 = true := by decide +kernel
private lemma ok12 : checkRange 11041 500 = true := by decide +kernel
private lemma ok13 : checkRange 11541 500 = true := by decide +kernel
private lemma ok14 : checkRange 12041 500 = true := by decide +kernel
private lemma ok15 : checkRange 12541 500 = true := by decide +kernel
private lemma ok16 : checkRange 13041 500 = true := by decide +kernel
private lemma ok17 : checkRange 13541 500 = true := by decide +kernel
private lemma ok18 : checkRange 14041 500 = true := by decide +kernel
private lemma ok19 : checkRange 14541 500 = true := by decide +kernel
private lemma ok20 : checkRange 15041 500 = true := by decide +kernel
private lemma ok21 : checkRange 15541 500 = true := by decide +kernel
private lemma ok22 : checkRange 16041 500 = true := by decide +kernel
private lemma ok23 : checkRange 16541 500 = true := by decide +kernel
private lemma ok24 : checkRange 17041 500 = true := by decide +kernel
private lemma ok25 : checkRange 17541 500 = true := by decide +kernel
private lemma ok26 : checkRange 18041 500 = true := by decide +kernel
private lemma ok27 : checkRange 18541 500 = true := by decide +kernel
private lemma ok28 : checkRange 19041 500 = true := by decide +kernel
private lemma ok29 : checkRange 19541 460 = true := by decide +kernel

end A330077H1

open A330077H1 in
theorem OMA.solution : OMA.R_oeis_a330077_R1.H1 := by
  intro n hn5040 hn20k
  by_cases h_12540 : n ≤ 12540
  ·
    by_cases h_8540 : n ≤ 8540
    ·
      by_cases h_6540 : n ≤ 6540
      ·
        by_cases h_5540 : n ≤ 5540
        ·
          exact checkRange_spec 5041 500 ok0 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_6040 : n ≤ 6040
          ·
            exact checkRange_spec 5541 500 ok1 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 6041 500 ok2 (by omega) (by omega) n (by omega) (by omega)
      ·
        by_cases h_7540 : n ≤ 7540
        ·
          by_cases h_7040 : n ≤ 7040
          ·
            exact checkRange_spec 6541 500 ok3 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 7041 500 ok4 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_8040 : n ≤ 8040
          ·
            exact checkRange_spec 7541 500 ok5 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 8041 500 ok6 (by omega) (by omega) n (by omega) (by omega)
    ·
      by_cases h_10540 : n ≤ 10540
      ·
        by_cases h_9540 : n ≤ 9540
        ·
          by_cases h_9040 : n ≤ 9040
          ·
            exact checkRange_spec 8541 500 ok7 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 9041 500 ok8 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_10040 : n ≤ 10040
          ·
            exact checkRange_spec 9541 500 ok9 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 10041 500 ok10 (by omega) (by omega) n (by omega) (by omega)
      ·
        by_cases h_11540 : n ≤ 11540
        ·
          by_cases h_11040 : n ≤ 11040
          ·
            exact checkRange_spec 10541 500 ok11 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 11041 500 ok12 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_12040 : n ≤ 12040
          ·
            exact checkRange_spec 11541 500 ok13 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 12041 500 ok14 (by omega) (by omega) n (by omega) (by omega)
  ·
    by_cases h_16040 : n ≤ 16040
    ·
      by_cases h_14040 : n ≤ 14040
      ·
        by_cases h_13040 : n ≤ 13040
        ·
          exact checkRange_spec 12541 500 ok15 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_13540 : n ≤ 13540
          ·
            exact checkRange_spec 13041 500 ok16 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 13541 500 ok17 (by omega) (by omega) n (by omega) (by omega)
      ·
        by_cases h_15040 : n ≤ 15040
        ·
          by_cases h_14540 : n ≤ 14540
          ·
            exact checkRange_spec 14041 500 ok18 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 14541 500 ok19 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_15540 : n ≤ 15540
          ·
            exact checkRange_spec 15041 500 ok20 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 15541 500 ok21 (by omega) (by omega) n (by omega) (by omega)
    ·
      by_cases h_18040 : n ≤ 18040
      ·
        by_cases h_17040 : n ≤ 17040
        ·
          by_cases h_16540 : n ≤ 16540
          ·
            exact checkRange_spec 16041 500 ok22 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 16541 500 ok23 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_17540 : n ≤ 17540
          ·
            exact checkRange_spec 17041 500 ok24 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 17541 500 ok25 (by omega) (by omega) n (by omega) (by omega)
      ·
        by_cases h_19040 : n ≤ 19040
        ·
          by_cases h_18540 : n ≤ 18540
          ·
            exact checkRange_spec 18041 500 ok26 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 18541 500 ok27 (by omega) (by omega) n (by omega) (by omega)
        ·
          by_cases h_19540 : n ≤ 19540
          ·
            exact checkRange_spec 19041 500 ok28 (by omega) (by omega) n (by omega) (by omega)
          ·
            exact checkRange_spec 19541 460 ok29 (by omega) (by omega) n (by omega) (by omega)
