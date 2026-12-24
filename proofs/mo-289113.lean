import OMAStatements.S_mo_289113

namespace Astra289113
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def D (n : ℕ) : ℤ := ∑ k ∈ Ioc 0 n, ((n / k : ℕ) : ℤ)

def U (n : ℕ) : ℤ := ∑ k ∈ Ioc 0 n.sqrt, μ k * D (n / k ^ 2)

def sqMu : ArithmeticFunction ℤ where
  toFun n := if n.sqrt ^ 2 = n then μ n.sqrt else 0
  map_zero' := by simp

theorem mu_sum (n : ℕ) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

theorem root_one {n : ℕ} :
    Nat.floorRoot 2 n = 1 ↔ Squarefree n := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    rw [← sq, Nat.pow_dvd_iff_dvd_floorRoot, h] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  · intro hs
    exact Nat.isUnit_iff.mp (hs _ (by rw [← sq]; exact Nat.floorRoot_pow_dvd))

theorem sqMu_filter (s : Finset ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ s, sqMu d * f d =
      ∑ d ∈ s with d.sqrt ^ 2 = d, μ d.sqrt * f d := by
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  change (if d.sqrt ^ 2 = d then μ d.sqrt else 0) * _ = _
  simp [ite_mul]

theorem sqMu_sum (n : ℕ) :
    (sqMu * (ζ : ArithmeticFunction ℤ)) n = if Squarefree n then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [coe_mul_zeta_apply]
  have h := sqMu_filter n.divisors (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  trans ∑ d ∈ (Nat.floorRoot 2 n).divisors, μ d
  rotate_left
  · simp only [mu_sum, root_one]
  have h0 : Nat.floorRoot 2 n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩
  refine sum_nbij' Nat.sqrt (· ^ 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hd, he⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp
      (by rw [he]; exact (Nat.mem_divisors.mp hd).1), h0⟩
  · intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mpr
      (Nat.mem_divisors.mp hd).1, hn⟩, by simp [sq]⟩
  · exact fun _ hd => (mem_filter.mp hd).2
  · simp [sq]

theorem unitary (n : ℕ) (hn : n ≠ 0) :
    (sqMu * (ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) n =
      (2 : ℤ) ^ n.primeFactors.card := by
  rw [coe_mul_zeta_apply]
  simp_rw [sqMu_sum]
  rw [← sum_filter, Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  simp

theorem D_eq (n : ℕ) :
    (∑ k ∈ Ioc 0 n, ((ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) k) =
      D n := by
  rw [sum_Ioc_mul_zeta_eq_sum]
  refine sum_congr rfl fun k hk => ?_
  simp [(mem_Ioc.mp hk).1.ne']

theorem U_eq (n : ℕ) :
    U n = ∑ k ∈ Ioc 0 n, (2 : ℤ) ^ k.primeFactors.card := by
  symm
  trans ∑ k ∈ Ioc 0 n, (sqMu * (ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) k
  · exact sum_congr rfl fun k hk => (unitary k (mem_Ioc.mp hk).1.ne').symm
  rw [mul_assoc, sum_Ioc_mul_eq_sum_sum]
  simp_rw [D_eq]
  rw [sqMu_filter]
  refine sum_nbij' Nat.sqrt (· ^ 2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, he⟩ := mem_filter.mp hd
    obtain ⟨hp, hl⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨Nat.sqrt_pos.mpr hp, Nat.sqrt_le_sqrt hl⟩
  · intro d hd
    obtain ⟨hp, hl⟩ := mem_Ioc.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity, by rw [sq]; exact Nat.le_sqrt.mp hl⟩,
      by simp [sq]⟩
  · exact fun _ hd => (mem_filter.mp hd).2
  · simp [sq]
  · intro d hd
    simp only [(mem_filter.mp hd).2]

def ppSet (n : ℕ) := (Ioc 0 n).filter (fun k => k.primeFactors.card = 1)

theorem unitary_congr {k : ℕ} (hk : 0 < k) :
    (2 : ℤ) ^ k.primeFactors.card ≡
      (if k = 1 then 1 else 0) + (if k.primeFactors.card = 1 then 2 else 0) [ZMOD 4] := by
  by_cases h : k = 1
  · simp [h]
  have he : k.primeFactors.card ≠ 0 := by
    simp [card_eq_zero, Nat.primeFactors_eq_empty, h, hk.ne']
  split_ifs with h2
  · simp [h2]
  · rw [zero_add, Int.modEq_zero_iff_dvd]
    exact pow_dvd_pow 2 (show 2 ≤ k.primeFactors.card by omega)

theorem mod_sum {ι : Type} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD 4]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD 4] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

theorem U_congr {n : ℕ} (hn : 0 < n) :
    U n - 1 ≡ 2 * ((ppSet n).card : ℤ) [ZMOD 4] := by
  rw [U_eq]
  have h := mod_sum (Ioc 0 n) _ _ (fun k hk => unitary_congr (mem_Ioc.mp hk).1)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at h
  have he : (Ioc 0 n).filter (· = 1) = {1} := by ext; simp; grind
  rw [he, sum_singleton, sum_const, nsmul_eq_mul, mul_comm] at h
  exact (show _ ≡ _ [ZMOD 4] from by simpa [ppSet] using h.sub_right 1)

end Astra289113

namespace Astra289113
open Finset ArithmeticFunction OMA.S_mo_289113
open scoped ArithmeticFunction.Moebius

def ppExp (m : ℕ) := m.factorization m.minFac

theorem ppExp_pow {p j : ℕ} (hp : p.Prime) (hj : 0 < j) : ppExp (p ^ j) = j := by
  rw [ppExp, hp.pow_minFac hj.ne', hp.factorization_pow, Finsupp.single_eq_same]

theorem pp_mem {m n : ℕ} : m ∈ ppSet n ↔ m ≤ n ∧ IsPrimePow m := by
  simp only [ppSet, mem_filter, mem_Ioc, ← isPrimePow_iff_card_primeFactors_eq_one]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

theorem pp_card (n k : ℕ) (hk : 0 < k) :
    (ppSet (Nat.nthRoot k n)).card = ((ppSet n).filter fun m => k ∣ ppExp m).card := by
  refine card_bij (fun m _ => m ^ k) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hle,hpp⟩ := pp_mem.mp hm
    refine mem_filter.mpr ⟨pp_mem.mpr ⟨(Nat.le_nthRoot_iff hk.ne').mp hle,
      hpp.pow hk.ne'⟩, ?_⟩
    rw [ppExp, Nat.pow_minFac hk.ne', Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · exact fun _ _ _ _ he => Nat.pow_left_injective hk.ne' he
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hle,hpp⟩ := pp_mem.mp hm
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [ppExp_pow hp hj] at hd
    obtain ⟨i,rfl⟩ := hd
    have hi : i ≠ 0 := by rintro rfl; simp at hj
    have eq : (p ^ i) ^ k = p ^ (k * i) := by rw [← pow_mul, mul_comm]
    exact ⟨p ^ i, pp_mem.mpr ⟨(Nat.le_nthRoot_iff hk.ne').mpr (eq.symm ▸ hle),
      hp.isPrimePow.pow hi⟩, eq⟩

def primes (n : ℕ) := (Ioc 0 n).filter Nat.Prime

theorem exp_sum {m n : ℕ} (hm : m ∈ ppSet n) :
    (∑ k ∈ Ioc 0 n.log2, if k ∣ ppExp m then μ k else 0) =
      if m.Prime then 1 else 0 := by
  obtain ⟨hl,hpp⟩ := pp_mem.mp hm
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hjl : j ≤ n.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans hl)
  have he : (Ioc 0 n.log2).filter (· ∣ j) = j.divisors := by
    ext k
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hj.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hj,
      (Nat.le_of_dvd hj h.1).trans hjl⟩,h.1⟩⟩
  simp_rw [ppExp_pow hp hj]
  rw [← sum_filter, he, mu_sum]
  by_cases h : j = 1
  · simp [h, hp]
  · simp [h, Nat.Prime.not_prime_pow' h]

theorem invert_pp (n : ℕ) :
    ∑ k ∈ Ioc 0 n.log2, μ k * ((ppSet (Nat.nthRoot k n)).card : ℤ) =
      ((primes n).card : ℤ) := by
  trans ∑ k ∈ Ioc 0 n.log2, ∑ m ∈ ppSet n, if k ∣ ppExp m then μ k else 0
  · refine sum_congr rfl fun k hk => ?_
    rw [pp_card n k (mem_Ioc.mp hk).1, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_comm]
  trans ∑ m ∈ ppSet n, if m.Prime then (1 : ℤ) else 0
  · exact sum_congr rfl fun _ hm => exp_sum hm
  have he : (ppSet n).filter Nat.Prime = primes n := by
    ext m
    simp only [primes, mem_filter, pp_mem, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.isPrimePow⟩,h.2⟩⟩
  rw [← sum_filter, he]
  simp

def twicePi (n : ℕ) : ℤ :=
  ∑ k ∈ Ioc 0 n.log2, μ k * (U (Nat.nthRoot k n) - 1)

theorem twicePi_congr {n : ℕ} (hn : 0 < n) :
    twicePi n ≡ 2 * ((primes n).card : ℤ) [ZMOD 4] := by
  rw [← invert_pp, mul_sum]
  refine mod_sum _ _ _ fun k hk => ?_
  have hp : 1 ≤ Nat.nthRoot k n := (Nat.le_nthRoot_iff (mem_Ioc.mp hk).1.ne').mpr
    (by rw [one_pow]; exact hn)
  rw [mul_left_comm]
  exact (U_congr hp).mul_left _

theorem parity_formula {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((twicePi b - twicePi (a - 1)) % 4).toNat / 2 = primeParity a b := by
  have h := (twicePi_congr (n := b) (by omega)).sub
    (twicePi_congr (n := a - 1) (by omega))
  have he : primes b = primes (a - 1) ∪ (Icc a b).filter Nat.Prime := by
    ext m
    simp only [primes, mem_union, mem_filter, mem_Ioc, mem_Icc]
    grind
  have hd : Disjoint (primes (a - 1)) ((Icc a b).filter Nat.Prime) := by
    simp only [disjoint_left, primes, mem_filter, mem_Ioc, mem_Icc]
    omega
  rw [he, card_union_of_disjoint hd] at h
  unfold Int.ModEq at h
  unfold primeParity
  omega

end Astra289113

namespace Astra289113
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def pref (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Ioc 0 n, f i

theorem hyperbola (f g : ℕ → ℤ) (q r : ℕ → ℕ) {N Y J : ℕ}
    (h : ∀ d i, 0 < d → 0 < i → (i ≤ q d ↔ d ≤ r i))
    (hy : Y ≤ N) (hu : q (Y+1) ≤ J) (hr : ∀ i ∈ Ioc 0 J, Y ≤ r i ∧ r i ≤ N) :
    ∑ d ∈ Ioc 0 N, f d * pref g (q d) =
      (∑ d ∈ Ioc 0 Y, f d * pref g (q d)) +
      ∑ i ∈ Ioc 0 J, g i * (pref f (r i) - pref f Y) := by
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hy]
  congr 1
  trans ∑ d ∈ Ioc Y N, ∑ i ∈ Ioc 0 J, if i ≤ q d then f d * g i else 0
  · refine sum_congr rfl fun d hd => ?_
    have hd' := (mem_Ioc.mp hd).1
    have hq : q d ≤ J := by
      by_cases hz : q d = 0
      · omega
      have hdq := (h d (q d) (by omega) (by omega)).mp le_rfl
      exact ((h (Y+1) (q d) (by omega) (by omega)).mpr (by omega)).trans hu
    have he : (Ioc 0 J).filter (· ≤ q d) = Ioc 0 (q d) := by
      ext; simp; omega
    rw [← sum_filter, he, pref, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ioc.mp hi).1
  have hir := hr i hi
  have he : (Ioc Y N).filter (fun d => i ≤ q d) = Ioc Y (r i) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    by_cases hd : Y < d
    · rw [h d i (by omega) hi']; omega
    · simp [hd]
  rw [← sum_filter, he, pref, pref, ← sum_Ioc_consecutive f (Nat.zero_le _) hir.1,
    add_sub_cancel_left, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def M := pref μ

def tau (n : ℕ) : ℤ := (sigma 0 n : ℕ)

theorem pref_tau (n : ℕ) : pref tau n = D n := by
  unfold pref tau D
  exact_mod_cast sum_Ioc_sigma0_eq_sum_div n

theorem U_split {n Y : ℕ} (hy : Y ≤ n.sqrt) :
    U n = (∑ d ∈ Ioc 0 Y, μ d * D (n / d^2)) +
      ∑ i ∈ Ioc 0 (n / (Y+1)^2), tau i * (M (n/i).sqrt - M Y) := by
  have h (d i : ℕ) (hd : 0 < d) (hi : 0 < i) :
      i ≤ n / d^2 ↔ d ≤ (n/i).sqrt := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hi, Nat.le_div_iff_mul_le (by positivity),
      sq, mul_comm i]
  have hh := hyperbola μ tau (fun d => n / d^2) (fun i => (n/i).sqrt) h hy le_rfl
    (fun i hi => ⟨(Nat.le_succ Y).trans ((h _ _ (Nat.succ_pos Y) (mem_Ioc.mp hi).1).mp
      (mem_Ioc.mp hi).2), Nat.sqrt_le_sqrt (Nat.div_le_self _ _)⟩)
  simp_rw [pref_tau] at hh
  exact hh

theorem div_flip (n d i : ℕ) (hd : 0 < d) (hi : 0 < i) :
    i ≤ n / d ↔ d ≤ n / i := by
  rw [Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le hi, mul_comm]

theorem pref_one (n : ℕ) : pref (fun _ => 1) n = (n : ℤ) := by simp [pref]

theorem D_split (n : ℕ) :
    D n = 2 * (∑ i ∈ Ioc 0 n.sqrt, ((n/i : ℕ) : ℤ)) - (n.sqrt : ℤ)^2 := by
  have hu : n/(n.sqrt + 1) ≤ n.sqrt := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_succ_sqrt n
  have hr (i : ℕ) (hi : i ∈ Ioc 0 n.sqrt) : n.sqrt ≤ n/i ∧ n/i ≤ n := by
    refine ⟨?_,Nat.div_le_self _ _⟩
    rw [Nat.le_div_iff_mul_le (mem_Ioc.mp hi).1]
    exact (Nat.mul_le_mul_left _ (mem_Ioc.mp hi).2).trans (Nat.sqrt_le n)
  have hh := hyperbola (fun _ => 1) (fun _ => 1) (fun i => n/i) (fun i => n/i)
    (div_flip n) (Nat.sqrt_le_self n) hu hr
  simp only [pref_one, one_mul, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul] at hh
  unfold D
  rw [hh]
  ring


theorem M_split {n t : ℕ} (ht : 0 < t) (htn : t ≤ n) :
    M n = 1 - (∑ k ∈ Ioc 1 t, M (n/k)) -
      ∑ i ∈ Ioc 0 (n/(t+1)), μ i * (((n/i : ℕ) : ℤ) - t) := by
  have h : ∑ k ∈ Ioc 0 n, M (n/k) = 1 := by
    have he := sum_Ioc_mul_eq_sum_sum (ζ : ArithmeticFunction ℤ) μ n
    rw [coe_zeta_mul_moebius] at he
    have hn : 1 ≤ n := by omega
    rw [← show (∑ k ∈ Ioc 0 n, (1 : ArithmeticFunction ℤ) k) = 1 by
      simp [one_apply, hn], he]
    refine sum_congr rfl fun k hk => ?_
    simp [M,pref,(mem_Ioc.mp hk).1.ne']
  have hh := hyperbola (fun _ => 1) μ (fun i => n/i) (fun i => n/i) (div_flip n)
    htn (J := n/(t+1)) le_rfl (fun i hi =>
      ⟨(Nat.le_succ t).trans ((div_flip n _ _ (Nat.succ_pos t) (mem_Ioc.mp hi).1).mp
        (mem_Ioc.mp hi).2), Nat.div_le_self _ _⟩)
  simp only [pref_one, one_mul] at hh
  unfold M at h ⊢
  rw [h, ← sum_Ioc_consecutive _ (show 0 ≤ (1:ℕ) by decide) (show 1 ≤ t by omega)] at hh
  rw [show Ioc 0 1 = ({1} : Finset ℕ) by decide, sum_singleton, Nat.div_one] at hh
  omega

theorem root_table {n i k : ℕ} (hi : 0 < i) (hk : 0 < k) :
    (n/i).sqrt / k = (n/(i*k^2)).sqrt := by
  apply eq_of_forall_le_iff
  intro j
  rw [Nat.le_div_iff_mul_le hk, Nat.le_sqrt, Nat.le_sqrt,
    Nat.le_div_iff_mul_le hi, Nat.le_div_iff_mul_le (by positivity)]
  ring_nf

theorem table_index {n i k Y : ℕ} (hi : 0 < i) (hk : 1 < k)
    (h : Y < (n/i).sqrt / k) :
    i < i*k^2 ∧ i*k^2 ≤ n / (Y+1)^2 := by
  have hk' : 0 < k := by omega
  rw [root_table hi hk'] at h
  constructor
  · exact lt_mul_of_one_lt_right hi (one_lt_pow₀ hk (by decide))
  · rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    have hh := Nat.le_sqrt.mp (show Y+1 ≤ (n/(i*k^2)).sqrt from h)
    rw [← sq, Nat.le_div_iff_mul_le (by positivity)] at hh
    exact hh

end Astra289113

namespace Astra289113
open Finset

def scale (n : ℕ) := Nat.nthRoot 15 n + 1
def cutoff (n : ℕ) := min n.sqrt (scale n ^ 6)
def tailSize (n : ℕ) := n / (cutoff n + 1)^2

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.succ_pos _
theorem scale_bound (n : ℕ) : n ≤ scale n ^ 15 :=
  (Nat.lt_pow_nthRoot_add_one (by decide : 15 ≠ 0) n).le

theorem dyadic_sum (f : ℕ → ℕ) {Z Y k : ℕ} (hy : Y < 2^k)
    (h : ∀ d ∈ Ioc 0 Y, d * f d ≤ Z) :
    ∑ d ∈ Ioc 0 Y, f d ≤ k * Z := by
  induction k generalizing Y with
  | zero =>
    have he : Y = 0 := by simpa using hy
    simp [he]
  | succ k ih =>
    rw [pow_succ] at hy
    rw [← sum_Ioc_consecutive f (Nat.zero_le (Y/2)) (Nat.div_le_self Y 2), Nat.succ_mul]
    refine Nat.add_le_add (ih (by omega) (fun d hd => h d ?_)) ?_
    · simp only [mem_Ioc] at hd ⊢; omega
    have hu : ∀ d ∈ Ioc (Y/2) Y, f d ≤ Z / (Y/2+1) := by
      intro d hd
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hd
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
      exact (Nat.mul_le_mul_right _ hl).trans (h d (mem_Ioc.mpr ⟨by omega,hr⟩))
    refine (sum_le_sum hu).trans ?_
    rw [sum_const, Nat.card_Ioc, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (show Y-Y/2 ≤ Y/2+1 by omega)).trans (Nat.mul_div_le _ _)

theorem divisor_cost (n : ℕ) :
    (∑ d ∈ Ioc 0 (cutoff n), Nat.nthRoot 3 (n/d^2)) ≤
      ((cutoff n).log2+1) * scale n ^ 7 := by
  refine dyadic_sum _ Nat.lt_log2_self ?_
  intro d hd
  have hd' := (mem_Ioc.mp hd).2.trans (min_le_right _ _)
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  have hr : Nat.nthRoot 3 (n/d^2)^3 ≤ n/d^2 := Nat.pow_nthRoot_le (.inl (by decide))
  calc
    _ = d * (Nat.nthRoot 3 (n/d^2)^3 * d^2) := by ring
    _ ≤ scale n ^ 6 * scale n ^ 15 := Nat.mul_le_mul hd'
      (((Nat.mul_le_mul_right _ hr).trans (Nat.div_mul_le_self _ _)).trans (scale_bound n))
    _ = _ := by ring

theorem tail_bound (n : ℕ) : tailSize n ≤ scale n ^ 3 := by
  unfold tailSize cutoff
  rcases le_total n.sqrt (scale n ^ 6) with h | h
  · rw [min_eq_left h, sq, Nat.div_eq_of_lt (Nat.lt_succ_sqrt n)]
    omega
  rw [min_eq_right h]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have hp := scale_pos n
  calc
    n ≤ scale n ^ 15 := scale_bound n
    _ = scale n ^ 3 * (scale n ^ 6)^2 := by ring
    _ < (scale n ^ 3 + 1) * (scale n ^ 6 + 1)^2 := by gcongr <;> omega

theorem root_cost (n i : ℕ) : (n/i).sqrt.sqrt ≤ scale n ^ 4 := by
  have h (a : ℕ) : a.sqrt^2 ≤ a := by rw [sq]; exact Nat.sqrt_le a
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = ((n/i).sqrt.sqrt^2)^2 := by ring
    _ ≤ (n/i).sqrt^2 := Nat.pow_le_pow_left (h _) _
    _ ≤ n/i := h _
    _ ≤ n := Nat.div_le_self _ _
    _ ≤ scale n ^ 15 := scale_bound n
    _ ≤ scale n ^ 16 := Nat.pow_le_pow_right (scale_pos n) (by decide)
    _ = _ := by ring

theorem tail_cost (n : ℕ) :
    (∑ i ∈ Ioc 0 (tailSize n), (n/i).sqrt.sqrt) ≤ scale n ^ 7 := by
  refine (sum_le_sum (fun i _ => root_cost n i)).trans ?_
  rw [sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul]
  exact (Nat.mul_le_mul_right (scale n ^ 4) (tail_bound n)).trans (by rw [← pow_add])

theorem scale_seven {n : ℕ} (hn : 1 ≤ n) :
    (scale n : ℝ)^7 ≤ 128 * (n:ℝ)^(7/15 : ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (Nat.nthRoot 15 n : ℝ) ≤ (n:ℝ)^(1/15 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 15 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact_mod_cast (Nat.pow_nthRoot_le (a := n) (n := 15) (.inl (by decide)))
  have h1 : (1:ℝ) ≤ (n:ℝ)^(1/15 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  have h2 : (scale n : ℝ) ≤ 2 * (n:ℝ)^(1/15 : ℝ) := by
    unfold scale
    push_cast
    linarith
  refine (pow_le_pow_left₀ (by positivity) h2 7).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

end Astra289113

namespace Astra289113
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- After pass d, every proper multiple of d has had its entry reduced by μ(d). -/
def sieve : ℕ → ℕ → ℤ
  | 0, n => if n = 1 then 1 else 0
  | k+1, n => sieve k n - if k+1 < n ∧ k+1 ∣ n then sieve k (k+1) else 0

def pending (k n : ℕ) := n.divisors.filter (fun d => k < d ∨ n = d)

theorem pending_done {k n : ℕ} (hn : 0 < n) (h : n ≤ k+1) :
    pending k n = {n} := by
  ext d
  simp only [pending,mem_filter,Nat.mem_divisors,mem_singleton]
  constructor
  · intro hd
    have := Nat.le_of_dvd hn hd.1.1
    omega
  · rintro rfl
    exact ⟨⟨dvd_rfl,hn.ne'⟩, Or.inr rfl⟩

theorem sieve_eq (k n : ℕ) (hn : 0 < n) :
    sieve k n = ∑ d ∈ pending k n, μ d := by
  induction k generalizing n with
  | zero =>
    have he : pending 0 n = n.divisors := by
      refine filter_true_of_mem ?_
      exact fun d hd => Or.inl (Nat.pos_of_mem_divisors hd)
    rw [he,mu_sum,sieve]
  | succ k ih =>
    have hv : sieve k (k+1) = μ (k+1) := by
      rw [ih _ (by omega), pending_done (by omega) le_rfl, sum_singleton]
    rw [sieve, hv, ih _ hn]
    split_ifs with h
    · have hm : k+1 ∈ pending k n := mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨h.2,hn.ne'⟩, Or.inl (by omega)⟩
      have he : pending (k+1) n = (pending k n).erase (k+1) := by
        ext d
        simp only [pending,mem_erase,mem_filter,Nat.mem_divisors]
        omega
      rw [he, ← sum_erase_add _ _ hm, add_sub_cancel_right]
    · have he : pending (k+1) n = pending k n := by
        ext d
        simp only [pending,mem_filter,Nat.mem_divisors]
        by_cases hd : d = k+1
        · subst d
          by_cases hdv : k+1 ∣ n
          · have := Nat.le_of_dvd hn hdv
            omega
          · simp [hdv]
        · omega
      rw [he, sub_zero]

theorem sieve_done {n Y : ℕ} (hn : n ∈ Ioc 0 Y) : sieve Y n = μ n := by
  obtain ⟨hp,hl⟩ := mem_Ioc.mp hn
  rw [sieve_eq _ _ hp, pending_done hp (by omega), sum_singleton]

theorem sieve_steps (Y : ℕ) :
    ∑ d ∈ Ioc 0 Y, Y / d ≤ (Y.log2+1)*Y :=
  dyadic_sum _ Nat.lt_log2_self (fun d _ => Nat.mul_div_le Y d)

def res4 (z : ℤ) : ℕ := (z%4).toNat

theorem res4_lt (z : ℤ) : res4 z < 4 := by unfold res4; omega

theorem res4_sub (u v : ℤ) :
    res4 (u-v) = (res4 u + 4 - res4 v) % 4 := by
  unfold res4
  omega

theorem res4_add (u v : ℤ) :
    res4 (u+v) = (res4 u + res4 v) % 4 := by
  unfold res4
  omega

theorem res4_mul (u v : ℤ) :
    res4 (u*v) = (res4 u * res4 v) % 4 := by
  have hu : (res4 u : ℤ) = u%4 := by unfold res4; omega
  have hv : (res4 v : ℤ) = v%4 := by unfold res4; omega
  have huv : (res4 (u*v) : ℤ) = (u*v)%4 := by unfold res4; omega
  apply (Nat.cast_injective (R := ℤ))
  rw [huv, Int.natCast_emod, Int.natCast_mul, hu, hv, Int.mul_emod u v]
  rfl

theorem res4_step (k n : ℕ) :
    res4 (sieve (k+1) n) =
      if k+1 < n ∧ k+1 ∣ n then
        (res4 (sieve k n) + 4 - res4 (sieve k (k+1))) % 4
      else res4 (sieve k n) := by
  rw [sieve]
  split_ifs
  · exact res4_sub _ _
  · rw [sub_zero]


theorem res4_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    res4 (∑ i ∈ s, f i) = (∑ i ∈ s, res4 (f i)) % 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [res4]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, res4_add, ih, Nat.add_mod_mod]

theorem res4_congr {u v : ℤ} (h : u ≡ v [ZMOD 4]) : res4 u = res4 v :=
  congrArg Int.toNat h

theorem sieve_small {k n : ℕ} (h : n ∈ Ioc 0 k) :
    res4 (sieve k n) = res4 (μ n) := by rw [sieve_done h]

theorem tau_diff (i : ℕ) (hi : 0 < i) : tau i = D i - D (i-1) := by
  rw [← pref_tau, ← pref_tau, pref, pref,
    ← sum_Ioc_consecutive _ (Nat.zero_le (i-1)) (Nat.sub_le _ _), add_sub_cancel_left]
  rw [show Ioc (i-1) i = {i} by ext; simp; omega,sum_singleton]

end Astra289113

namespace Astra289113.Ram
open OMA.S_mo_289113

abbrev Mem := ℕ → ℕ

inductive Act where
  | set (d v : ℕ)
  | calc (op : Op) (d i j : ℕ)
  | load (d i : ℕ)
  | store (i j : ℕ)

def Act.instr : Act → Instr
  | .set d v => .const d v
  | .calc op d i j => .calc op d i j
  | .load d i => .read d i
  | .store i j => .write i j

def Act.dst (s : Mem) : Act → ℕ
  | .set d _ | .calc _ d _ _ | .load d _ => d
  | .store i _ => s i

def Act.val (s : Mem) : Act → ℕ
  | .set _ v => v
  | .calc op _ i j => op.eval (s i) (s j)
  | .load _ i => s (s i)
  | .store _ j => s j

def Act.exec (a : Act) (m : ℕ) (s : Mem) : Mem :=
  Function.update s (a.dst s) (a.val s % m)

inductive Cmd where
  | skip
  | one (a : Act)
  | seq (u v : Cmd)
  | branch (r : ℕ) (yes no : Cmd)
  | loop (r : ℕ) (body : Cmd)

def Cmd.size : Cmd → ℕ
  | .skip => 0
  | .one _ => 1
  | .seq u v => u.size + v.size
  | .branch _ u v => 1 + u.size + 1 + v.size
  | .loop _ u => 1 + u.size + 1

def Cmd.emit : Cmd → ℕ → List Instr
  | .skip, _ => []
  | .one a, _ => [a.instr]
  | .seq u v, p => u.emit p ++ v.emit (p + u.size)
  | .branch r u v, p =>
    .jumpZero r (p + 1 + u.size + 1) ::
      (u.emit (p + 1) ++ (.jump (p + 1 + u.size + 1 + v.size) ::
        v.emit (p + 1 + u.size + 1)))
  | .loop r u, p =>
    .jumpZero r (p + 1 + u.size + 1) :: (u.emit (p + 1) ++ [.jump p])

theorem Cmd.length_emit (u : Cmd) (p : ℕ) : (u.emit p).length = u.size := by
  induction u generalizing p <;> simp [emit, size, *] <;> omega

def Cmd.code (u : Cmd) : Array Instr := (u.emit 0 ++ [Instr.halt]).toArray

inductive Run (m : ℕ) : Cmd → Mem → Mem → ℕ → Prop where
  | skip : Run m .skip s s 0
  | one : Run m (.one a) s (a.exec m s) 1
  | seq : Run m u s t i → Run m v t w j → Run m (.seq u v) s w (j + i)
  | yes : s r ≠ 0 → Run m u s t i → Run m (.branch r u v) s t (1 + (i + 1))
  | no : s r = 0 → Run m v s t j → Run m (.branch r u v) s t (j + 1)
  | stop : s r = 0 → Run m (.loop r u) s s 1
  | next : s r ≠ 0 → Run m u s t i → Run m (.loop r u) t w j →
      Run m (.loop r u) s w (j + (1 + (i + 1)))

def At (c : Array Instr) (p : ℕ) (l : List Instr) : Prop :=
  ∀ i v, l[i]? = some v → (c)[p + i]? = some v

variable {c : Array Instr} {p m : ℕ} {l k : List Instr} {a : Instr}

theorem At.head (h : At c p (a :: l)) : (c)[p]? = some a := h 0 a rfl

theorem At.tail (h : At c p (a :: l)) : At c (p + 1) l := by
  intro i v hv
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i+1) v hv

theorem At.left (h : At c p (l ++ k)) : At c p l := by
  intro i v hv
  exact h i v ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose).trans hv)

theorem At.right (h : At c p (l ++ k)) : At c (p + l.length) k := by
  intro i v hv
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact hv

theorem Run.correct {u : Cmd} {s t : Mem} {i : ℕ} (h : Run m u s t i)
    (hc : At c p (u.emit p)) :
    (step c m)^[i] ⟨p,s,false⟩ = ⟨p + u.size,t,false⟩ := by
  induction h generalizing p with
  | skip => rfl
  | @one a s =>
    rw [Cmd.emit] at hc
    have he := hc.head
    cases a <;> simp [step, Act.exec, Act.dst, Act.val, Cmd.size,
      Act.instr] at he ⊢ <;> rw [he]
  | @seq u s t i v w j _ _ ih ig =>
    rw [Cmd.emit] at hc
    have hr := hc.right
    rw [Cmd.length_emit] at hr
    rw [Function.iterate_add_apply, ih hc.left, ig hr, Cmd.size, Nat.add_assoc]
  | @yes s u t i r v hne _ ih =>
    rw [Cmd.emit] at hc
    have hj := hc.tail.right
    rw [Cmd.length_emit] at hj
    have hz : step c m ⟨p,s,false⟩ = ⟨p+1,s,false⟩ := by simp [step,hc.head,hne]
    rw [Function.iterate_add_apply, Function.iterate_succ_apply _ i, hz, ih hc.tail.left]
    simp only [Function.iterate_one, step, Bool.false_eq_true, if_false, hj.head, Cmd.size]
    simp [Nat.add_assoc]
  | @no s v t j r u he _ ih =>
    rw [Cmd.emit] at hc
    have hj := hc.tail.right
    rw [Cmd.length_emit] at hj
    have hz : step c m ⟨p,s,false⟩ = ⟨p+1+u.size+1,s,false⟩ := by simp [step,hc.head,he]
    rw [Function.iterate_succ_apply, hz, ih hj.tail]
    simp [Cmd.size,Nat.add_assoc]
  | stop he =>
    rw [Cmd.emit] at hc
    simp [step, hc.head, he, Cmd.size, Nat.add_assoc]
  | @next s u t i r w j hne _ _ ih ig =>
    have hl := hc
    rw [Cmd.emit] at hc
    have hj := hc.tail.right
    rw [Cmd.length_emit] at hj
    have hz : step c m ⟨p,s,false⟩ = ⟨p+1,s,false⟩ := by simp [step,hc.head,hne]
    have hb : step c m ⟨p+1+u.size,t,false⟩ = ⟨p,t,false⟩ := by simp [step,hj.head]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_succ_apply _ i,
      hz, ih hc.tail.left, Function.iterate_one, hb, ig hl]

theorem Run.halt {u : Cmd} {s t : Mem} {i T : ℕ} (h : Run m u s t i) (ht : i < T) :
    (step u.code m)^[T] ⟨0,s,false⟩ = ⟨u.size,t,true⟩ := by
  have hc : At u.code 0 (u.emit 0 ++ [Instr.halt]) := by
    intro j v hv
    simpa [Cmd.code] using hv
  have hj := hc.right
  rw [Cmd.length_emit, Nat.zero_add] at hj
  have hdone : step u.code m ⟨u.size,t,true⟩ = ⟨u.size,t,true⟩ := by simp [step]
  rw [show T = (T - (i+1)) + (1+i) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, h.correct hc.left, Nat.zero_add, Function.iterate_one,
    show step u.code m ⟨u.size,t,false⟩ = ⟨u.size,t,true⟩ by simp [step,hj.head],
    Function.iterate_fixed hdone]

theorem modulus_bound (X w : ℕ) :
    (2 * X + 1) ^ w ≤ 2 ^ (w * (Nat.log2 (2 * X + 1) + 1)) := by
  rw [Nat.mul_comm w, Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_log2_self.le w

end Astra289113.Ram

namespace Astra289113.Ram
open OMA.S_mo_289113

def block : List Act → Cmd
  | [] => .skip
  | a :: l => .seq (.one a) (block l)

def eval (m : ℕ) : List Act → Mem → Mem
  | [], s => s
  | a :: l, s => eval m l (a.exec m s)

theorem run_block (l : List Act) (m : ℕ) (s : Mem) :
    Run m (block l) s (eval m l s) l.length := by
  induction l generalizing s with
  | nil => exact .skip
  | cons a l ih => exact .seq .one (ih _)

theorem checked {a : Act} {m : ℕ} {s : Mem} (h : a.val s < m) :
    Run m (.one a) s (Function.update s (a.dst s) (a.val s)) 1 := by
  simpa only [Act.exec, Nat.mod_eq_of_lt h] using (Run.one (a := a) (m := m) (s := s))

def Bounded (m : ℕ) (u : Cmd) (s : Mem) (Q : Mem → Prop) (T : ℕ) : Prop :=
  ∃ t i, Run m u s t i ∧ Q t ∧ i ≤ T

variable {m i j r : ℕ} {s : Mem} {u v : Cmd} {P Q : Mem → Prop}

theorem Bounded.weaken (h : Bounded m u s P i)
    (hp : ∀ t, P t → Q t) (ht : i ≤ j) : Bounded m u s Q j := by
  obtain ⟨t,k,hr,he,hk⟩ := h
  exact ⟨t,k,hr,hp _ he,hk.trans ht⟩

theorem Bounded.seq (h : Bounded m u s P i)
    (hv : ∀ t, P t → Bounded m v t Q j) : Bounded m (.seq u v) s Q (i+j) := by
  obtain ⟨t,k,hr,he,hk⟩ := h
  obtain ⟨w,l,hs,hf,hl⟩ := hv _ he
  exact ⟨w,_,.seq hr hs,hf,by omega⟩

theorem Bounded.branch (hy : s r ≠ 0 → Bounded m u s Q i)
    (hn : s r = 0 → Bounded m v s Q i) :
    Bounded m (.branch r u v) s Q (i+2) := by
  by_cases hz : s r = 0
  · obtain ⟨t,k,hk,he,ht⟩ := hn hz
    exact ⟨t,_,.no hz hk,he,by omega⟩
  · obtain ⟨t,k,hk,he,ht⟩ := hy hz
    exact ⟨t,_,.yes hz hk,he,by omega⟩

theorem Bounded.loop (I : ℕ → Mem → Prop) (hs : I i s)
    (hz : ∀ k t, I k t → t r = 0 → Q t)
    (hstep : ∀ k t, I k t → t r ≠ 0 → 0 < k ∧
      Bounded m u t (I (k-1)) j) :
    Bounded m (.loop r u) s Q (i*(j+2)+1) := by
  induction i generalizing s with
  | zero =>
    have he : s r = 0 := by by_contra h; exact (Nat.lt_irrefl 0) (hstep _ _ hs h).1
    exact ⟨s,_,.stop he,hz _ _ hs he,by omega⟩
  | succ i ih =>
    by_cases he : s r = 0
    · exact ⟨s,_,.stop he,hz _ _ hs he,by omega⟩
    obtain ⟨t,l,hl,ht,hlj⟩ := (hstep _ _ hs he).2
    obtain ⟨w,k,hk,hw,hki⟩ := ih ht
    exact ⟨w,_,.next he hl hk, hw, by rw [Nat.succ_mul]; omega⟩

def Unchanged (lo hi : ℕ) (s t : Mem) : Prop :=
  ∀ k, k < lo ∨ hi ≤ k → t k = s k

theorem Unchanged.trans {lo hi : ℕ} {t w : Mem}
    (h : Unchanged lo hi s t) (g : Unchanged lo hi t w) : Unchanged lo hi s w :=
  fun k hk => (g k hk).trans (h k hk)

theorem unchanged_block {lo hi : ℕ} {l : List Act}
    (h : ∀ a ∈ l, ∀ t, lo ≤ a.dst t ∧ a.dst t < hi) :
    Unchanged lo hi s (eval m l s) := by
  induction l generalizing s with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    have ha := h a (by simp) s
    refine Unchanged.trans (t := a.exec m s) ?_ (ih fun b hb => h b (by simp [hb]))
    intro k hk
    exact Function.update_of_ne (by omega : k ≠ a.dst s) _ _

theorem Bounded.output {X a b T v : ℕ}
    (h : Bounded m u (input X a b).mem (fun t => t 0 = v) i) (ht : i < T) :
    let out := (step u.code m)^[T] (input X a b)
    out.halted = true ∧ out.mem 0 = v := by
  obtain ⟨t,k,hr,hv,hk⟩ := h
  have he : input X a b = ⟨0,(input X a b).mem,false⟩ := rfl
  dsimp only
  rw [he, hr.halt (hk.trans_lt ht)]
  exact ⟨rfl,hv⟩

end Astra289113.Ram

namespace Astra289113
open Finset

def floors (n a b d : ℕ) : ℕ := ∑ i ∈ range n, (a*i+b)/d

theorem strip_quotients {n a b d : ℕ} (hd : 0 < d) :
    floors n a b d = n*(n-1)/2*(a/d) + n*(b/d) + floors n (a%d) (b%d) d := by
  have h (i : ℕ) : (a*i+b)/d = i*(a/d) + b/d + (a%d*i+b%d)/d := by
    have e : a*i+b = (a%d*i+b%d) + d*(i*(a/d)+b/d) := by
      nlinarith [congrArg (· * i) (Nat.mod_add_div a d), Nat.mod_add_div b d]
    rw [e, Nat.add_mul_div_left _ _ hd, add_comm]
  unfold floors
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_range_id, sum_const,
    card_range, smul_eq_mul]

theorem count_below {n v d : ℕ} (hd : 0 < d) (h : v / d ≤ n) :
    (∑ i ∈ range n, if (i+1)*d ≤ v then 1 else 0) = v / d := by
  have he : (range n).filter (fun i => (i+1)*d ≤ v) = range (v/d) := by
    ext i
    simp only [mem_filter, mem_range, ← Nat.le_div_iff_mul_le hd]
    omega
  rw [← sum_filter, he]
  simp

theorem reciprocal {n a b d : ℕ} (hd : 0 < d) (hb : b < d) :
    floors n a b d = floors ((a*n+b)/d) d ((a*n+b)%d) a := by
  by_cases ha : a = 0
  · simp [ha, floors, Nat.div_eq_of_lt hb]
  let q := (a*n+b)/d
  let r := (a*n+b)%d
  have he : d*q+r = a*n+b := Nat.div_add_mod _ _
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  unfold floors
  rw [← sum_range_reflect (fun i => (a*i+b)/d)]
  trans ∑ i ∈ range n, ∑ j ∈ range q, if (i+1)*a ≤ d*j+r then 1 else 0
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have bound : (a*(n-1-i)+b)/d ≤ q :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) b)
    rw [← count_below hd bound, ← sum_range_reflect
      (fun j => if (j+1)*d ≤ a*(n-1-i)+b then (1 : ℕ) else 0)]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have ei : a*(n-1-i)+(i+1)*a = a*n := by
      rw [mul_comm (i+1), ← mul_add]; congr 1; omega
    have ej : (q-1-j+1)*d + d*j = d*q := by
      rw [mul_comm _ d, ← mul_add]; congr 1; omega
    split_ifs <;> omega
  · rw [sum_comm]
    refine sum_congr rfl fun j hj => count_below ha' ?_
    have hj' := mem_range.mp hj
    have hh := Nat.mul_le_mul_left d (show j + 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ha', Nat.succ_mul, mul_comm n]
    omega

theorem floors_step {n a b d : ℕ} (hd : 0 < d) :
    floors n a b d = n*(n-1)/2*(a/d) + n*(b/d) +
      floors ((a%d*n+b%d)/d) d ((a%d*n+b%d)%d) (a%d) := by
  rw [strip_quotients hd, reciprocal hd (Nat.mod_lt b hd)]

theorem next_length {n a b d : ℕ} (hd : 0 < d) :
    (a%d*n+b%d)/d ≤ n := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, mul_comm n]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n (Nat.mod_lt a hd).le)
    (Nat.mod_lt b hd)

theorem rem_twice {d r : ℕ} (hr : r ≠ 0) (h : r < d) : 2 * (d % r) < d := by
  have h1 := Nat.mod_lt d (Nat.pos_of_ne_zero hr)
  have h2 := Nat.div_add_mod d r
  have h3 := Nat.mul_le_mul_left r ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mpr
    (show 1 * r ≤ d by omega))
  omega

theorem floors_bound {n a b d B : ℕ} (hn : n ≤ B) (ha : a ≤ B) (hb : b ≤ B) :
    floors n a b d ≤ B * (B*B+B) := by
  refine le_trans (sum_le_sum (g := fun _ => B*B+B) fun i hi => ?_) ?_
  · exact (Nat.div_le_self _ _).trans (Nat.add_le_add
      (Nat.mul_le_mul ha ((mem_range.mp hi).le.trans hn)) hb)
  · rw [sum_const, card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn

def euclidFuel : ℕ → ℕ → ℕ → Prop
  | 0,d,_ => d = 0
  | k+1,d,a => d = 0 ∨ euclidFuel k (a%d) d

theorem euclid_bound {n d : ℕ} (a : ℕ) (h : d < 2 ^ n) :
    euclidFuel (2*n) d a := by
  induction n generalizing d a with
  | zero => simp [euclidFuel] at *; omega
  | succ n ih =>
    rw [Nat.mul_succ, euclidFuel, euclidFuel]
    by_cases hd : d = 0
    · exact Or.inl hd
    by_cases hr : a%d = 0
    · exact Or.inr (Or.inl hr)
    refine Or.inr (Or.inr (ih _ ?_))
    have hh := rem_twice hr (Nat.mod_lt a (Nat.pos_of_ne_zero hd))
    rw [pow_succ] at h
    omega

theorem euclid_log (d a : ℕ) : euclidFuel (2*(d.log2 + 1)) d a :=
  euclid_bound a Nat.lt_log2_self

theorem floors_zero (n a b : ℕ) : floors n a b 0 = 0 := by simp [floors]

end Astra289113

namespace Astra289113.Ram
open OMA.S_mo_289113

/-- Registers 0 through 4 hold length, slope, offset, denominator and accumulator.
Registers 5 through 8 are local temporaries. -/
def charge : List Act :=
  [.calc .sub 7 0 5, .calc .mul 7 0 7, .calc .div 7 7 6,
   .calc .div 8 1 3, .calc .mul 7 7 8, .calc .add 4 4 7,
   .calc .div 8 2 3, .calc .mul 7 0 8, .calc .add 4 4 7]

def exchange : List Act :=
  [.calc .rem 1 1 3, .calc .rem 2 2 3, .calc .mul 7 1 0, .calc .add 7 7 2,
   .calc .div 0 7 3, .calc .rem 2 7 3, .calc .div 8 3 5,
   .calc .div 3 1 5, .calc .div 1 8 5]

def floorProg : Cmd :=
  .seq (block [.set 4 0, .set 5 1, .set 6 2])
    (.loop 3 (.seq (block charge) (block exchange)))

structure Data (s : Mem) (n a b d z : ℕ) : Prop where
  len : s 0 = n
  slope : s 1 = a
  offset : s 2 = b
  denom : s 3 = d
  acc : s 4 = z
  one : s 5 = 1
  two : s 6 = 2

variable {s : Mem} {n a b d z m B : ℕ}

set_option maxHeartbeats 800000 in
theorem charge_data (h : Data s n a b d z) (hn : n ≤ B) (ha : a ≤ B)
    (hb : b ≤ B) (hd : 0 < d) (hm : B*B+B < m) (hz : z + floors n a b d < m) :
    Data (eval m charge s) n a b d (z + n*(n-1)/2*(a/d) + n*(b/d)) := by
  have e1 := Nat.mod_eq_of_lt (show n-1 < m by omega)
  have h2 := Nat.mul_le_mul hn (show n-1 ≤ B by omega)
  have e2 := Nat.mod_eq_of_lt (show n*(n-1) < m by omega)
  have e3 := Nat.mod_eq_of_lt (show n*(n-1)/2 < m by omega)
  have e4 := Nat.mod_eq_of_lt ((Nat.div_le_self a d).trans_lt (show a < m by omega))
  have e5 := Nat.mod_eq_of_lt ((Nat.div_le_self b d).trans_lt (show b < m by omega))
  rw [strip_quotients hd] at hz
  have e6 := Nat.mod_eq_of_lt (show n*(n-1)/2*(a/d) < m by omega)
  have e7 := Nat.mod_eq_of_lt (show z + n*(n-1)/2*(a/d) < m by omega)
  have e8 := Nat.mod_eq_of_lt (show n*(b/d) < m by omega)
  have e9 := Nat.mod_eq_of_lt (show z + n*(n-1)/2*(a/d) + n*(b/d) < m by omega)
  constructor <;> simp [charge, eval, Act.exec, Act.dst, Act.val, Op.eval,
    h.len,h.slope,h.offset,h.denom,h.acc,h.one,h.two,
    e1,e2,e3,e4,e5,e6,e7,e8,e9]

set_option maxHeartbeats 800000 in
theorem exchange_data (h : Data s n a b d z) (hn : n ≤ B) (hd : d ≤ B)
    (hdp : 0 < d) (hm : B*B+B < m) :
    Data (eval m exchange s) ((a%d*n+b%d)/d) d ((a%d*n+b%d)%d) (a%d) z := by
  have h1 := Nat.mod_lt a hdp
  have h2 := Nat.mod_lt b hdp
  have h3 := Nat.mul_le_mul (h1.le.trans hd) hn
  have h4 := next_length (a := a) (b := b) (n := n) hdp
  have e1 := Nat.mod_eq_of_lt (show a%d < m by omega)
  have e2 := Nat.mod_eq_of_lt (show b%d < m by omega)
  have e3 := Nat.mod_eq_of_lt (show a%d*n < m by omega)
  have e4 := Nat.mod_eq_of_lt (show a%d*n+b%d < m by omega)
  have e5 := Nat.mod_eq_of_lt (show (a%d*n+b%d)/d < m by omega)
  have e6 := Nat.mod_eq_of_lt ((Nat.mod_lt (a%d*n+b) hdp).trans (show d < m by omega))
  have e7 := Nat.mod_eq_of_lt (show d < m by omega)
  constructor <;> simp [exchange, eval, Act.exec, Act.dst, Act.val, Op.eval,
    h.len,h.slope,h.offset,h.denom,h.acc,h.one,h.two,
    e1,e2,e3,e4,e5,e6,e7]

theorem floor_loop {k : ℕ} (fuel : euclidFuel k d a) (h : Data s n a b d z)
    (hn : n ≤ B) (ha : a ≤ B) (hb : b ≤ B) (hd : d ≤ B)
    (hm : B*B+B < m) (hz : z + floors n a b d < m) :
    Bounded m (.loop 3 (.seq (block charge) (block exchange))) s
      (fun t => t 4 = z + floors n a b d ∧ Unchanged 0 9 s t) (k*20+1) := by
  induction k generalizing s n a b d z with
  | zero =>
    change d = 0 at fuel
    subst d
    exact ⟨s,_,.stop h.denom,⟨by simp [floors_zero,h.acc],fun _ _ => rfl⟩,by decide⟩
  | succ k ih =>
    by_cases hdp : d = 0
    · subst d
      exact ⟨s,_,.stop h.denom,⟨by simp [floors_zero,h.acc],fun _ _ => rfl⟩,by omega⟩
    have dp := Nat.pos_of_ne_zero hdp
    have hc := charge_data h hn ha hb dp hm hz
    have he := exchange_data hc hn hd dp hm
    have heq : z + floors n a b d = z + n*(n-1)/2*(a/d) + n*(b/d) +
        floors ((a%d*n+b%d)/d) d ((a%d*n+b%d)%d) (a%d) := by
      rw [floors_step dp]
      omega
    rw [heq] at hz ⊢
    rw [euclidFuel] at fuel
    obtain ⟨t,i,hr,⟨ht,hu⟩,hi⟩ := ih (fuel.resolve_left hdp) he
      ((next_length dp).trans hn) hd ((Nat.mod_lt _ dp).le.trans hd)
      ((Nat.mod_lt _ dp).le.trans hd) hz
    refine ⟨t,_,.next (h.denom ▸ hdp) (.seq (run_block charge _ _)
      (run_block exchange _ _)) hr, ⟨ht, ?_⟩, ?_⟩
    · refine Unchanged.trans ?_ hu
      refine Unchanged.trans (unchanged_block (l := charge) ?_)
        (unchanged_block (l := exchange) ?_)
      · simp [charge,Act.dst]
      · simp [exchange,Act.dst]
    · change i + (1 + ((9 + 9) + 1)) ≤ _
      omega

theorem floor_correct (hn : s 0 ≤ B) (ha : s 1 ≤ B) (hb : s 2 ≤ B) (hd : s 3 ≤ B)
    (hm : (B+1)*(B*B+B)+2 < m) :
    Bounded m floorProg s
      (fun t => t 4 = floors (s 0) (s 1) (s 2) (s 3) ∧ Unchanged 0 9 s t)
      (40*((s 3).log2 + 1) + 4) := by
  rw [Nat.succ_mul] at hm
  let init : List Act := [.set 4 0, .set 5 1, .set 6 2]
  have h0 : Data (eval m init s) (s 0) (s 1) (s 2) (s 3) 0 := by
    constructor <;> simp [init,eval,Act.exec,Act.dst,Act.val,
      Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hz : 0 + floors (s 0) (s 1) (s 2) (s 3) < m := by
    have := floors_bound (d := s 3) hn ha hb
    omega
  obtain ⟨t,i,hr,⟨he,hu⟩,hi⟩ :=
    floor_loop (euclid_log _ _) h0 hn ha hb hd (by omega) hz
  refine ⟨t,_,.seq (run_block init _ _) hr,⟨by simpa using he,?_⟩,?_⟩
  · refine Unchanged.trans (unchanged_block ?_) hu
    simp [init,Act.dst]
  · change i + 3 ≤ _
    omega

end Astra289113.Ram

namespace Astra289113.Ram

/-- Binary search with an inclusive upper bound in register 0. The comparison
returns zero in register 17 when the candidate in register 16 is feasible. -/
def midpoint : List Act :=
  [.calc .add 16 11 12, .calc .add 16 16 13, .calc .div 16 16 14]

def chooseSide : Cmd :=
  .branch 17 (block [.calc .sub 12 16 13]) (block [.calc .div 11 16 13])

def searchBody (probe : Cmd) : Cmd :=
  .seq (block midpoint) (.seq probe (.seq chooseSide (block [.calc .sub 15 12 11])))

def search (probe : Cmd) : Cmd :=
  .seq (block [.set 11 0, .set 13 1, .set 14 2, .calc .div 12 0 13, .calc .div 15 0 13])
    (.loop 15 (searchBody probe))

structure Window (s : Mem) (lo hi : ℕ) : Prop where
  left : s 11 = lo
  right : s 12 = hi
  one : s 13 = 1
  two : s 14 = 2

def ProbeSpec (m : ℕ) (p : Cmd) (s : Mem) (v T : ℕ) : Prop :=
  ∀ t, Unchanged 11 21 s t → t 13 = 1 → t 16 ≤ s 0 →
    Bounded m p t (fun w => Unchanged 17 21 t w ∧ (w 17 = 0 ↔ t 16 ≤ v)) T

variable {m lo hi v T : ℕ} {s t : Mem} {p : Cmd}

theorem up_mid (hl : lo < hi) :
    lo < (lo+hi+1)/2 ∧ (lo+hi+1)/2 ≤ hi := by omega

theorem mid_spec (h : Window t lo hi) (hl : lo < hi) (hm : 2*hi+2 < m) :
    Window (eval m midpoint t) lo hi ∧ (eval m midpoint t) 16 = (lo+hi+1)/2 ∧
      Unchanged 11 21 t (eval m midpoint t) := by
  refine ⟨?_,?_,unchanged_block (by simp [midpoint,Act.dst])⟩
  · constructor <;> simp [eval,midpoint,Act.exec,Act.dst,h.left,h.right,h.one,h.two]
  · simp [eval,midpoint,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,h.left,h.right,
      h.one,h.two,Nat.mod_eq_of_lt (show lo+hi < m by omega),
      Nat.mod_eq_of_lt (show lo+hi+1 < m by omega),
      Nat.mod_eq_of_lt (show (lo+hi+1)/2 < m by omega)]

def invariant (s : Mem) (v k : ℕ) (t : Mem) : Prop :=
  ∃ l r, Window t l r ∧ t 15 = r-l ∧ l ≤ v ∧ v ≤ r ∧ r ≤ s 0 ∧
    r-l < 2^k ∧ Unchanged 11 21 s t

theorem update_window {k : ℕ} (hw : Window t lo hi)
    (hg : lo < hi) (hl : lo ≤ v) (hr : v ≤ hi) (hb : hi ≤ s 0)
    (hf : hi-lo < 2^(k+1)) (hu : Unchanged 11 21 s t)
    (hc : t 16 = (lo+hi+1)/2) (hd : t 17 = 0 ↔ t 16 ≤ v) (hm : 2*s 0+2 < m) :
    Bounded m (.seq chooseSide (block [.calc .sub 15 12 11])) t (invariant s v k) 4 := by
  rw [pow_succ] at hf
  obtain ⟨h1,h2⟩ := up_mid hg
  by_cases hz : t 17 = 0
  · let l : List Act := [.calc .div 11 16 13]
    let r : List Act := [.calc .sub 15 12 11]
    refine ⟨_,_,.seq (.no hz (run_block l m t)) (run_block r _ _),
      ⟨t 16,hi,?_,?_,by omega,by omega,hb,by omega,
        hu.trans ((unchanged_block (l := l) ?_).trans (unchanged_block (l := r) ?_))⟩,
        by decide⟩
    · constructor <;> simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        hw.one,hw.right,hw.two,Nat.mod_eq_of_lt (show t 16 < m by omega)]
    · simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,hw.one,hw.right,
        Nat.mod_eq_of_lt (show t 16 < m by omega),Nat.mod_eq_of_lt (show hi-t 16 < m by omega)]
    · simp [l,Act.dst]
    · simp [r,Act.dst]
  · let l : List Act := [.calc .sub 12 16 13]
    let r : List Act := [.calc .sub 15 12 11]
    refine ⟨_,_,.seq (.yes hz (run_block l m t)) (run_block r _ _),
      ⟨lo,t 16-1,?_,?_,hl,by omega,by omega,by omega,
        hu.trans ((unchanged_block (l := l) ?_).trans (unchanged_block (l := r) ?_))⟩,
        by decide⟩
    · constructor <;> simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        hw.one,hw.left,hw.two,Nat.mod_eq_of_lt (show t 16-1 < m by omega)]
    · simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,hw.one,hw.left,
        Nat.mod_eq_of_lt (show t 16-1 < m by omega),Nat.mod_eq_of_lt (show t 16-1-lo < m by omega)]
    · simp [l,Act.dst]
    · simp [r,Act.dst]

theorem search_correct (h : ProbeSpec m p s v T) (hv : v ≤ s 0) (hm : 2*s 0+2 < m) :
    Bounded m (search p) s (fun t => t 11 = v ∧ Unchanged 11 21 s t)
      (5 + (((s 0).log2+1) * (3+(T+4)+2) + 1)) := by
  refine Bounded.seq (P := invariant s v ((s 0).log2+1)) ?_ ?_
  · let l : List Act := [.set 11 0, .set 13 1, .set 14 2,
      .calc .div 12 0 13, .calc .div 15 0 13]
    refine ⟨_,_,run_block l m s, ⟨0,s 0,?_,?_,Nat.zero_le _,hv,le_rfl,Nat.lt_log2_self,
      unchanged_block (by simp [l,Act.dst])⟩,le_rfl⟩
    · constructor <;> simp [l,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show 2 < m by omega),
        Nat.mod_eq_of_lt (show s 0 < m by omega)]
    · simp [l,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show s 0 < m by omega)]
  · intro t ht
    refine Bounded.loop (invariant s v) ht ?_ ?_
    · rintro k w ⟨l,r,hw,hg,hl,hr,_,_,hu⟩ hz
      exact ⟨hw.left.trans (by omega),hu⟩
    · rintro k w ⟨l,r,hw,hg,hl,hr,hb,hf,hu⟩ hz
      have hlt : l < r := by omega
      cases k with
      | zero => simp at hf; omega
      | succ k =>
        refine ⟨by omega, ?_⟩
        obtain ⟨hd,he,hg'⟩ := mid_spec (m := m) hw hlt (by omega)
        obtain ⟨u,i,hi,⟨hf',hp⟩,hit⟩ := h _ (hu.trans hg') hd.one
          (he.le.trans ((up_mid hlt).2.trans hb))
        have hd' : Window u l r :=
          ⟨(hf' 11 (by decide)).trans hd.left, (hf' 12 (by decide)).trans hd.right,
           (hf' 13 (by decide)).trans hd.one, (hf' 14 (by decide)).trans hd.two⟩
        have hu' : Unchanged 11 21 s u :=
          (hu.trans hg').trans (fun j hj => hf' j (by omega))
        have h16 := hf' 16 (by decide)
        rw [← h16] at hp
        obtain ⟨o,j,hj,ho,hjt⟩ := update_window hd' hlt hl hr hb hf hu' (h16.trans he) hp hm
        exact ⟨_,_,.seq (run_block midpoint _ _) (.seq hi hj),ho,by
          change j + i + 3 ≤ _
          omega⟩

end Astra289113.Ram

namespace Astra289113.Ram

def startPower : List Act :=
  [.set 17 1, .calc .div 18 1 13, .calc .add 19 0 13]

def mulCap : List Act :=
  [.calc .mul 17 17 16, .calc .sub 20 17 19, .calc .sub 17 17 20, .calc .sub 18 18 13]

def powerTest : Cmd :=
  .seq (block startPower) (.seq (.loop 18 (block mulCap)) (block [.calc .sub 17 17 0]))

theorem cap_mul (b u v : ℕ) : min b (min b u * v) = min b (u*v) := by
  rcases le_total u b with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  by_cases hv : v = 0
  · simp [hv]
  have hv' := Nat.pos_of_ne_zero hv
  rw [min_eq_left (Nat.le_mul_of_pos_right b hv'),
    min_eq_left (h.trans (Nat.le_mul_of_pos_right u hv'))]

variable {s : Mem} {k m x n a : ℕ}

theorem power_loop (hk : s 18 = k) (hx : s 16 = x) (hc : s 19 = n+1)
    (ha : s 17 = a) (ho : s 13 = 1) (ha' : a ≤ n+1) (hx' : x ≤ n)
    (hm : (n+1)^2 < m) (hkm : k < m) :
    Bounded m (.loop 18 (block mulCap)) s
      (fun t => t 17 = min (n+1) (a*x^k) ∧ Unchanged 17 21 s t) (6*k+1) := by
  induction k generalizing s a with
  | zero =>
    exact ⟨_,_,.stop hk,⟨by simpa [min_eq_right ha'] using ha,fun _ _ => rfl⟩,le_rfl⟩
  | succ k ih =>
    let t := eval m mulCap s
    have hu : Unchanged 17 21 s t := unchanged_block (by simp [mulCap,Act.dst])
    have hmul : a*x < m := by
      rw [sq] at hm
      exact (Nat.mul_le_mul ha' (by omega : x ≤ n+1)).trans_lt hm
    have e1 := Nat.mod_eq_of_lt hmul
    have e2 := Nat.mod_eq_of_lt (show a*x-(n+1) < m by omega)
    have e3 := Nat.mod_eq_of_lt (show a*x-(a*x-(n+1)) < m by omega)
    have he : t 17 = min (n+1) (a*x) := by
      simp [t,mulCap,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,hx,hc,ha,
        e1,e2,e3]
      omega
    have het : t 18 = k := by
      simp [t,mulCap,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,hk,ho,
        Nat.mod_eq_of_lt (show k < m by omega)]
    have hct : t 19 = n+1 := by simp [t,mulCap,eval,Act.exec,Act.dst,hc]
    obtain ⟨w,i,hr,⟨hw,hv⟩,hi⟩ := ih het ((hu 16 (by decide)).trans hx) hct he
      ((hu 13 (by decide)).trans ho) (min_le_left _ _) (by omega)
    rw [cap_mul, mul_assoc, ← pow_succ'] at hw
    exact ⟨_,_,.next (by omega : s 18 ≠ 0) (run_block mulCap m s) hr,
      ⟨hw,hu.trans hv⟩,by change i + (1 + (4+1)) ≤ _; omega⟩

theorem power_spec (hk : s 1 ≠ 0) (hkm : s 1 < m) (hm : (s 0 + 1)^2 < m) :
    ProbeSpec m powerTest s (Nat.nthRoot (s 1) (s 0)) (6*s 1+5) := by
  intro t hu ho hx
  have h0 := hu 0 (by decide)
  have h1 := hu 1 (by decide)
  let w := eval m startPower t
  have hw : Unchanged 17 21 t w := unchanged_block (by simp [startPower,Act.dst])
  have hm' : s 0+1 < m := by nlinarith
  have hc : w 19 = s 0 + 1 := by
    simp [w,startPower,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,
      h0,ho,Nat.mod_eq_of_lt hm']
  have hwk : w 18 = s 1 := by
    simp [w,startPower,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,
      h1,ho,Nat.mod_eq_of_lt hkm]
  have ha : w 17 = 1 := by
    simp [w,startPower,eval,Act.exec,Act.val,Act.dst,Nat.mod_eq_of_lt (show 1 < m by omega)]
  obtain ⟨z,i,hr,⟨hz,hv⟩,hi⟩ := power_loop hwk (hw 16 (by decide)) hc ha
    ((hw 13 (by decide)).trans ho) (by omega) hx hm hkm
  let l : List Act := [.calc .sub 17 17 0]
  refine ⟨_,_,.seq (run_block startPower m t) (.seq hr (run_block l m z)),
    ⟨hw.trans (hv.trans (unchanged_block (by simp [l,Act.dst]))),?_⟩,?_⟩
  · have hz0 := ((hw.trans hv) 0 (by decide)).trans h0
    have hmz : z 17 - z 0 < m := by omega
    rw [Nat.le_nthRoot_iff hk]
    simp only [l,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,Function.update_self,
      Nat.mod_eq_of_lt hmz]
    rw [hz, hz0, one_mul]
    omega
  · change 1+i+3 ≤ _
    omega

def rootProg := search powerTest

theorem root_correct (hk : s 1 ≠ 0) (hkm : s 1 < m) (hm : (s 0+2)^2 < m) :
    Bounded m rootProg s
      (fun t => t 11 = Nat.nthRoot (s 1) (s 0) ∧ Unchanged 11 21 s t)
      (5 + (((s 0).log2+1) * (3+(6*s 1+5+4)+2) + 1)) := by
  refine search_correct (power_spec hk hkm ((Nat.pow_le_pow_left (by omega) 2).trans_lt hm)) ?_ (by nlinarith)
  have h := Nat.pow_nthRoot_le (a := s 0) (.inl hk)
  exact (Nat.le_self_pow hk _).trans h

theorem sqrt_correct (hk : s 1 = 2) (hm : (s 0+2)^2 < m) :
    Bounded m rootProg s
      (fun t => t 11 = (s 0).sqrt ∧ Unchanged 11 21 s t)
      (26*((s 0).log2+1)+6) := by
  have hh : 2 < m := (show 2 < 2 ^ 2 by decide).trans_le ((Nat.pow_le_pow_left (by omega) 2).trans hm.le)
  have h := root_correct (s := s) (by omega) (by omega) hm
  have he : Nat.nthRoot 2 (s 0) = (s 0).sqrt := by
    apply eq_of_forall_le_iff
    intro i
    rw [Nat.le_nthRoot_iff (by decide),Nat.le_sqrt,sq]
  rw [hk,he] at h
  exact h.weaken (fun _ ht => ht) (by omega)

end Astra289113.Ram

namespace Astra289113
open Finset

def tangent (n x t : ℕ) := n * x * (x - t)

def line (n x e t : ℕ) := (tangent n x t + e) / x^3

theorem line_sum {n x e L : ℕ} (hl : L ≤ x) :
    ∑ t ∈ range L, line n x e t = floors L (n*x) (n*x*(x+1-L)+e) (x^3) := by
  rw [← sum_range_reflect (line n x e)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  unfold line tangent
  rw [show x - (L - 1 - i) = i + (x+1-L) by omega, mul_add, add_assoc]

theorem tangent_exact {x t : ℕ} (n : ℕ) (ht : t ≤ x) :
    tangent n x t * (x+t) + n*x*t^2 = n*x^3 := by
  have he : (x-t)*(x+t) + t^2 = x^2 := by
    nlinarith [congrArg (· * (x+t)) (Nat.sub_add_cancel ht)]
  unfold tangent
  rw [mul_assoc, ← mul_add, he]
  ring

theorem tangent_sandwich {n x L t : ℕ} (hx : 0 < x) (hl : L ≤ x) (ht : t < L) :
    line n x 0 t ≤ n / (x+t) ∧ n / (x+t) ≤ line n x (n*L^2) t := by
  have he := tangent_exact n (ht.le.trans hl)
  have hp : 0 < x+t := by omega
  have hq : 0 < x^3 := by positivity
  unfold line
  rw [Nat.add_zero, Nat.le_div_iff_mul_le hp, Nat.le_div_iff_mul_le hq]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hq
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (by omega)
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_right_comm, add_mul]
    refine (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans ?_
    rw [← he]
    apply Nat.add_le_add_left
    rw [mul_right_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.pow_le_pow_left ht.le 2)) (by omega)

theorem thin {n x L : ℕ} (hl : 0 < L) (hc : n * L^3 ≤ x^3) : n*L^2 ≤ x^3 := by
  rw [pow_succ L, ← mul_assoc] at hc
  exact (Nat.le_mul_of_pos_right _ hl).trans hc

theorem line_gap {n x L t : ℕ} (hx : 0 < x) (hl : 0 < L) (hc : n*L^3 ≤ x^3) :
    line n x (n*L^2) t ≤ line n x 0 t + 1 := by
  unfold line
  rw [Nat.add_zero, ← Nat.add_div_right _ (show 0 < x^3 by positivity)]
  exact Nat.div_le_div_right (Nat.add_le_add_left (thin hl hc) _)

def strip (n x L t : ℕ) : Prop := line n x 0 t < line n x (n*L^2) t

def height (n x t : ℕ) := line n x 0 t + 1

theorem strip_bounds {n x L t : ℕ} (hx : 0 < x) (hs : strip n x L t) :
    tangent n x t < height n x t * x^3 ∧
      height n x t * x^3 ≤ tangent n x t + n*L^2 := by
  have hq : 0 < x^3 := by positivity
  refine ⟨(Nat.div_lt_iff_lt_mul hq).mp ?_,(Nat.le_div_iff_mul_le hq).mp hs⟩
  simp [height,line]

theorem block_sum {n x L : ℕ} (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3) :
    ∑ t ∈ range L, n/(x+t) = floors L (n*x) (n*x*(x+1-L)+0) (x^3) +
      ((range L).filter fun t => line n x 0 t < line n x (n*L^2) t ∧
        height n x t * (x+t) ≤ n).card := by
  have hc' (p : ℕ → Prop) [DecidablePred p] :
      ((range L).filter p).card = ∑ i ∈ range L, if p i then 1 else 0 := by
    rw [← sum_filter]; simp
  rw [← line_sum hl, hc', ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  obtain ⟨h1,h2⟩ := tangent_sandwich (n := n) hx hl ht'
  have h3 := line_gap (t := t) hx (by omega : 0 < L) hc
  simp only [← Nat.le_div_iff_mul_le (by omega : 0 < x+t)]
  unfold height
  split_ifs <;> omega

theorem weighted_eq {d e A B u v : ℕ} (he : e*A ≤ d)
    (hb : B < u*d) (hu : u*d ≤ B+e*A) (hc : B < v*d) (hv : v*d ≤ B+e*A)
    : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have hm := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at hm
    omega
  · exact h
  · have hm := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at hm
    omega

theorem collinear {n x L i j k : ℕ} (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hij : i < j) (hjk : j < k) (hk : k < L)
    (si : strip n x L i) (sj : strip n x L j) (sk : strip n x L k) :
    (k-i)*height n x j = (k-j)*height n x i + (j-i)*height n x k := by
  obtain ⟨hi1,hi2⟩ := strip_bounds hx si
  obtain ⟨hj1,hj2⟩ := strip_bounds hx sj
  obtain ⟨hk1,hk2⟩ := strip_bounds hx sk
  have he : (k-i)*tangent n x j = (k-j)*tangent n x i + (j-i)*tangent n x k := by
    have ha : (k-i)*(x-j) = (k-j)*(x-i) + (j-i)*(x-k) := by
      zify [hij.le,hjk.le,hij.le.trans hjk.le,show i ≤ x by omega,
        show j ≤ x by omega,show k ≤ x by omega]
      ring
    unfold tangent
    linear_combination (n*x)*ha
  have hsum : (k-j)+(j-i) = k-i := by omega
  have hh : (k-i)*(n*L^2) ≤ x^3 := by
    calc
      _ ≤ L * (n*L^2) := Nat.mul_le_mul_right _ (by omega)
      _ = n*L^3 := by ring
      _ ≤ _ := hc
  refine weighted_eq hh (B := (k-i)*tangent n x j) ?_ ?_ ?_ ?_
  · rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hj1 (by omega)
  · rw [mul_assoc, ← mul_add]
    exact Nat.mul_le_mul_left _ hj2
  · rw [he, add_mul, mul_assoc, mul_assoc (j-i)]
    exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hi1 (by omega))
      (Nat.mul_lt_mul_of_pos_left hk1 (by omega))
  · rw [he, add_mul, mul_assoc, mul_assoc (j-i), ← hsum, add_mul, add_add_add_comm,
      ← mul_add, ← mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hi2) (Nat.mul_le_mul_left _ hk2)


theorem strip_count {n x L R : ℕ} (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hr : R ≤ L) :
    ((range R).filter fun t => line n x 0 t < line n x (n*L^2) t).card =
      floors R (n*x) (n*x*(x+1-R)+n*L^2) (x^3) -
      floors R (n*x) (n*x*(x+1-R)+0) (x^3) := by
  rw [← line_sum (hr.trans hl), ← line_sum (hr.trans hl)]
  have he : ∑ t ∈ range R, line n x (n*L^2) t =
      ∑ t ∈ range R, (line n x 0 t +
        if line n x 0 t < line n x (n*L^2) t then 1 else 0) := by
    apply sum_congr rfl
    intro t ht
    have hlt := (mem_range.mp ht).trans_le hr
    have h1 := line_gap (t := t) hx (by omega : 0 < L) hc
    obtain ⟨h2,h3⟩ := tangent_sandwich (n := n) hx hl hlt
    split_ifs <;> omega
  rw [he, sum_add_distrib, ← sum_filter, Nat.add_sub_cancel_left]
  simp

end Astra289113

namespace Astra289113
open Finset

def curve (n x i k t : ℕ) : ℤ :=
  ((x:ℤ) + t) * (((k:ℤ)-t) * height n x i + ((t:ℤ)-i) * height n x k)

theorem height_anti (n x : ℕ) {i k : ℕ} (h : i ≤ k) :
    height n x k ≤ height n x i := by
  unfold height line tangent
  gcongr

theorem slope_anti {n x i k : ℕ} (hik : i ≤ k) :
    Antitone fun t => curve n x i k (t+1) - curve n x i k t := by
  intro t u htu
  have h : (height n x k : ℤ) ≤ height n x i := by exact_mod_cast height_anti n x hik
  have hg : (t:ℤ) ≤ u := by exact_mod_cast htu
  unfold curve
  push_cast
  linear_combination 2 * mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hg)

theorem curve_eq {n x L i k t : ℕ} (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hit : i ≤ t) (htk : t ≤ k) (hk : k < L)
    (si : strip n x L i) (st : strip n x L t) (sk : strip n x L k) :
    curve n x i k t = (k-i : ℤ) * (height n x t * ((x:ℤ)+t)) := by
  rcases hit.eq_or_lt with h|h
  · subst t; unfold curve; ring
  rcases htk.eq_or_lt with h'|h'
  · subst t; unfold curve; ring
  have he := collinear hx hl hc h h' hk si st sk
  zify [hit,htk,hit.trans htk] at he
  unfold curve
  linear_combination -((x:ℤ)+t) * he

theorem curve_test {n x L i k t : ℕ} (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hik : i < k) (hit : i ≤ t) (htk : t ≤ k) (hk : k < L)
    (si : strip n x L i) (st : strip n x L t) (sk : strip n x L k) :
    n < height n x t * (x+t) ↔ ((k:ℤ)-i)*n < curve n x i k t := by
  rw [curve_eq hx hl hc hit htk hk si st sk,
    mul_lt_mul_iff_right₀ (by omega : (0:ℤ) < k-i)]
  exact_mod_cast Iff.rfl

def candidates (n x L r : ℕ) :=
  (range r).filter fun t => line n x 0 t < line n x (n*L^2) t

theorem candidate_mem {n x L r t : ℕ} :
    t ∈ candidates n x L r ↔ t < r ∧ strip n x L t := by
  simp [candidates,strip]

theorem correction_count {n x L i k a b : ℕ}
    (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hik : i < k) (hk : k < L) (si : strip n x L i) (sk : strip n x L k)
    (ends : ∀ t, t < L → strip n x L t → i ≤ t ∧ t ≤ k)
    (hab : a ≤ b) (hb : b ≤ L)
    (cuts : ∀ t, i ≤ t → t ≤ k → (((k:ℤ)-i)*n < curve n x i k t ↔ a ≤ t ∧ t < b)) :
    (∑ t ∈ range L, n/(x+t)) =
      floors L (n*x) (n*x*(x+1-L)+0) (x^3) +
      ((candidates n x L L).card - ((candidates n x L b).card -
        (candidates n x L a).card)) := by
  let good := (range L).filter fun t => line n x 0 t < line n x (n*L^2) t ∧
    height n x t * (x+t) ≤ n
  let bad := candidates n x L b \ candidates n x L a
  have sub : candidates n x L a ⊆ candidates n x L b := by
    intro t ht
    exact candidate_mem.mpr ⟨(candidate_mem.mp ht).1.trans_le hab,(candidate_mem.mp ht).2⟩
  have bad_iff (t : ℕ) :
      t ∈ bad ↔ t ∈ candidates n x L L ∧ n < height n x t * (x+t) := by
    simp only [bad, mem_sdiff, candidate_mem]
    constructor
    · rintro ⟨⟨ht,hs⟩,hn⟩
      obtain ⟨hit,htk⟩ := ends t (ht.trans_le hb) hs
      exact ⟨⟨ht.trans_le hb,hs⟩,(curve_test hx hl hc hik hit htk hk si hs sk).mpr
        ((cuts _ hit htk).mpr ⟨by by_contra! h; exact hn ⟨h,hs⟩,ht⟩)⟩
    · rintro ⟨⟨ht,hs⟩,hn⟩
      obtain ⟨hit,htk⟩ := ends t ht hs
      obtain ⟨ha,hb'⟩ := (cuts _ hit htk).mp ((curve_test hx hl hc hik hit htk hk si hs sk).mp hn)
      exact ⟨⟨hb',hs⟩,fun h => (not_lt_of_ge ha) h.1⟩
  have eq : good = candidates n x L L \ bad := by
    ext t
    simp only [good,mem_filter,mem_range,mem_sdiff,bad_iff,candidate_mem,strip]
    grind
  have hd : bad ⊆ candidates n x L L := fun t ht => ((bad_iff t).mp ht).1
  unfold good bad at eq
  unfold bad at hd
  rw [block_sum hx hl hc, eq, card_sdiff_of_subset hd, card_sdiff_of_subset sub]


theorem between {f : ℕ → ℤ} (h : Antitone fun t => f (t+1) - f t)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    f a ≤ f b ∨ f c ≤ f b := by
  by_cases hs : f b ≤ f (b+1)
  · left
    suffices he : ∀ j, a ≤ j → j ≤ b → f a ≤ f j from he b hab le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hj'
      have hm : f (b+1) - f b ≤ f (j+1) - f j := h (by omega)
      exact (ih (by omega)).trans (by omega)
  · right
    induction c, hbc using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hm : f (j+1) - f j ≤ f (b+1) - f b := h hj
      omega

theorem cuts_exist {n x i k : ℕ} (hik : i < k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ k+1 ∧
      ∀ t, i ≤ t → t ≤ k → (((k:ℤ)-i)*n < curve n x i k t ↔ a ≤ t ∧ t < b) := by
  let S := (Icc i k).filter fun t => ((k:ℤ)-i)*n < curve n x i k t
  by_cases h : S.Nonempty
  · let a := S.min' h
    let b := S.max' h
    have ha : a ∈ S := min'_mem _ _
    have hb : b ∈ S := max'_mem _ _
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
    have hab : a ≤ b := min'_le S b hb
    refine ⟨a,b+1,by omega,by omega,?_⟩
    intro t ht ht'
    constructor
    · intro hp
      have hm : t ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,ht'⟩,hp⟩
      exact ⟨min'_le _ _ hm, Nat.lt_succ_of_le (le_max' _ _ hm)⟩
    · intro hp
      rcases between (slope_anti (n := n) (x := x) hik.le) hp.1 (Nat.le_of_lt_succ hp.2)
        with h1|h2
      · exact ((mem_filter.mp ha).2).trans_le h1
      · exact ((mem_filter.mp hb).2).trans_le h2
  · refine ⟨0,0,le_rfl,by omega,?_⟩
    intro t ht ht'
    exact ⟨fun hp => (h ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,ht'⟩,hp⟩⟩).elim,by omega⟩

end Astra289113

namespace Astra289113
open OMA.S_mo_289113 Ram

def bits (X : ℕ) := Nat.log2 (2*X+1) + 1

theorem bits_le_log {X : ℕ} (hx : 2 ≤ X) :
    (bits X : ℝ) * Real.log 2 ≤ 4 * Real.log X := by
  have h1 : 2 ^ bits X ≤ X^4 := by
    unfold bits
    rw [pow_succ]
    have h2 := Nat.log2_self_le (n := 2*X+1) (by omega)
    have h3 := Nat.pow_le_pow_left hx 3
    rw [show X^4 = X^3*X by ring]
    nlinarith
  have h2 : (2:ℝ)^bits X ≤ (X:ℝ)^4 := by exact_mod_cast h1
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

theorem absorb_bits (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 2 ≤ X → (bits X : ℝ)^k ≤ A * (X : ℝ)^ε := by
  let δ := ε / ((k:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 / δ / Real.log 2)^k, by positivity, ?_⟩
  intro X hx
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have h : (bits X : ℝ) ≤ (4 / δ / Real.log 2) * (X:ℝ)^δ := by
    apply le_of_mul_le_mul_right _ hl
    calc
      _ ≤ 4 * Real.log X := bits_le_log hx
      _ ≤ 4 * ((X:ℝ)^δ / δ) := by
        gcongr
        exact Real.log_le_rpow_div (by positivity) hd
      _ = _ := by field_simp
  have hδ : δ * k ≤ ε := by
    have hf : δ * ((k:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h k).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx' hδ) (by positivity)

def answer (a b : ℕ) : ℕ := ((twicePi b - twicePi (a-1)) % 4).toNat / 2

/-- A program specification for the two prefix computations and output conversion.
The budget includes the final halt. -/
def ProgramBound (u : Cmd) (w k : ℕ) (K : ℝ) : Prop :=
  ∀ X a b : ℕ, 2 ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
    ∀ m : ℕ, (2*X+1)^w ≤ m →
    ∃ i : ℕ, Bounded m u (input X a b).mem (fun t => t 0 = answer a b) i ∧
      (i:ℝ) + 1 ≤ K * (X:ℝ)^(7/15 : ℝ) * (bits X : ℝ)^k

theorem budget {u : Cmd} {w k : ℕ} {K : ℝ} (hK : 0 < K)
    (prog : ProgramBound u w k K) (c ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X a b : ℕ, 2 ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
      let m := 2 ^ (w * bits X)
      let T := ⌈C * (X:ℝ) ^ (max c (7/15) + ε)⌉₊
      let out := (step u.code m)^[T] (input X a b)
      out.halted = true ∧ out.mem 0 = primeParity a b := by
  obtain ⟨A,hA,hbits⟩ := absorb_bits k he
  refine ⟨K*A, by positivity, ?_⟩
  intro X a b hx ha hab hb
  obtain ⟨i,hr,ht⟩ := prog X a b hx ha hab hb _ (Ram.modulus_bound X w)
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0:ℝ) < X := by linarith
  have h : (i:ℝ) + 1 ≤ K*A * (X:ℝ) ^ (max c (7/15) + ε) := by
    refine ht.trans ?_
    rw [Real.rpow_add hx0]
    calc
      _ ≤ K * (X:ℝ) ^ (max c (7/15)) * (A * (X:ℝ)^ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx' (le_max_right _ _)) hK.le)
          (hbits X hx) (by positivity) (by positivity)
      _ = _ := by ring
  have hit : i < ⌈K*A * (X:ℝ) ^ (max c (7/15) + ε)⌉₊ := by
    have hi := h.trans (Nat.le_ceil _)
    exact_mod_cast hi
  have heq : answer a b = primeParity a b := parity_formula (by omega) hab
  rw [heq] at hr
  exact hr.output hit

end Astra289113

namespace Astra289113
open Finset

theorem boundary (p : ℕ → Prop) (L : ℕ)
    (h : ∀ a b, a < b → b < L → p b → p a) :
    ∃ r ≤ L, ∀ a < L, p a ↔ a < r := by
  classical
  by_cases he : ∃ a < L, ¬ p a
  · refine ⟨Nat.find he,(Nat.find_spec he).1.le,?_⟩
    intro a ha
    constructor
    · intro hp
      by_contra! hh
      have := (Nat.find_spec he).2
      rcases hh.eq_or_lt with h'|h'
      · exact this (h' ▸ hp)
      exact this (h _ _ h' ha hp)
    · intro hl
      by_contra hn
      exact Nat.find_min he hl ⟨ha,hn⟩
  · exact ⟨L,le_rfl,fun a ha => iff_of_true (by by_contra hn; exact he ⟨a,ha,hn⟩) ha⟩

def cnt (n x L r : ℕ) := (candidates n x L r).card

theorem ends_spec {n x L : ℕ} (hp : 0 < cnt n x L L) :
    ∃ i k, i ≤ k ∧ k < L ∧ strip n x L i ∧ strip n x L k ∧
      (∀ t, t < L → strip n x L t → i ≤ t ∧ t ≤ k) ∧
      (∀ r ≤ L, cnt n x L r ≤ 0 ↔ r ≤ i) ∧
      (∀ r ≤ L, cnt n x L r ≤ cnt n x L L - 1 ↔ r ≤ k) := by
  let S := candidates n x L L
  have hs : S.Nonempty := card_pos.mp hp
  let i := S.min' hs
  let k := S.max' hs
  have hi : i ∈ S := min'_mem _ _
  have hk : k ∈ S := max'_mem _ _
  have ends (t) (ht : t < L) (st : strip n x L t) : i ≤ t ∧ t ≤ k :=
    ⟨min'_le _ _ (candidate_mem.mpr ⟨ht,st⟩),le_max' _ _ (candidate_mem.mpr ⟨ht,st⟩)⟩
  obtain ⟨hkl,sk⟩ := candidate_mem.mp hk
  have si := (candidate_mem.mp hi).2
  refine ⟨i,k,min'_le _ _ hk,hkl,si,sk,ends,?_,?_⟩
  · intro r hr
    simp only [cnt,nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem,candidate_mem]
    constructor
    · intro h; by_contra! hh; exact h i ⟨hh,si⟩
    · rintro h t ⟨ht,st⟩
      have := (ends t (by omega) st).1
      omega
  · intro r hr
    have sub : candidates n x L r ⊆ S := by
      intro t ht
      obtain ⟨ht',st⟩ := candidate_mem.mp ht
      exact candidate_mem.mpr ⟨by omega,st⟩
    change (candidates n x L r).card ≤ S.card - 1 ↔ _
    have hpos : 0 < S.card := hp
    constructor
    · intro h
      by_contra! hh
      have he : S ⊆ candidates n x L r := by
        intro t ht
        exact candidate_mem.mpr ⟨lt_of_le_of_lt (le_max' _ _ ht) hh,(candidate_mem.mp ht).2⟩
      have := card_le_card he
      omega
    · intro h
      have hlt := card_lt_card (show candidates n x L r ⊂ S from
        ⟨sub,fun he => (not_lt_of_ge h) (candidate_mem.mp (he hk)).1⟩)
      omega

def scaled (n x i k t : ℕ) :=
  (x+t)*((k-t)*height n x i+(t-i)*height n x k+(1-(k-i))*height n x i)

def capLine (n i k : ℕ) := (k-i+(1-(k-i)))*n

def rising (n x i k t : ℕ) : Prop :=
  t < k ∧ scaled n x i k t < scaled n x i k (t+1)

theorem scaled_cast {n x i k t : ℕ} (hik : i < k) (hi : i ≤ t) (hk : t ≤ k) :
    (scaled n x i k t : ℤ) = curve n x i k t := by
  simp [scaled,curve,show 1-(k-i) = 0 by omega,Int.ofNat_sub hk,Int.ofNat_sub hi]

theorem rising_left {n x i k a b : ℕ} (hi : i ≤ a) (hab : a < b) (h : rising n x i k b) :
    rising n x i k a ∧ scaled n x i k a ≤ scaled n x i k b := by
  obtain ⟨hk,h⟩ := h
  have hik : i < k := by omega
  have hh : curve n x i k b < curve n x i k (b+1) := by
    rw [← scaled_cast hik (by omega : i ≤ b) hk.le, ← scaled_cast hik (by omega : i ≤ b+1) hk]
    exact_mod_cast h
  have hdiff (t : ℕ) (ht : t ≤ b) : curve n x i k t < curve n x i k (t+1) := by
    have hm := slope_anti (n := n) (x := x) hik.le ht
    dsimp only at hm
    omega
  have mono : curve n x i k a ≤ curve n x i k b := by
    suffices ∀ j, a ≤ j → j ≤ b → curve n x i k a ≤ curve n x i k j from this b hab.le le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih => exact fun hj' => (ih (by omega)).trans (hdiff j (by omega)).le
  refine ⟨⟨by omega,?_⟩,?_⟩
  · have hm := hdiff a hab.le
    rw [← scaled_cast hik hi (by omega), ← scaled_cast hik (by omega : i ≤ a+1) (by omega)] at hm
    exact_mod_cast hm
  · rw [← scaled_cast hik hi (by omega), ← scaled_cast hik (by omega : i ≤ b) hk.le] at mono
    exact_mod_cast mono

theorem falling_right {n x i k a b : ℕ} (hi : i ≤ a) (hab : a < b) (hb : b ≤ k)
    (h : ¬rising n x i k a) : scaled n x i k b ≤ scaled n x i k a := by
  have hik : i < k := by omega
  have hle : scaled n x i k (a+1) ≤ scaled n x i k a :=
    le_of_not_gt fun ht => h ⟨by omega,ht⟩
  have hh : curve n x i k (a+1) ≤ curve n x i k a := by
    rw [← scaled_cast hik (by omega : i ≤ a+1) (by omega), ← scaled_cast hik hi (by omega)]
    exact_mod_cast hle
  have mono : curve n x i k b ≤ curve n x i k a := by
    suffices ∀ j, a ≤ j → curve n x i k j ≤ curve n x i k a from this b hab.le
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hm := slope_anti (n := n) (x := x) hik.le hj
      dsimp only at hm
      omega
  rw [← scaled_cast hik hi (by omega), ← scaled_cast hik (by omega : i ≤ b) hb] at mono
  exact_mod_cast mono

def side (right : Bool) (n x i k t : ℕ) : Prop :=
  if right then rising n x i k t ∨ capLine n i k < scaled n x i k t
  else rising n x i k t ∧ scaled n x i k t ≤ capLine n i k

theorem side_cut (right : Bool) (n x i k : ℕ) :
    ∃ r ≤ k-i+1, ∀ d, 0 < d → d ≤ k-i+1 →
      (side right n x i k (i+(d-1)) ↔ d ≤ r) := by
  obtain ⟨r,hr,h⟩ := boundary (fun t => side right n x i k (i+t)) (k-i+1) (by
    intro a b hab hb
    have lt : i+a < i+b := by omega
    cases right <;> simp only [side,Bool.false_eq_true,if_false,if_true]
    · intro h
      have hh := rising_left (by omega : i ≤ i+a) lt h.1
      exact ⟨hh.1,hh.2.trans h.2⟩
    · rintro (h|h)
      · exact Or.inl (rising_left (by omega : i ≤ i+a) lt h).1
      by_cases ha : rising n x i k (i+a)
      · exact Or.inl ha
      exact Or.inr (h.trans_le (falling_right (by omega) lt (by omega) ha)))
  refine ⟨r,hr,fun d hd hd' => ?_⟩
  rw [h (d-1) (by omega)]
  omega

end Astra289113

namespace Astra289113
open Finset

def baseLine (n x L : ℕ) := floors L (n*x) (n*x*(x+1-L)+0) (x^3)
def total (n x L : ℕ) := ∑ t ∈ range L, n/(x+t)

theorem empty_formula {n x L : ℕ} (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hz : cnt n x L L = 0) : total n x L = baseLine n x L := by
  rw [total,block_sum hx hl hc,baseLine]
  have h := card_eq_zero.mp hz
  suffices ((range L).filter fun t => line n x 0 t < line n x (n*L^2) t ∧
      height n x t * (x+t) ≤ n) = ∅ by rw [this,card_empty,add_zero]
  refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
  have he : t ∈ candidates n x L L := mem_filter.mpr
    ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩
  rw [h] at he
  exact notMem_empty _ he

def CutSpec (right : Bool) (n x i k r : ℕ) : Prop :=
  r ≤ k-i+1 ∧ ∀ d, 0 < d → d ≤ k-i+1 →
      (side right n x i k (i+(d-1)) ↔ d ≤ r)

theorem CutSpec.test {right : Bool} {n x i k r t : ℕ}
    (h : CutSpec right n x i k r) (hi : i ≤ t) (hk : t ≤ k) :
    side right n x i k t ↔ t < i+r := by
  have he := h.2 (t-i+1) (by omega) (by omega)
  rw [show i+(t-i+1-1) = t by omega] at he
  rw [he]; omega

theorem block_formula {n x L i k a b : ℕ}
    (hx : 0 < x) (hl : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hik : i ≤ k) (hk : k < L) (si : strip n x L i) (sk : strip n x L k)
    (ends : ∀ t, t < L → strip n x L t → i ≤ t ∧ t ≤ k)
    (ha : CutSpec false n x i k a) (hb : CutSpec true n x i k b) :
    total n x L = baseLine n x L + (cnt n x L L -
      (cnt n x L (i+b) - cnt n x L (i+a))) := by
  have ha' := ha.1
  have hb' := hb.1
  have hab : i+a ≤ i+b := by
    by_contra! h
    have h1 := (ha.test (t := i+b) (by omega) (by omega)).mpr h
    have h2 := (hb.test (t := i+b) (by omega) (by omega)).mp
    simp only [side,Bool.false_eq_true,if_false,if_true] at h1 h2
    exact lt_irrefl _ (h2 (Or.inl h1.1))
  have cuts (t) (hit : i ≤ t) (htk : t ≤ k) :
      capLine n i k < scaled n x i k t ↔ i+a ≤ t ∧ t < i+b := by
    have h1 := ha.test hit htk
    have h2 := hb.test hit htk
    simp only [side,Bool.false_eq_true,if_false,if_true] at h1 h2
    rw [← not_lt,← h1,← h2]
    by_cases h : rising n x i k t <;> simp [h]
  rcases hik.eq_or_lt with he|h
  · subst k
    let bad := candidates n x L (i+b) \ candidates n x L (i+a)
    have sub : candidates n x L (i+a) ⊆ candidates n x L (i+b) := by
      intro t ht
      obtain ⟨ht,st⟩ := candidate_mem.mp ht
      exact candidate_mem.mpr ⟨by omega,st⟩
    have sub' : bad ⊆ candidates n x L L := by
      intro t ht
      obtain ⟨ht,st⟩ := candidate_mem.mp (mem_sdiff.mp ht).1
      exact candidate_mem.mpr ⟨by omega,st⟩
    have eq : ((range L).filter fun t => line n x 0 t < line n x (n*L^2) t ∧
        height n x t * (x+t) ≤ n) = candidates n x L L \ bad := by
      ext t
      simp only [bad,mem_sdiff,candidate_mem,mem_filter,mem_range]
      change (t < L ∧ strip n x L t ∧ _) ↔ _
      by_cases h : t < L ∧ strip n x L t
      · obtain rfl := le_antisymm (ends t h.1 h.2).1 (ends t h.1 h.2).2
        have hh := cuts i le_rfl le_rfl
        simp only [scaled,capLine,tsub_self,zero_mul,zero_add,tsub_zero,one_mul,
          mul_comm (x+i)] at hh
        simp only [h.1,h.2,true_and,and_true,← not_lt (a := n),hh]
        omega
      · grind
    unfold bad at eq sub'
    rw [total,block_sum hx hl hc,eq,card_sdiff_of_subset sub',card_sdiff_of_subset sub]
    rfl
  apply correction_count hx hl hc h hk si sk ends hab (by omega)
  intro t hit htk
  rw [← cuts t hit htk, ← scaled_cast h hit htk]
  have he : ((k:ℤ)-i)*n = (capLine n i k : ℤ) := by
    simp [capLine,show 1-(k-i) = 0 by omega,Int.ofNat_sub hik]
  rw [he]
  exact_mod_cast Iff.rfl

end Astra289113

namespace Astra289113.Ram
open OMA.S_mo_289113

def Frame (m : ℕ) (u : Cmd) (s t : Mem) (d T : ℕ) : Prop :=
  ∃ i, Run m u s t i ∧ i ≤ T ∧ ∀ j, d < j → t j = s j

def Gives (m : ℕ) (u : Cmd) (s : Mem) (d r v T : ℕ) : Prop :=
  ∃ t, Frame m u s t d T ∧ t r = v

variable {m a b c i j k d r v w T U N : ℕ} {s t z : Mem} {p q : Cmd}

theorem Frame.keep (h : Frame m p s t d T) (hv : s r = v) (hr : d < r) : t r = v :=
  (h.choose_spec.2.2 r hr).trans hv

theorem Frame.seq (h : Frame m p s t i T) (g : Frame m q t z j U) :
    Frame m (.seq p q) s z (max i j) (T+U) := by
  obtain ⟨l,hl,hl',hf⟩ := h
  obtain ⟨o,ho,ho',hg⟩ := g
  exact ⟨_,.seq hl ho,by omega,fun r hr => (hg r (by omega)).trans (hf r (by omega))⟩

theorem Frame.relax (h : Frame m p s t i T) (hd : i ≤ j) (ht : T ≤ U) :
    Frame m p s t j U := by
  obtain ⟨l,hl,hl',hf⟩ := h
  exact ⟨l,hl,hl'.trans ht,fun r hr => hf r (hd.trans_lt hr)⟩

theorem Gives.relax (h : Gives m p s i r v T) (hd : i ≤ j) (ht : T ≤ U) :
    Gives m p s j r v U := by
  obtain ⟨t,g,e⟩ := h
  exact ⟨t,g.relax hd ht,e⟩

theorem Gives.yes (h : s i ≠ 0) (g : Gives m p s d r v T) :
    Gives m (.branch i p q) s d r v (T+2) := by
  obtain ⟨t,⟨l,hl,hl',hf⟩,e⟩ := g
  exact ⟨t,⟨_,.yes h hl,by omega,hf⟩,e⟩

theorem Gives.no (h : s i = 0) (g : Gives m q s d r v T) :
    Gives m (.branch i p q) s d r v (T+2) := by
  obtain ⟨t,⟨l,hl,hl',hf⟩,e⟩ := g
  exact ⟨t,⟨_,.no h hl,by omega,hf⟩,e⟩

theorem Gives.pre (h : Gives m q t j r v U) (g : Frame m p s t i T) :
    Gives m (.seq p q) s (max i j) r v (T+U) := by
  obtain ⟨z,f,e⟩ := h
  exact ⟨z,g.seq f,e⟩

theorem put {u : Act} (hd : u.dst s = d) (hv : u.val s = v) (hm : v < m) :
    Gives m (.one u) s d d v 1 := by
  have h := checked (s := s) (a := u) (hv.symm ▸ hm : u.val s < m)
  rw [hd,hv] at h
  exact ⟨_,⟨_,h,le_rfl,fun j hj => Function.update_of_ne (by omega : j ≠ d) _ _⟩,
    Function.update_self ..⟩

theorem lit (s : Mem) (d : ℕ) (hm : v < m) : Gives m (.one (.set d v)) s d d v 1 :=
  put rfl rfl hm

theorem calcVal (op : Op) (d : ℕ) (h : s i = v) (g : s j = w) (hm : op.eval v w < m) :
    Gives m (.one (.calc op d i j)) s d d (op.eval v w) 1 :=
  put rfl (by simp [Act.val,h,g]) hm

theorem copyVal (d : ℕ) (h : s i = v) (g : s j = 1) (hm : v < m) :
    Gives m (.one (.calc .div d i j)) s d d v 1 :=
  put rfl (by simp [Act.val,h,g,Op.eval]) hm

def Fits (N k v : ℕ) := v ≤ N^k

theorem Fits.atom (h : v ≤ N) : Fits N 1 v := by simpa [Fits]
theorem Fits.mul (h : Fits N i v) (g : Fits N j w) : Fits N (i+j) (v*w) := by
  unfold Fits; rw [pow_add]; exact Nat.mul_le_mul h g
theorem Fits.add (h : Fits N i v) (g : Fits N j w) (hn : 2 ≤ N) :
    Fits N (max i j + 1) (v+w) := by
  have h1 := le_trans h (Nat.pow_le_pow_right (by omega : 0 < N) (le_max_left i j))
  have h2 := le_trans g (Nat.pow_le_pow_right (by omega : 0 < N) (le_max_right i j))
  unfold Fits
  rw [pow_succ]
  exact le_trans (by omega : v+w ≤ N^max i j * 2) (Nat.mul_le_mul_left _ hn)
theorem Fits.sub (h : Fits N i v) (w : ℕ) : Fits N i (v-w) :=
  (Nat.sub_le _ _).trans h
theorem Fits.div (h : Fits N i v) (w : ℕ) : Fits N i (v/w) :=
  (Nat.div_le_self _ _).trans h
theorem Fits.rem (h : Fits N i v) (w : ℕ) : Fits N i (v%w) :=
  (Nat.mod_le _ _).trans h

structure Room (N m : ℕ) : Prop where
  big : 5 ≤ N
  space : N^24 ≤ m

theorem Room.two (h : Room N m) : 2 ≤ N := le_trans (by decide) h.big

theorem Room.ok (h : Room N m) (f : Fits N i v) (hi : i < 24) : v < m :=
  lt_of_lt_of_le (lt_of_le_of_lt f (Nat.pow_lt_pow_right h.two hi)) h.space

def ticks (N : ℕ) := N.log2+1

theorem ticks_pos (N : ℕ) : 1 ≤ ticks N := Nat.succ_pos _

theorem ticks_le (h : v ≤ N) : ticks v ≤ ticks N := by
  unfold ticks
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_mono_right h)

theorem ticks_cube (h : v ≤ N) : ticks (v^3) ≤ 3*ticks N := by
  have hi := ticks_pos N
  by_cases hz : v^3 = 0
  · rw [hz]; change 1 ≤ _; omega
  apply (Nat.log2_lt hz).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (h.trans_lt Nat.lt_log2_self) (by decide)

end Astra289113.Ram

namespace Astra289113.Ram.Inner

/-- Binary search with an inclusive upper bound in register 37. The comparison
returns zero in register 30 when the candidate in register 36 is feasible. -/
def midpoint : List Act :=
  [.calc .add 36 31 32, .calc .add 36 36 33, .calc .div 36 36 34]

def chooseSide : Cmd :=
  .branch 30 (block [.calc .sub 32 36 33]) (block [.calc .div 31 36 33])

def searchBody (probe : Cmd) : Cmd :=
  .seq (block midpoint) (.seq probe (.seq chooseSide (block [.calc .sub 35 32 31])))

def search (probe : Cmd) : Cmd :=
  .seq (block [.set 31 0, .set 33 1, .set 34 2, .calc .div 32 37 33, .calc .div 35 37 33])
    (.loop 35 (searchBody probe))

structure Window (s : Mem) (lo hi : ℕ) : Prop where
  left : s 31 = lo
  right : s 32 = hi
  one : s 33 = 1
  two : s 34 = 2

def ProbeSpec (m : ℕ) (p : Cmd) (s : Mem) (v T : ℕ) : Prop :=
  ∀ t, Unchanged 0 37 s t → t 33 = 1 → 0 < t 36 → t 36 ≤ s 37 →
    Bounded m p t (fun w => Unchanged 0 31 t w ∧ (w 30 = 0 ↔ t 36 ≤ v)) T

variable {m lo hi v T : ℕ} {s t : Mem} {p : Cmd}

theorem up_mid (hl : lo < hi) :
    lo < (lo+hi+1)/2 ∧ (lo+hi+1)/2 ≤ hi := by omega

theorem mid_spec (h : Window t lo hi) (hl : lo < hi) (hm : 2*hi+2 < m) :
    Window (eval m midpoint t) lo hi ∧ (eval m midpoint t) 36 = (lo+hi+1)/2 ∧
      Unchanged 0 37 t (eval m midpoint t) := by
  refine ⟨?_,?_,unchanged_block (by simp [midpoint,Act.dst])⟩
  · constructor <;> simp [eval,midpoint,Act.exec,Act.dst,h.left,h.right,h.one,h.two]
  · simp [eval,midpoint,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,h.left,h.right,
      h.one,h.two,Nat.mod_eq_of_lt (show lo+hi < m by omega),
      Nat.mod_eq_of_lt (show lo+hi+1 < m by omega),
      Nat.mod_eq_of_lt (show (lo+hi+1)/2 < m by omega)]

def invariant (s : Mem) (v k : ℕ) (t : Mem) : Prop :=
  ∃ l r, Window t l r ∧ t 35 = r-l ∧ l ≤ v ∧ v ≤ r ∧ r ≤ s 37 ∧
    r-l < 2^k ∧ Unchanged 0 37 s t

theorem update_window {k : ℕ} (hw : Window t lo hi)
    (hg : lo < hi) (hl : lo ≤ v) (hr : v ≤ hi) (hb : hi ≤ s 37)
    (hf : hi-lo < 2^(k+1)) (hu : Unchanged 0 37 s t)
    (hc : t 36 = (lo+hi+1)/2) (hd : t 30 = 0 ↔ t 36 ≤ v) (hm : 2*s 37+2 < m) :
    Bounded m (.seq chooseSide (block [.calc .sub 35 32 31])) t (invariant s v k) 4 := by
  rw [pow_succ] at hf
  obtain ⟨h1,h2⟩ := up_mid hg
  by_cases hz : t 30 = 0
  · let l : List Act := [.calc .div 31 36 33]
    let r : List Act := [.calc .sub 35 32 31]
    refine ⟨_,_,.seq (.no hz (run_block l m t)) (run_block r _ _),
      ⟨t 36,hi,?_,?_,by omega,by omega,hb,by omega,
        hu.trans ((unchanged_block (l := l) ?_).trans (unchanged_block (l := r) ?_))⟩,
        by decide⟩
    · constructor <;> simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        hw.one,hw.right,hw.two,Nat.mod_eq_of_lt (show t 36 < m by omega)]
    · simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,hw.one,hw.right,
        Nat.mod_eq_of_lt (show t 36 < m by omega),Nat.mod_eq_of_lt (show hi-t 36 < m by omega)]
    · simp [l,Act.dst]
    · simp [r,Act.dst]
  · let l : List Act := [.calc .sub 32 36 33]
    let r : List Act := [.calc .sub 35 32 31]
    refine ⟨_,_,.seq (.yes hz (run_block l m t)) (run_block r _ _),
      ⟨lo,t 36-1,?_,?_,hl,by omega,by omega,by omega,
        hu.trans ((unchanged_block (l := l) ?_).trans (unchanged_block (l := r) ?_))⟩,
        by decide⟩
    · constructor <;> simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        hw.one,hw.left,hw.two,Nat.mod_eq_of_lt (show t 36-1 < m by omega)]
    · simp [l,r,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,hw.one,hw.left,
        Nat.mod_eq_of_lt (show t 36-1 < m by omega),Nat.mod_eq_of_lt (show t 36-1-lo < m by omega)]
    · simp [l,Act.dst]
    · simp [r,Act.dst]

theorem search_correct (h : ProbeSpec m p s v T) (hv : v ≤ s 37) (hm : 2*s 37+2 < m) :
    Bounded m (search p) s (fun t => t 31 = v ∧ Unchanged 0 37 s t)
      (5 + (((s 37).log2+1) * (3+(T+4)+2) + 1)) := by
  refine Bounded.seq (P := invariant s v ((s 37).log2+1)) ?_ ?_
  · let l : List Act := [.set 31 0, .set 33 1, .set 34 2,
      .calc .div 32 37 33, .calc .div 35 37 33]
    refine ⟨_,_,run_block l m s, ⟨0,s 37,?_,?_,Nat.zero_le _,hv,le_rfl,Nat.lt_log2_self,
      unchanged_block (by simp [l,Act.dst])⟩,le_rfl⟩
    · constructor <;> simp [l,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show 2 < m by omega),
        Nat.mod_eq_of_lt (show s 37 < m by omega)]
    · simp [l,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,
        Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show s 37 < m by omega)]
  · intro t ht
    refine Bounded.loop (invariant s v) ht ?_ ?_
    · rintro k w ⟨l,r,hw,hg,hl,hr,_,_,hu⟩ hz
      exact ⟨hw.left.trans (by omega),hu⟩
    · rintro k w ⟨l,r,hw,hg,hl,hr,hb,hf,hu⟩ hz
      have hlt : l < r := by omega
      cases k with
      | zero => simp at hf; omega
      | succ k =>
        refine ⟨by omega, ?_⟩
        obtain ⟨hd,he,hg'⟩ := mid_spec (m := m) hw hlt (by omega)
        obtain ⟨u,i,hi,⟨hf',hp⟩,hit⟩ := h _ (hu.trans hg') hd.one (by omega)
          (he.le.trans ((up_mid hlt).2.trans hb))
        have hd' : Window u l r :=
          ⟨(hf' 31 (by decide)).trans hd.left, (hf' 32 (by decide)).trans hd.right,
           (hf' 33 (by decide)).trans hd.one, (hf' 34 (by decide)).trans hd.two⟩
        have hu' : Unchanged 0 37 s u :=
          (hu.trans hg').trans (fun j hj => hf' j (by omega))
        have h16 := hf' 36 (by decide)
        rw [← h16] at hp
        obtain ⟨o,j,hj,ho,hjt⟩ := update_window hd' hlt hl hr hb hf hu' (h16.trans he) hp hm
        exact ⟨_,_,.seq (run_block midpoint _ _) (.seq hi hj),ho,by
          change j + i + 3 ≤ _
          omega⟩

end Astra289113.Ram.Inner

namespace Astra289113.Ram

variable {s : Mem} {n x L N m r e : ℕ}

theorem floor_space (room : Room N m) :
    (N^6+1)*(N^6*N^6+N^6)+2 < m := by
  have b : Fits N 6 (N^6) := le_rfl
  have a := Fits.atom (show 1 ≤ N by have := room.two; omega)
  exact room.ok (((b.add a room.two).mul ((b.mul b).add b room.two)).add
    (Fits.atom room.two) room.two) (by decide)

theorem floor_frame (room : Room N m) {a b : ℕ} (h0 : s 0 = r) (h1 : s 1 = a)
    (h2 : s 2 = b) (h3 : s 3 = x*x*x) (hr : r ≤ N) (ha : Fits N 2 a)
    (hb : Fits N 5 b) (hx : x ≤ N) :
    Gives m floorProg s 8 4 (floors r a b (x^3)) (120*ticks N+4) := by
  have hp : 0 < N := by have := room.two; omega
  rw [show x*x*x = x^3 by ring] at h3
  obtain ⟨t,i,hi,⟨ht,hu⟩,hit⟩ := floor_correct (s := s)
    (h0.le.trans (hr.trans (Nat.le_self_pow (by decide : 6 ≠ 0) N)))
    (h1.le.trans (le_trans ha (Nat.pow_le_pow_right hp (by decide : 2 ≤ 6))))
    (h2.le.trans (le_trans hb (Nat.pow_le_pow_right hp (by decide : 5 ≤ 6))))
    (h3.le.trans ((Nat.pow_le_pow_left hx 3).trans (Nat.pow_le_pow_right hp (by decide : 3 ≤ 6))))
    (floor_space room)
  rw [h0,h1,h2,h3] at ht
  rw [h3] at hit
  have h := ticks_cube hx
  unfold ticks at h ⊢
  exact ⟨t,⟨i,hi,by omega,fun j hj => hu j (by omega)⟩,ht⟩

def lineProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .mul 8 59 59))
    (.one (.calc .add 7 59 57)))
    (.one (.calc .sub 6 7 36)))
    (.one (.calc .mul 5 60 59)))
    (.one (.calc .mul 4 5 6)))
    (.one (.calc .mul 3 8 59)))
    (.one (.calc .add 2 4 10)))
    (.one (.calc .div 1 5 57)))
    (.one (.calc .div 0 36 57)))
    floorProg)

set_option maxHeartbeats 2000000 in
theorem lineProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (ho : s 57 = 1) (hr : s 36 = r) (he : s 10 = e)
    (hnN : n ≤ N) (hxN : x ≤ N) (hrN : r ≤ N) (be : Fits N 3 e) :
    Gives m lineProg s 8 4 (floors r (n*x) (n*x*(x+1-r)+e) (x^3)) (120*ticks N+13) := by
  have bn := Fits.atom hnN
  have bx := Fits.atom hxN
  have br := Fits.atom hrN
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have b1 := bx.mul bx
  obtain ⟨s1,f1,e1⟩ := calcVal .mul 8 hx hx (room.ok b1 (by decide))
  change s1 8 = x * x at e1
  have b2 := bx.add bo room.two
  obtain ⟨s2,f2,e2⟩ := calcVal .add 7 (f1.keep hx (by decide)) (f1.keep ho (by decide)) (room.ok b2 (by decide))
  change s2 7 = x + 1 at e2
  have b3 := b2.sub r
  obtain ⟨s3,f3,e3⟩ := calcVal .sub 6 e2 ((f1.seq f2).keep hr (by decide)) (room.ok b3 (by decide))
  change s3 6 = (x + 1) - r at e3
  have b4 := bn.mul bx
  obtain ⟨s4,f4,e4⟩ := calcVal .mul 5 (((f1.seq f2).seq f3).keep hn (by decide)) (((f1.seq f2).seq f3).keep hx (by decide)) (room.ok b4 (by decide))
  change s4 5 = n * x at e4
  have b5 := b4.mul b3
  obtain ⟨s5,f5,e5⟩ := calcVal .mul 4 e4 (f4.keep e3 (by decide)) (room.ok b5 (by decide))
  change s5 4 = (n * x) * ((x + 1) - r) at e5
  have b6 := b1.mul bx
  obtain ⟨s6,f6,e6⟩ := calcVal .mul 3 ((((f2.seq f3).seq f4).seq f5).keep e1 (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep hx (by decide)) (room.ok b6 (by decide))
  change s6 3 = (x * x) * x at e6
  have b7 := b5.add be room.two
  obtain ⟨s7,f7,e7⟩ := calcVal .add 2 (f6.keep e5 (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep he (by decide)) (room.ok b7 (by decide))
  change s7 2 = ((n * x) * ((x + 1) - r)) + e at e7
  obtain ⟨s8,f8,e8⟩ := copyVal 1 (((f5.seq f6).seq f7).keep e4 (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (room.ok b4 (by decide))
  obtain ⟨s9,f9,e9⟩ := copyVal 0 ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hr (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep ho (by decide)) (room.ok br (by decide))
  obtain ⟨s10,f10,e10⟩ := floor_frame room e9 (f9.keep e8 (by decide)) ((f8.seq f9).keep e7 (by decide)) (((f7.seq f8).seq f9).keep e6 (by decide)) hrN b4 b7 hxN
  exact ⟨_,(((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).relax (by decide) (by omega),e10⟩


theorem line_fit (room : Room N m) (hn : n ≤ N) (hx : x ≤ N) (hr : r ≤ N)
    (he : Fits N 3 e) :
    Fits N 16 (floors r (n*x) (n*x*(x+1-r)+e) (x^3)) := by
  have hp : 0 < N := by have := room.two; omega
  have bx := Fits.atom hx
  have a := (Fits.atom hn).mul bx
  have b := ((a.mul ((bx.add (Fits.atom (show 1 ≤ N by omega)) room.two).sub r)).add he room.two)
  have f := floors_bound (d := x^3) (hr.trans (Nat.le_self_pow (by decide : 5 ≠ 0) N))
    (le_trans a (Nat.pow_le_pow_right hp (by decide : 2 ≤ 5))) b
  have g : Fits N 5 (N^5) := le_rfl
  exact f.trans (g.mul ((g.mul g).add g room.two))

def countProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .mul 11 58 58))
    (.one (.calc .mul 10 60 11)))
    lineProg)
    (.one (.calc .div 13 4 57)))
    (.one (.set 10 0)))
    lineProg)
    (.one (.calc .sub 12 13 4)))

set_option maxHeartbeats 2000000 in
theorem countProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (hl : s 58 = L) (ho : s 57 = 1) (hr : s 36 = r)
    (hnN : n ≤ N) (hxN : x ≤ N) (hp : 0 < x) (hL : L ≤ x)
    (hc : n*L^3 ≤ x^3) (hrL : r ≤ L) :
    Gives m countProg s 13 12 (cnt n x L r) (240*ticks N+31) := by
  have bn := Fits.atom hnN
  have bl := Fits.atom (hL.trans hxN)
  have hrN := hrL.trans (hL.trans hxN)
  have b1 := bl.mul bl
  obtain ⟨s1,f1,e1⟩ := calcVal .mul 11 hl hl (room.ok b1 (by decide))
  change s1 11 = L * L at e1
  have b2 := bn.mul b1
  obtain ⟨s2,f2,e2⟩ := calcVal .mul 10 (f1.keep hn (by decide)) e1 (room.ok b2 (by decide))
  change s2 10 = n * (L * L) at e2
  obtain ⟨s3,f3,e3⟩ := lineProg_correct room ((f1.seq f2).keep hn (by decide)) ((f1.seq f2).keep hx (by decide)) ((f1.seq f2).keep ho (by decide)) ((f1.seq f2).keep hr (by decide)) e2 hnN hxN hrN b2
  have bh := line_fit room hnN hxN hrN b2
  obtain ⟨s4,f4,e4⟩ := copyVal 13 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok bh (by decide))
  have b5 := Fits.atom (show 0 ≤ N by have := room.big; omega)
  obtain ⟨s5,f5,e5⟩ := lit s4 10 (v := 0) (room.ok b5 (by decide))
  have bz : Fits N 3 0 := Nat.zero_le _
  obtain ⟨s6,f6,e6⟩ := lineProg_correct room (((((f1.seq f2).seq f3).seq f4).seq f5).keep hn (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep hx (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep ho (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep hr (by decide)) e5 hnN hxN hrN bz
  obtain ⟨s7,f7,e7⟩ := calcVal .sub 12 ((f5.seq f6).keep e4 (by decide)) e6 (room.ok (bh.sub (floors r (n*x) (n*x*(x+1-r)+0) (x^3))) (by decide))
  change s7 12 = floors r (n*x) (n*x*(x+1-r)+n*(L*L)) (x^3) - floors r (n*x) (n*x*(x+1-r)+0) (x^3) at e7
  rw [cnt,candidates,strip_count hp hL hc hrL,sq L]
  exact ⟨_,((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).relax (by decide) (by omega),e7⟩

end Astra289113.Ram

namespace Astra289113.Ram

variable {s : Mem} {n x L N m r i k v a : ℕ}

theorem cnt_le (n x L r : ℕ) : cnt n x L r ≤ r :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem probe_done {u : Cmd} {t : Mem} {T U : ℕ}
    (h : Frame m u s t 30 T) (he : t 30 = r) (hv : r = 0 ↔ s 36 ≤ v) (ht : T ≤ U) :
    Bounded m u s (fun w => Unchanged 0 31 s w ∧ (w 30 = 0 ↔ s 36 ≤ v)) U := by
  obtain ⟨l,hl,hl',hf⟩ := h
  exact ⟨t,l,hl,⟨fun j hj => hf j (by omega),by rw [he,hv]⟩,hl'.trans ht⟩

theorem inner_time {p : Cmd} {T : ℕ} (room : Room N m)
    (h : Inner.ProbeSpec m p s v T) (hv : v ≤ s 37) (hu : s 37 ≤ N)
    (ht : T ≤ 300*ticks N) :
    Gives m (Inner.search p) s 36 31 v (320*ticks N^2) := by
  have hm := room.ok (((Fits.atom room.two).mul (Fits.atom hu)).add (Fits.atom room.two)
    room.two) (by decide)
  obtain ⟨t,j,hj,⟨he,hf⟩,ht'⟩ := Inner.search_correct h hv hm
  refine ⟨t,⟨_,hj,ht'.trans ?_,fun r hr => hf r (by omega)⟩,he⟩
  have hh := Nat.mul_le_mul (ticks_le hu) (show 3+(T+4)+2 ≤ 300*ticks N+9 by omega)
  have hp := ticks_pos N
  change 5+(ticks (s 37)*(3+(T+4)+2)+1) ≤ _
  nlinarith

def rankProbe := Cmd.seq countProg (.one (.calc .sub 30 12 38))

theorem rank_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (hl : s 58 = L) (ho : s 57 = 1) (hr : s 37 = L) (ha : s 38 = a)
    (hnN : n ≤ N) (hxN : x ≤ N) (hp : 0 < x) (hL : L ≤ x)
    (hc : n*L^3 ≤ x^3) (hv : v ≤ L) (hs : ∀ d ≤ L, cnt n x L d ≤ a ↔ d ≤ v) :
    Gives m (Inner.search rankProbe) s 36 31 v (320*ticks N^2) := by
  refine inner_time (T := 240*ticks N+32) room ?_ (by omega) (by omega)
    (by have := ticks_pos N; omega)
  intro t hu _ _ hd
  rw [hr] at hd
  obtain ⟨z,hz,he⟩ := countProg_correct room ((hu 60 (by decide)).trans hn)
    ((hu 59 (by decide)).trans hx) ((hu 58 (by decide)).trans hl)
    ((hu 57 (by decide)).trans ho) rfl hnN hxN hp hL hc hd
  have hb := (cnt_le n x L (t 36)).trans (hd.trans (hL.trans hxN))
  obtain ⟨w,hw,hw'⟩ := calcVal .sub 30 he (hz.keep ((hu 38 (by decide)).trans ha)
    (by decide)) (room.ok ((Fits.atom hb).sub a) (by decide))
  exact probe_done ((hz.seq hw).relax (by decide) le_rfl) hw'
    (Nat.sub_eq_zero_iff_le.trans (hs _ hd)) le_rfl

theorem height_fit (room : Room N m) (hn : n ≤ N) (hx : x ≤ N) (t : ℕ) :
    Fits N 4 (height n x t) := by
  unfold height line tangent
  rw [add_zero]
  have bx := Fits.atom hx
  exact ((((Fits.atom hn).mul bx).mul (bx.sub t)).div (x^3)).add
    (Fits.atom (show 1 ≤ N by have := room.two; omega)) room.two

def sideValue (right : Bool) (n x i k t : ℕ) :=
  let fail := 1 - ((k-t)*(scaled n x i k (t+1)-scaled n x i k t))
  if right then (capLine n i k + 1 - scaled n x i k t)*fail
  else (scaled n x i k t - capLine n i k)+fail

theorem sideValue_zero (right : Bool) (n x i k t : ℕ) :
    sideValue right n x i k t = 0 ↔ side right n x i k t := by
  have h : 1 - ((k-t)*(scaled n x i k (t+1)-scaled n x i k t)) = 0 ↔
      rising n x i k t := by
    rw [Nat.sub_eq_zero_iff_le]
    change 0 < _ * _ ↔ _
    rw [Nat.pos_iff_ne_zero, ne_eq,Nat.mul_eq_zero,not_or]
    unfold rising
    omega 
  cases right <;> simp only [sideValue,side,Bool.false_eq_true,if_false,if_true,
    Nat.add_eq_zero_iff,Nat.mul_eq_zero,h]
  · rw [Nat.sub_eq_zero_iff_le,and_comm]
  · rw [Nat.sub_eq_zero_iff_le,or_comm]; rfl

def sideProbe (right : Bool) : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .sub 29 36 33))
    (.one (.calc .add 28 53 29)))
    (.one (.calc .add 27 28 33)))
    (.one (.calc .sub 26 52 53)))
    (.one (.calc .sub 25 33 26)))
    (.one (.calc .mul 24 25 51)))
    (.one (.calc .sub 23 52 28)))
    (.one (.calc .mul 22 23 51)))
    (.one (.calc .sub 21 28 53)))
    (.one (.calc .mul 20 21 50)))
    (.one (.calc .add 19 22 20)))
    (.one (.calc .add 18 19 24)))
    (.one (.calc .add 17 59 28)))
    (.one (.calc .mul 16 17 18)))
    (.one (.calc .sub 15 52 27)))
    (.one (.calc .mul 14 15 51)))
    (.one (.calc .sub 13 27 53)))
    (.one (.calc .mul 12 13 50)))
    (.one (.calc .add 11 14 12)))
    (.one (.calc .add 10 11 24)))
    (.one (.calc .add 9 59 27)))
    (.one (.calc .mul 8 9 10)))
    (.one (.calc .sub 7 8 16)))
    (.one (.calc .mul 6 23 7)))
    (.one (.calc .sub 5 33 6)))
    (.one (.calc .add 4 49 33)))
    (.one (.calc .sub 3 4 16)))
    (.one (.calc .sub 2 16 49)))
    (.one (if right then .calc .mul 30 3 5 else .calc .add 30 2 5)))

set_option maxHeartbeats 6000000 in
theorem sideProbe_correct (right : Bool) (room : Room N m) (hx : s 59 = x)
    (hi : s 53 = i) (hk : s 52 = k) (hp : s 51 = height n x i)
    (hq : s 50 = height n x k) (hc : s 49 = capLine n i k) (ho : s 33 = 1)
    (hd : s 36 = r) (hnN : n ≤ N) (hxN : x ≤ N) (hik : i ≤ k) (hkN : k < N)
    (hr : r ≤ k-i+1) :
    Gives m (sideProbe right) s 30 30 (sideValue right n x i k (i+(r-1))) 29 := by
  have bx := Fits.atom hxN
  have bi := Fits.atom (hik.trans hkN.le)
  have bk := Fits.atom hkN.le
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have br := Fits.atom (show r ≤ N by omega)
  have bp := height_fit room hnN hxN i
  have bq := height_fit room hnN hxN k
  have bc := ((bk.sub i).add (bo.sub (k-i)) room.two).mul (Fits.atom hnN)
  have b1 := br.sub 1
  obtain ⟨s1,f1,e1⟩ := calcVal .sub 29 hd ho (room.ok b1 (by decide))
  change s1 29 = r - 1 at e1
  have b2 := bi.add b1 room.two
  obtain ⟨s2,f2,e2⟩ := calcVal .add 28 (f1.keep hi (by decide)) e1 (room.ok b2 (by decide))
  change s2 28 = i + (r - 1) at e2
  have b3 := b2.add bo room.two
  obtain ⟨s3,f3,e3⟩ := calcVal .add 27 e2 ((f1.seq f2).keep ho (by decide)) (room.ok b3 (by decide))
  change s3 27 = (i + (r - 1)) + 1 at e3
  have b4 := bk.sub i
  obtain ⟨s4,f4,e4⟩ := calcVal .sub 26 (((f1.seq f2).seq f3).keep hk (by decide)) (((f1.seq f2).seq f3).keep hi (by decide)) (room.ok b4 (by decide))
  change s4 26 = k - i at e4
  have b5 := bo.sub (k - i)
  obtain ⟨s5,f5,e5⟩ := calcVal .sub 25 ((((f1.seq f2).seq f3).seq f4).keep ho (by decide)) e4 (room.ok b5 (by decide))
  change s5 25 = 1 - (k - i) at e5
  have b6 := b5.mul bp
  obtain ⟨s6,f6,e6⟩ := calcVal .mul 24 e5 (((((f1.seq f2).seq f3).seq f4).seq f5).keep hp (by decide)) (room.ok b6 (by decide))
  change s6 24 = (1 - (k - i)) * (height n x i) at e6
  have b7 := bk.sub (i + (r - 1))
  obtain ⟨s7,f7,e7⟩ := calcVal .sub 23 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hk (by decide)) ((((f3.seq f4).seq f5).seq f6).keep e2 (by decide)) (room.ok b7 (by decide))
  change s7 23 = k - (i + (r - 1)) at e7
  have b8 := b7.mul bp
  obtain ⟨s8,f8,e8⟩ := calcVal .mul 22 e7 (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep hp (by decide)) (room.ok b8 (by decide))
  change s8 22 = (k - (i + (r - 1))) * (height n x i) at e8
  have b9 := b2.sub i
  obtain ⟨s9,f9,e9⟩ := calcVal .sub 21 ((((((f3.seq f4).seq f5).seq f6).seq f7).seq f8).keep e2 (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hi (by decide)) (room.ok b9 (by decide))
  change s9 21 = (i + (r - 1)) - i at e9
  have b10 := b9.mul bq
  obtain ⟨s10,f10,e10⟩ := calcVal .mul 20 e9 (((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).keep hq (by decide)) (room.ok b10 (by decide))
  change s10 20 = ((i + (r - 1)) - i) * (height n x k) at e10
  have b11 := b8.add b10 room.two
  obtain ⟨s11,f11,e11⟩ := calcVal .add 19 ((f9.seq f10).keep e8 (by decide)) e10 (room.ok b11 (by decide))
  change s11 19 = ((k - (i + (r - 1))) * (height n x i)) + (((i + (r - 1)) - i) * (height n x k)) at e11
  have b12 := b11.add b6 room.two
  obtain ⟨s12,f12,e12⟩ := calcVal .add 18 e11 (((((f7.seq f8).seq f9).seq f10).seq f11).keep e6 (by decide)) (room.ok b12 (by decide))
  change s12 18 = (((k - (i + (r - 1))) * (height n x i)) + (((i + (r - 1)) - i) * (height n x k))) + ((1 - (k - i)) * (height n x i)) at e12
  have b13 := bx.add b2 room.two
  obtain ⟨s13,f13,e13⟩ := calcVal .add 17 ((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).keep hx (by decide)) ((((((((((f3.seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).keep e2 (by decide)) (room.ok b13 (by decide))
  change s13 17 = x + (i + (r - 1)) at e13
  have b14 := b13.mul b12
  obtain ⟨s14,f14,e14⟩ := calcVal .mul 16 e13 (f13.keep e12 (by decide)) (room.ok b14 (by decide))
  change s14 16 = scaled n x i k (i + (r - 1)) at e14
  have b15 := bk.sub ((i + (r - 1)) + 1)
  obtain ⟨s15,f15,e15⟩ := calcVal .sub 15 ((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).keep hk (by decide)) (((((((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).keep e3 (by decide)) (room.ok b15 (by decide))
  change s15 15 = k - ((i + (r - 1)) + 1) at e15
  have b16 := b15.mul bp
  obtain ⟨s16,f16,e16⟩ := calcVal .mul 14 e15 (((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).keep hp (by decide)) (room.ok b16 (by decide))
  change s16 14 = (k - ((i + (r - 1)) + 1)) * (height n x i) at e16
  have b17 := b3.sub i
  obtain ⟨s17,f17,e17⟩ := calcVal .sub 13 (((((((((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).keep e3 (by decide)) ((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).keep hi (by decide)) (room.ok b17 (by decide))
  change s17 13 = ((i + (r - 1)) + 1) - i at e17
  have b18 := b17.mul bq
  obtain ⟨s18,f18,e18⟩ := calcVal .mul 12 e17 (((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).keep hq (by decide)) (room.ok b18 (by decide))
  change s18 12 = (((i + (r - 1)) + 1) - i) * (height n x k) at e18
  have b19 := b16.add b18 room.two
  obtain ⟨s19,f19,e19⟩ := calcVal .add 11 ((f17.seq f18).keep e16 (by decide)) e18 (room.ok b19 (by decide))
  change s19 11 = ((k - ((i + (r - 1)) + 1)) * (height n x i)) + ((((i + (r - 1)) + 1) - i) * (height n x k)) at e19
  have b20 := b19.add b6 room.two
  obtain ⟨s20,f20,e20⟩ := calcVal .add 10 e19 (((((((((((((f7.seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep e6 (by decide)) (room.ok b20 (by decide))
  change s20 10 = (((k - ((i + (r - 1)) + 1)) * (height n x i)) + ((((i + (r - 1)) + 1) - i) * (height n x k))) + ((1 - (k - i)) * (height n x i)) at e20
  have b21 := bx.add b3 room.two
  obtain ⟨s21,f21,e21⟩ := calcVal .add 9 ((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).keep hx (by decide)) (((((((((((((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).keep e3 (by decide)) (room.ok b21 (by decide))
  change s21 9 = x + ((i + (r - 1)) + 1) at e21
  have b22 := b21.mul b20
  obtain ⟨s22,f22,e22⟩ := calcVal .mul 8 e21 (f21.keep e20 (by decide)) (room.ok b22 (by decide))
  change s22 8 = scaled n x i k ((i + (r - 1)) + 1) at e22
  have b23 := b22.sub (scaled n x i k (i + (r - 1)))
  obtain ⟨s23,f23,e23⟩ := calcVal .sub 7 e22 ((((((((f15.seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).keep e14 (by decide)) (room.ok b23 (by decide))
  change s23 7 = (scaled n x i k ((i + (r - 1)) + 1)) - (scaled n x i k (i + (r - 1))) at e23
  have b24 := b7.mul b23
  obtain ⟨s24,f24,e24⟩ := calcVal .mul 6 ((((((((((((((((f8.seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).keep e7 (by decide)) e23 (room.ok b24 (by decide))
  change s24 6 = (k - (i + (r - 1))) * ((scaled n x i k ((i + (r - 1)) + 1)) - (scaled n x i k (i + (r - 1)))) at e24
  have b25 := bo.sub ((k - (i + (r - 1))) * ((scaled n x i k ((i + (r - 1)) + 1)) - (scaled n x i k (i + (r - 1)))))
  obtain ⟨s25,f25,e25⟩ := calcVal .sub 5 ((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).keep ho (by decide)) e24 (room.ok b25 (by decide))
  change s25 5 = 1 - ((k - (i + (r - 1))) * ((scaled n x i k ((i + (r - 1)) + 1)) - (scaled n x i k (i + (r - 1))))) at e25
  have b26 := bc.add bo room.two
  obtain ⟨s26,f26,e26⟩ := calcVal .add 4 (((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).keep hc (by decide)) (((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).keep ho (by decide)) (room.ok b26 (by decide))
  change s26 4 = (capLine n i k) + 1 at e26
  have b27 := b26.sub (scaled n x i k (i + (r - 1)))
  obtain ⟨s27,f27,e27⟩ := calcVal .sub 3 e26 ((((((((((((f15.seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).seq f26).keep e14 (by decide)) (room.ok b27 (by decide))
  change s27 3 = ((capLine n i k) + 1) - (scaled n x i k (i + (r - 1))) at e27
  have b28 := b14.sub (capLine n i k)
  obtain ⟨s28,f28,e28⟩ := calcVal .sub 2 (((((((((((((f15.seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).seq f26).seq f27).keep e14 (by decide)) (((((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).seq f26).seq f27).keep hc (by decide)) (room.ok b28 (by decide))
  change s28 2 = (scaled n x i k (i + (r - 1))) - (capLine n i k) at e28
  have er := b27.mul b25
  have el := b28.add b25 room.two
  obtain ⟨s29,f29,e29⟩ := show Gives m
      (.one (if right then .calc .mul 30 3 5 else .calc .add 30 2 5)) s28 30 30
      (sideValue right n x i k (i+(r-1))) 1 from by
    cases right
    · exact calcVal .add 30 e28 (((f26.seq f27).seq f28).keep e25 (by decide)) (room.ok el (by decide))
    · exact calcVal .mul 30 (f28.keep e27 (by decide)) (((f26.seq f27).seq f28).keep e25 (by decide)) (room.ok er (by decide))
  exact ⟨_,((((((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).seq f26).seq f27).seq f28).seq f29).relax (by decide) (by decide),e29⟩


theorem side_correct {right : Bool} (room : Room N m) (hx : s 59 = x)
    (hi : s 53 = i) (hk : s 52 = k) (hp : s 51 = height n x i)
    (hq : s 50 = height n x k) (hc : s 49 = capLine n i k) (hr : s 37 = k-i+1)
    (hnN : n ≤ N) (hxN : x ≤ N) (hik : i ≤ k) (hkN : k < N)
    (ha : CutSpec right n x i k a) :
    Gives m (Inner.search (sideProbe right)) s 36 31 a (320*ticks N^2) := by
  refine inner_time (T := 29) room ?_ (hr.symm ▸ ha.1) (by omega)
    (by have := ticks_pos N; omega)
  intro t hu ho hd hd'
  rw [hr] at hd'
  obtain ⟨z,hz,he⟩ := sideProbe_correct right room ((hu 59 (by decide)).trans hx)
    ((hu 53 (by decide)).trans hi) ((hu 52 (by decide)).trans hk)
    ((hu 51 (by decide)).trans hp) ((hu 50 (by decide)).trans hq)
    ((hu 49 (by decide)).trans hc) ho rfl hnN hxN hik hkN hd'
  exact probe_done hz he ((sideValue_zero ..).trans (ha.2 _ hd hd')) le_rfl

end Astra289113.Ram

namespace Astra289113.Ram

variable {s : Mem} {n x L N m i k t : ℕ}

def heightProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .mul 9 60 59))
    (.one (.calc .sub 8 59 38)))
    (.one (.calc .mul 7 9 8)))
    (.one (.calc .mul 6 59 59)))
    (.one (.calc .mul 5 6 59)))
    (.one (.calc .div 4 7 5)))
    (.one (.calc .add 3 4 57)))

set_option maxHeartbeats 2000000 in
theorem heightProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (ho : s 57 = 1) (ht : s 38 = t) (hnN : n ≤ N) (hxN : x ≤ N) :
    Gives m heightProg s 9 3 (height n x t) 7 := by
  have bn := Fits.atom hnN
  have bx := Fits.atom hxN
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have b1 := bn.mul bx
  obtain ⟨s1,f1,e1⟩ := calcVal .mul 9 hn hx (room.ok b1 (by decide))
  change s1 9 = n * x at e1
  have b2 := bx.sub t
  obtain ⟨s2,f2,e2⟩ := calcVal .sub 8 (f1.keep hx (by decide)) (f1.keep ht (by decide)) (room.ok b2 (by decide))
  change s2 8 = x - t at e2
  have b3 := b1.mul b2
  obtain ⟨s3,f3,e3⟩ := calcVal .mul 7 (f2.keep e1 (by decide)) e2 (room.ok b3 (by decide))
  change s3 7 = (n * x) * (x - t) at e3
  have b4 := bx.mul bx
  obtain ⟨s4,f4,e4⟩ := calcVal .mul 6 (((f1.seq f2).seq f3).keep hx (by decide)) (((f1.seq f2).seq f3).keep hx (by decide)) (room.ok b4 (by decide))
  change s4 6 = x * x at e4
  have b5 := b4.mul bx
  obtain ⟨s5,f5,e5⟩ := calcVal .mul 5 e4 ((((f1.seq f2).seq f3).seq f4).keep hx (by decide)) (room.ok b5 (by decide))
  change s5 5 = (x * x) * x at e5
  have b6 := b3.div ((x * x) * x)
  obtain ⟨s6,f6,e6⟩ := calcVal .div 4 ((f4.seq f5).keep e3 (by decide)) e5 (room.ok b6 (by decide))
  change s6 4 = ((n * x) * (x - t)) / ((x * x) * x) at e6
  have b7 := b6.add bo room.two
  obtain ⟨s7,f7,e7⟩ := calcVal .add 3 e6 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep ho (by decide)) (room.ok b7 (by decide))
  change s7 3 = (((n * x) * (x - t)) / ((x * x) * x)) + 1 at e7
  rw [height,line,tangent,add_zero,show x^3=x*x*x by ring]
  exact ⟨_,((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).relax (by decide) le_rfl,e7⟩

def correctProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .div 38 53 57))
    heightProg)
    (.one (.calc .div 51 3 57)))
    (.one (.calc .div 38 52 57)))
    heightProg)
    (.one (.calc .div 50 3 57)))
    (.one (.calc .sub 48 52 53)))
    (.one (.calc .sub 47 57 48)))
    (.one (.calc .add 46 48 47)))
    (.one (.calc .mul 45 46 60)))
    (.one (.calc .div 49 45 57)))
    (.one (.calc .sub 39 52 53)))
    (.one (.calc .add 37 39 57)))
    (Inner.search (sideProbe false)))
    (.one (.calc .add 36 53 31)))
    countProg)
    (.one (.calc .div 44 12 57)))
    (.one (.calc .sub 39 52 53)))
    (.one (.calc .add 37 39 57)))
    (Inner.search (sideProbe true)))
    (.one (.calc .add 36 53 31)))
    countProg)
    (.one (.calc .div 43 12 57)))
    (.one (.calc .sub 42 43 44)))
    (.one (.calc .sub 41 55 42)))
    (.one (.calc .add 40 56 41)))

set_option maxHeartbeats 6000000 in
theorem correctProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (hl : s 58 = L) (ho : s 57 = 1)
    (hf : s 56 = baseLine n x L) (hd : s 55 = cnt n x L L)
    (hi : s 53 = i) (hk : s 52 = k)
    (hnN : n ≤ N) (hxN : x ≤ N) (hp : 0 < x) (hL : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hik : i ≤ k) (hkl : k < L) (si : strip n x L i) (sk : strip n x L k)
    (ends : ∀ t, t < L → strip n x L t → i ≤ t ∧ t ≤ k) :
    Gives m correctProg s 51 40 (total n x L) (1300*ticks N^2) := by
  have bn := Fits.atom hnN
  have bl := Fits.atom (hL.trans hxN)
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have bd := Fits.atom ((cnt_le n x L L).trans (hL.trans hxN))
  have hiN := (hik.trans hkl.le).trans (hL.trans hxN)
  have hkN := hkl.trans_le (hL.trans hxN)
  have bi := Fits.atom hiN
  have bk := Fits.atom hkN.le
  have bf := line_fit room hnN hxN (hL.trans hxN) (show Fits N 3 0 from Nat.zero_le _)
  obtain ⟨a,ha⟩ : ∃ a, CutSpec false n x i k a := side_cut false n x i k
  obtain ⟨b,hb⟩ : ∃ b, CutSpec true n x i k b := side_cut true n x i k
  have haL : i+a ≤ L := by have := ha.1; omega
  have hbL : i+b ≤ L := by have := hb.1; omega
  obtain ⟨s1,f1,e1⟩ := copyVal 38 hi ho (room.ok bi (by decide))
  obtain ⟨s2,f2,e2⟩ := heightProg_correct room (f1.keep hn (by decide)) (f1.keep hx (by decide)) (f1.keep ho (by decide)) e1 hnN hxN
  obtain ⟨s3,f3,e3⟩ := copyVal 51 e2 ((f1.seq f2).keep ho (by decide)) (room.ok (height_fit room hnN hxN i) (by decide))
  obtain ⟨s4,f4,e4⟩ := copyVal 38 (((f1.seq f2).seq f3).keep hk (by decide)) (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok bk (by decide))
  obtain ⟨s5,f5,e5⟩ := heightProg_correct room ((((f1.seq f2).seq f3).seq f4).keep hn (by decide)) ((((f1.seq f2).seq f3).seq f4).keep hx (by decide)) ((((f1.seq f2).seq f3).seq f4).keep ho (by decide)) e4 hnN hxN
  obtain ⟨s6,f6,e6⟩ := copyVal 50 e5 (((((f1.seq f2).seq f3).seq f4).seq f5).keep ho (by decide)) (room.ok (height_fit room hnN hxN k) (by decide))
  have b7 := bk.sub i
  obtain ⟨s7,f7,e7⟩ := calcVal .sub 48 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hk (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hi (by decide)) (room.ok b7 (by decide))
  change s7 48 = k - i at e7
  have b8 := bo.sub (k - i)
  obtain ⟨s8,f8,e8⟩ := calcVal .sub 47 (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) e7 (room.ok b8 (by decide))
  change s8 47 = 1 - (k - i) at e8
  have b9 := b7.add b8 room.two
  obtain ⟨s9,f9,e9⟩ := calcVal .add 46 (f8.keep e7 (by decide)) e8 (room.ok b9 (by decide))
  change s9 46 = (k - i) + (1 - (k - i)) at e9
  have b10 := b9.mul bn
  obtain ⟨s10,f10,e10⟩ := calcVal .mul 45 e9 (((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).keep hn (by decide)) (room.ok b10 (by decide))
  change s10 45 = ((k - i) + (1 - (k - i))) * n at e10
  obtain ⟨s11,f11,e11⟩ := copyVal 49 e10 ((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).keep ho (by decide)) (room.ok b10 (by decide))
  have b12 := bk.sub i
  obtain ⟨s12,f12,e12⟩ := calcVal .sub 39 (((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).keep hk (by decide)) (((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).keep hi (by decide)) (room.ok b12 (by decide))
  change s12 39 = k - i at e12
  have b13 := b12.add bo room.two
  obtain ⟨s13,f13,e13⟩ := calcVal .add 37 e12 ((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).keep ho (by decide)) (room.ok b13 (by decide))
  change s13 37 = (k - i) + 1 at e13
  obtain ⟨s14,f14,e14⟩ := side_correct room (((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).keep hx (by decide)) (((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).keep hi (by decide)) (((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).keep hk (by decide)) ((((((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).keep e3 (by decide)) (((((((f7.seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).keep e6 (by decide)) ((f12.seq f13).keep e11 (by decide)) e13 hnN hxN hik hkN ha
  obtain ⟨s15,f15,e15⟩ := calcVal .add 36 ((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).keep hi (by decide)) e14 (room.ok (Fits.atom ((haL.trans hL).trans hxN)) (by decide))
  change s15 36 = i + a at e15
  obtain ⟨s16,f16,e16⟩ := countProg_correct room (((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).keep hn (by decide)) (((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).keep hx (by decide)) (((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).keep hl (by decide)) (((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).keep ho (by decide)) e15 hnN hxN hp hL hc haL
  have baC := Fits.atom ((cnt_le n x L (i+a)).trans ((haL.trans hL).trans hxN))
  obtain ⟨s17,f17,e17⟩ := copyVal 44 e16 ((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).keep ho (by decide)) (room.ok baC (by decide))
  have b18 := bk.sub i
  obtain ⟨s18,f18,e18⟩ := calcVal .sub 39 (((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).keep hk (by decide)) (((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).keep hi (by decide)) (room.ok b18 (by decide))
  change s18 39 = k - i at e18
  have b19 := b18.add bo room.two
  obtain ⟨s19,f19,e19⟩ := calcVal .add 37 e18 ((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).keep ho (by decide)) (room.ok b19 (by decide))
  change s19 37 = (k - i) + 1 at e19
  obtain ⟨s20,f20,e20⟩ := side_correct room (((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep hx (by decide)) (((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep hi (by decide)) (((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep hk (by decide)) ((((((((((((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep e3 (by decide)) (((((((((((((f7.seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep e6 (by decide)) ((((((((f12.seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep e11 (by decide)) e19 hnN hxN hik hkN hb
  obtain ⟨s21,f21,e21⟩ := calcVal .add 36 ((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).keep hi (by decide)) e20 (room.ok (Fits.atom ((hbL.trans hL).trans hxN)) (by decide))
  change s21 36 = i + b at e21
  obtain ⟨s22,f22,e22⟩ := countProg_correct room (((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).keep hn (by decide)) (((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).keep hx (by decide)) (((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).keep hl (by decide)) (((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).keep ho (by decide)) e21 hnN hxN hp hL hc hbL
  have bbC := Fits.atom ((cnt_le n x L (i+b)).trans ((hbL.trans hL).trans hxN))
  obtain ⟨s23,f23,e23⟩ := copyVal 43 e22 ((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).keep ho (by decide)) (room.ok bbC (by decide))
  have b24 := bbC.sub (cnt n x L (i+a))
  obtain ⟨s24,f24,e24⟩ := calcVal .sub 42 e23 ((((((f18.seq f19).seq f20).seq f21).seq f22).seq f23).keep e17 (by decide)) (room.ok b24 (by decide))
  change s24 42 = (cnt n x L (i+b)) - (cnt n x L (i+a)) at e24
  have b25 := bd.sub ((cnt n x L (i+b)) - (cnt n x L (i+a)))
  obtain ⟨s25,f25,e25⟩ := calcVal .sub 41 ((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).keep hd (by decide)) e24 (room.ok b25 (by decide))
  change s25 41 = (cnt n x L L) - ((cnt n x L (i+b)) - (cnt n x L (i+a))) at e25
  have b26 := bf.add b25 room.two
  obtain ⟨s26,f26,e26⟩ := calcVal .add 40 (((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).keep hf (by decide)) e25 (room.ok b26 (by decide))
  change s26 40 = (baseLine n x L) + ((cnt n x L L) - ((cnt n x L (i+b)) - (cnt n x L (i+a)))) at e26
  rw [block_formula hp hL hc hik hkl si sk ends ha hb]
  exact ⟨_,(((((((((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).seq f21).seq f22).seq f23).seq f24).seq f25).seq f26).relax (by decide) (by nlinarith only [ticks_pos N]),e26⟩

def occupiedProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.set 38 0))
    (.one (.calc .div 37 58 57)))
    (Inner.search rankProbe))
    (.one (.calc .div 53 31 57)))
    (.one (.calc .sub 38 55 57)))
    (.one (.calc .div 37 58 57)))
    (Inner.search rankProbe))
    (.one (.calc .div 52 31 57)))
    correctProg)

set_option maxHeartbeats 2000000 in
theorem occupiedProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (hl : s 58 = L) (ho : s 57 = 1)
    (hf : s 56 = baseLine n x L) (hd : s 55 = cnt n x L L)
    (hnN : n ≤ N) (hxN : x ≤ N) (hp : 0 < x) (hL : L ≤ x) (hc : n*L^3 ≤ x^3)
    (hpos : 0 < cnt n x L L) :
    Gives m occupiedProg s 53 40 (total n x L) (2000*ticks N^2) := by
  have bn := Fits.atom hnN
  have bl := Fits.atom (hL.trans hxN)
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have bd := Fits.atom ((cnt_le n x L L).trans (hL.trans hxN))
  obtain ⟨i,k,hik,hkl,si,sk,ends,hs,ht⟩ := ends_spec hpos
  have bi := Fits.atom ((hik.trans hkl.le).trans (hL.trans hxN))
  have bk := Fits.atom (hkl.le.trans (hL.trans hxN))
  have b1 := Fits.atom (show 0 ≤ N by have := room.big; omega)
  obtain ⟨s1,f1,e1⟩ := lit s 38 (v := 0) (room.ok b1 (by decide))
  obtain ⟨s2,f2,e2⟩ := copyVal 37 (f1.keep hl (by decide)) (f1.keep ho (by decide)) (room.ok bl (by decide))
  obtain ⟨s3,f3,e3⟩ := rank_correct room ((f1.seq f2).keep hn (by decide)) ((f1.seq f2).keep hx (by decide)) ((f1.seq f2).keep hl (by decide)) ((f1.seq f2).keep ho (by decide)) e2 (f2.keep e1 (by decide)) hnN hxN hp hL hc (hik.trans hkl.le) hs
  obtain ⟨s4,f4,e4⟩ := copyVal 53 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok bi (by decide))
  have b5 := bd.sub 1
  obtain ⟨s5,f5,e5⟩ := calcVal .sub 38 ((((f1.seq f2).seq f3).seq f4).keep hd (by decide)) ((((f1.seq f2).seq f3).seq f4).keep ho (by decide)) (room.ok b5 (by decide))
  change s5 38 = (cnt n x L L) - 1 at e5
  obtain ⟨s6,f6,e6⟩ := copyVal 37 (((((f1.seq f2).seq f3).seq f4).seq f5).keep hl (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep ho (by decide)) (room.ok bl (by decide))
  obtain ⟨s7,f7,e7⟩ := rank_correct room ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hn (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hx (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hl (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep ho (by decide)) e6 (f6.keep e5 (by decide)) hnN hxN hp hL hc hkl.le ht
  obtain ⟨s8,f8,e8⟩ := copyVal 52 e7 (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (room.ok bk (by decide))
  obtain ⟨s9,f9,e9⟩ := correctProg_correct room ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hn (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hx (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hl (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep ho (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hf (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hd (by decide)) ((((f5.seq f6).seq f7).seq f8).keep e4 (by decide)) e8 hnN hxN hp hL hc hik hkl si sk ends
  exact ⟨_,((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).relax (by decide) (by nlinarith only [ticks_pos N]),e9⟩

def stripProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .div 36 58 57))
    (.one (.set 10 0)))
    lineProg)
    (.one (.calc .div 56 4 57)))
    (.one (.calc .div 36 58 57)))
    countProg)
    (.one (.calc .div 55 12 57)))
    (.branch 55 occupiedProg (.one (.calc .div 40 56 57))))

set_option maxHeartbeats 2000000 in
theorem stripProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (hl : s 58 = L) (ho : s 57 = 1)
    (hnN : n ≤ N) (hxN : x ≤ N) (hp : 0 < x) (hL : L ≤ x) (hc : n*L^3 ≤ x^3) :
    Gives m stripProg s 56 40 (total n x L) (2500*ticks N^2) := by
  have bl := Fits.atom (hL.trans hxN)
  have bd := Fits.atom ((cnt_le n x L L).trans (hL.trans hxN))
  have bz : Fits N 3 0 := Nat.zero_le _
  have bf := line_fit room hnN hxN (hL.trans hxN) bz
  obtain ⟨s1,f1,e1⟩ := copyVal 36 hl ho (room.ok bl (by decide))
  have b2 := Fits.atom (show 0 ≤ N by have := room.big; omega)
  obtain ⟨s2,f2,e2⟩ := lit s1 10 (v := 0) (room.ok b2 (by decide))
  obtain ⟨s3,f3,e3⟩ := lineProg_correct room ((f1.seq f2).keep hn (by decide)) ((f1.seq f2).keep hx (by decide)) ((f1.seq f2).keep ho (by decide)) (f2.keep e1 (by decide)) e2 hnN hxN (hL.trans hxN) bz
  obtain ⟨s4,f4,e4⟩ := copyVal 56 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok bf (by decide))
  obtain ⟨s5,f5,e5⟩ := copyVal 36 ((((f1.seq f2).seq f3).seq f4).keep hl (by decide)) ((((f1.seq f2).seq f3).seq f4).keep ho (by decide)) (room.ok bl (by decide))
  obtain ⟨s6,f6,e6⟩ := countProg_correct room (((((f1.seq f2).seq f3).seq f4).seq f5).keep hn (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep hx (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep hl (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep ho (by decide)) e5 hnN hxN hp hL hc le_rfl
  obtain ⟨s7,f7,e7⟩ := copyVal 55 e6 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep ho (by decide)) (room.ok bd (by decide))
  have last : Gives m (.branch 55 occupiedProg (.one (.calc .div 40 56 57))) s7
      53 40 (total n x L) (2000*ticks N^2+2) := by
    by_cases h : cnt n x L L = 0
    · rw [empty_formula hp hL hc h]
      apply Gives.no (e7.trans h)
      exact (copyVal 40 (((f5.seq f6).seq f7).keep e4 (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (room.ok bf (by decide))).relax
        (by decide) (by nlinarith only [ticks_pos N])
    · exact Gives.yes (e7.trans_ne h) (occupiedProg_correct room (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep hn (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep hx (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep hl (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (((f5.seq f6).seq f7).keep e4 (by decide)) e7
        hnN hxN hp hL hc (Nat.pos_of_ne_zero h))
  exact (last.pre ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7)).relax (by decide) (by nlinarith only [ticks_pos N])


def blockProg := Cmd.seq (.one (.calc .sub 39 58 57))
  (.branch 39 stripProg (.one (.calc .div 40 60 59)))

theorem blockProg_correct (room : Room N m) (hn : s 60 = n) (hx : s 59 = x)
    (hl : s 58 = L) (ho : s 57 = 1)
    (hnN : n ≤ N) (hxN : x ≤ N) (hp : 0 < x) (hL : L ≤ x) (hlp : 0 < L)
    (hc : 1 < L → n*L^3 ≤ x^3) :
    Gives m blockProg s 56 40 (total n x L) (2600*ticks N^2) := by
  obtain ⟨z,hz,he⟩ := calcVal .sub 39 hl ho
    (room.ok ((Fits.atom (hL.trans hxN)).sub 1) (by decide))
  change z 39 = L-1 at he
  have last : Gives m (.branch 39 stripProg (.one (.calc .div 40 60 59))) z
      56 40 (total n x L) (2500*ticks N^2+2) := by
    by_cases h : 1 < L
    · exact Gives.yes (by omega) (stripProg_correct room (hz.keep hn (by decide))
        (hz.keep hx (by decide)) (hz.keep hl (by decide)) (hz.keep ho (by decide))
        hnN hxN hp hL (hc h))
    · rw [show L = 1 by omega, total,Finset.sum_range_one,Nat.add_zero]
      apply Gives.no (by omega)
      exact (calcVal .div 40 (hz.keep hn (by decide)) (hz.keep hx (by decide))
        (room.ok ((Fits.atom hnN).div x) (by decide))).relax (by decide)
        (by nlinarith only [ticks_pos N])
  exact (last.pre hz).relax (by decide) (by nlinarith only [ticks_pos N])

end Astra289113.Ram

namespace Astra289113
open Finset Ram

def chunk (r z j : ℕ) := min (max 1 ((j+1)/z)) (r-j)
def chargeCol (r z i : ℕ) := (4*z*(r+1))/i
def remaining (r z j : ℕ) :=
  (∑ i ∈ Ioc j r, chargeCol r z i)/(r+1) + if j < r then 1 else 0
def partialD (n j : ℕ) := ∑ i ∈ Ioc 0 j, n/i

variable {n r z j : ℕ}

theorem chunk_bounds (hj : j < r) (_hz : 0 < z) :
    0 < chunk r z j ∧ chunk r z j ≤ j+1 ∧ j+chunk r z j ≤ r := by
  have := Nat.div_le_self (j+1) z
  unfold chunk
  omega

theorem chunk_cube (hn : n ≤ z^3) (h : 1 < chunk r z j) :
    n * chunk r z j ^ 3 ≤ (j+1)^3 := by
  have hq : chunk r z j ≤ (j+1)/z := by unfold chunk at *; omega
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left z hq).trans (Nat.mul_div_le _ _)) _

theorem cost_start (r z : ℕ) (hz : 0 < z) : remaining r z 0 ≤ 5*z*ticks r := by
  have he := dyadic_sum (chargeCol r z) (Z := 4*z*(r+1)) (Y := r) Nat.lt_log2_self
    (fun d _ => Nat.mul_div_le _ _)
  have h := Nat.div_le_div_right (c := r+1) he
  rw [← mul_assoc,Nat.mul_div_cancel _ (Nat.succ_pos _)] at h
  have hp := Nat.mul_pos hz (ticks_pos r)
  unfold remaining; unfold ticks at *
  split <;> nlinarith

theorem charge_block (hj : j < r) (hz : 0 < z) (he : j+chunk r z j < r) :
    r+1 ≤ ∑ i ∈ Ioc j (j+chunk r z j), chargeCol r z i := by
  let L := chunk r z j
  have hl : 0 < L := (chunk_bounds hj hz).1
  have hle : L ≤ j+1 := (chunk_bounds hj hz).2.1
  have hq : (j+1)/z ≤ L := by unfold L chunk at *; omega
  have h10 : j+1 < (L+1)*z := (Nat.div_lt_iff_lt_mul hz).mp (by omega)
  have h12 : j+L ≤ 2*z*L := by
    have h13 := Nat.mul_le_mul_left (L-1) (show 1 ≤ z from hz)
    rw [mul_one,Nat.sub_mul,one_mul] at h13
    have h14 := Nat.le_mul_of_pos_left z hl
    rw [add_mul,one_mul] at h10
    rw [mul_comm L] at h13 h14 h10
    rw [mul_assoc]
    omega
  let f := chargeCol r z (j+L)
  have h3 : (r+1) ≤ L*f := by
    have h4 : 4*z*(r+1) < (f+1)*(j+L) := (Nat.div_lt_iff_lt_mul (by omega)).mp
      (show (4*z*(r+1))/(j+L) < f+1 by exact Nat.lt_succ_self f)
    have hm := h4.trans_le (Nat.mul_le_mul_left _ h12)
    have h14 : 2*z*(2*(r+1)) < 2*z*((f+1)*L) := by linear_combination hm
    have h15 := Nat.lt_of_mul_lt_mul_left h14
    rw [add_mul,one_mul,mul_comm f] at h15
    change j+L < r at he
    omega
  have hsum : ∑ _i ∈ Ioc j (j+L), f ≤ ∑ i ∈ Ioc j (j+L), chargeCol r z i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,hile⟩ := mem_Ioc.mp hi
    exact Nat.div_le_div_left hile (by omega)
  rw [sum_const,Nat.card_Ioc,smul_eq_mul,Nat.add_sub_cancel_left] at hsum
  exact h3.trans hsum

theorem cost_down (hj : j < r) (hz : 0 < z) :
    remaining r z (j+chunk r z j) < remaining r z j := by
  obtain ⟨hl,_,hr⟩ := chunk_bounds hj hz
  unfold remaining
  rw [if_pos hj, ← sum_Ioc_consecutive _ (Nat.le_add_right j _) hr]
  split
  next h =>
    have hb := charge_block hj hz h
    have hh := Nat.div_le_div_right (c := r+1)
      (Nat.add_le_add_right hb (∑ i ∈ Ioc (j+chunk r z j) r, chargeCol r z i))
    rw [add_comm (r+1),Nat.add_div_right _ (Nat.succ_pos _)] at hh
    simp only [Nat.succ_eq_add_one] at hh
    omega
  next h =>
    have := Nat.div_le_div_right (c := r+1)
      (Nat.le_add_left (∑ i ∈ Ioc (j+chunk r z j) r, chargeCol r z i)
        (∑ i ∈ Ioc j (j+chunk r z j), chargeCol r z i))
    omega

theorem partialD_add (n j L : ℕ) :
    partialD n (j+L) = partialD n j + total n (j+1) L := by
  rw [partialD,partialD,← sum_Ioc_consecutive _ (Nat.zero_le j) (Nat.le_add_right j _)]
  congr 1
  unfold total
  symm
  refine sum_bij' (fun i _ => j+1+i) (fun i _ => i-(j+1)) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range,mem_Ioc] at hi ⊢; omega
  · intro i hi; simp only [mem_range,mem_Ioc] at hi ⊢; omega
  · intro i _; exact Nat.add_sub_cancel_left _ _
  · intro i hi; exact Nat.add_sub_of_le (mem_Ioc.mp hi).1
  · intro i _; rfl

theorem partialD_bound (n j : ℕ) : partialD n j ≤ j*n := by
  refine (sum_le_sum (s := Ioc 0 j) (fun i _ => Nat.div_le_self n i)).trans ?_
  simp

theorem D_cast (n : ℕ) : D n = ((2*partialD n n.sqrt - n.sqrt*n.sqrt : ℕ) : ℤ) := by
  rw [D_split]
  have he : ((partialD n n.sqrt : ℕ) : ℤ) = ∑ i ∈ Ioc 0 n.sqrt, ((n/i : ℕ) : ℤ) := by
    simp [partialD]
  have h : 0 ≤ D n := by unfold D; positivity
  rw [D_split,← he,sq] at h
  rw [← he,sq]
  omega

end Astra289113

namespace Astra289113.Ram

variable {s : Mem} {n m N k r o : ℕ}

theorem root_frame (room : Room N m) (hn : s 0 = n) (hk : s 1 = k)
    (hnN : n ≤ N) (hk0 : k ≠ 0) (hkm : k < m) :
    Gives m rootProg s 20 11 (Nat.nthRoot k n) (6+ticks N*(6*k+14)) := by
  have h := (Fits.atom hnN).add (Fits.atom room.two) room.two
  have hm : (s 0+2)^2 < m := by rw [hn,sq]; exact room.ok (h.mul h) (by decide)
  obtain ⟨t,i,hi,⟨he,hf⟩,hit⟩ := root_correct (hk.trans_ne hk0) (hk.trans_lt hkm) hm
  rw [hn,hk] at he hit
  rw [show 3+(6*k+5+4)+2 = 6*k+14 by omega] at hit
  have ht := Nat.mul_le_mul_right (6*k+14) (ticks_le hnN)
  unfold ticks at *
  exact ⟨t,⟨_,hi,by omega,fun j hj => hf j (by omega)⟩,he⟩

def constRoot (r o k : ℕ) : Cmd :=
  .seq (.seq (.one (.set 1 k)) (.one (.calc .div 0 r o))) rootProg

theorem constRoot_correct (room : Room N m) (hn : s r = n) (ho : s o = 1)
    (hr : 1 < r) (ho' : 1 < o) (hnN : n ≤ N) (hk : 0 < k) (hk' : k ≤ 15) :
    Gives m (constRoot r o k) s 20 11 (Nat.nthRoot k n) (112*ticks N) := by
  have hkm : k < m := room.ok (i := 2) (hk'.trans ((show 15 ≤ 5^2 by decide).trans
    (Nat.pow_le_pow_left room.big 2))) (by decide)
  obtain ⟨t,ft,ht⟩ := lit s 1 hkm
  obtain ⟨u,fu,hu⟩ := copyVal 0 (ft.keep hn hr) (ft.keep ho ho')
    (room.ok (Fits.atom hnN) (by decide))
  have h := root_frame room hu (fu.keep ht (by decide)) hnN hk.ne' hkm
  exact (h.pre (ft.seq fu)).relax (by decide) (by nlinarith only [hk',ticks_pos N])

theorem constSqrt_correct (room : Room N m) (hn : s r = n) (ho : s o = 1)
    (hr : 1 < r) (ho' : 1 < o) (hnN : n ≤ N) :
    Gives m (constRoot r o 2) s 20 11 n.sqrt (112*ticks N) := by
  have he : Nat.nthRoot 2 n = n.sqrt := by
    apply eq_of_forall_le_iff
    intro i
    rw [Nat.le_nthRoot_iff (by decide),Nat.le_sqrt,sq]
  rw [← he]
  exact constRoot_correct room hn ho hr ho' hnN (by decide) (by decide)

end Astra289113.Ram

namespace Astra289113.Ram

variable {s : Mem} {n r z j N m L : ℕ}

def advance : List Act :=
  [.calc .add 62 62 58, .calc .add 61 61 40, .calc .sub 60 64 62]

theorem advance_spec (room : Room N m) (hn : n ≤ N) (hr : r ≤ N)
    (hjr : j+L ≤ r) (he : s 64 = r) (hj : s 62 = j) (hs : s 61 = partialD n j)
    (hl : s 58 = L) (hv : s 40 = total n (j+1) L) :
    ∃ t, Frame m (block advance) s t 62 3 ∧ t 62 = j+L ∧
      t 61 = partialD n (j+L) ∧ t 60 = r-(j+L) := by
  have hf : Fits N 2 (partialD n (j+L)) :=
    (partialD_bound _ _).trans ((Fits.atom (hjr.trans hr)).mul (Fits.atom hn))
  have h1 := Nat.mod_eq_of_lt (room.ok (Fits.atom (hjr.trans hr)) (by decide))
  have h2 := Nat.mod_eq_of_lt (room.ok hf (by decide))
  have h3 := Nat.mod_eq_of_lt (room.ok ((Fits.atom hr).sub (j+L)) (by decide))
  rw [partialD_add] at h2 ⊢
  refine ⟨_,⟨_,run_block advance _ _,le_rfl,fun k hk =>
    unchanged_block (lo := 0) (hi := 63) (l := advance) (by simp [advance,Act.dst]) k
      (by omega)⟩,?_⟩
  simp [advance,eval,Act.exec,Act.dst,Act.val,OMA.S_mo_289113.Op.eval,he,hj,hs,hl,hv,h1,h2,h3]

def divisorBody : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .div 60 65 66))
    (.one (.calc .add 59 62 66)))
    (.one (.calc .div 56 59 63)))
    (.one (.calc .sub 55 66 56)))
    (.one (.calc .add 54 56 55)))
    (.one (.calc .sub 53 64 62)))
    (.one (.calc .sub 52 54 53)))
    (.one (.calc .sub 58 54 52)))
    (.one (.calc .div 57 66 66)))
    blockProg)
    (block advance))

set_option maxHeartbeats 3000000 in
theorem divisor_step (room : Room N m) (hnN : n ≤ N) (hrN : r ≤ N) (hnz : n ≤ z^3)
    (hp : 0 < z) (hjr : j < r) (ho : s 66 = 1) (hn : s 65 = n) (hr : s 64 = r)
    (hz : s 63 = z) (hj : s 62 = j) (hs : s 61 = partialD n j) :
    ∃ t, Frame m divisorBody s t 62 (2700*ticks N^2) ∧ t 62 = j+chunk r z j ∧
      t 61 = partialD n (j+chunk r z j) ∧ t 60 = r-(j+chunk r z j) := by
  have bn := Fits.atom hnN
  have br := Fits.atom hrN
  have bj := Fits.atom (hjr.le.trans hrN)
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have hxN := hjr.trans_le hrN
  obtain ⟨hlp,hlx,hlr⟩ := chunk_bounds hjr hp
  obtain ⟨s1,f1,e1⟩ := copyVal 60 hn ho (room.ok bn (by decide))
  have b2 := bj.add bo room.two
  obtain ⟨s2,f2,e2⟩ := calcVal .add 59 (f1.keep hj (by decide)) (f1.keep ho (by decide)) (room.ok b2 (by decide))
  change s2 59 = j + 1 at e2
  have b3 := b2.div z
  obtain ⟨s3,f3,e3⟩ := calcVal .div 56 e2 ((f1.seq f2).keep hz (by decide)) (room.ok b3 (by decide))
  change s3 56 = (j + 1) / z at e3
  have b4 := bo.sub ((j + 1) / z)
  obtain ⟨s4,f4,e4⟩ := calcVal .sub 55 (((f1.seq f2).seq f3).keep ho (by decide)) e3 (room.ok b4 (by decide))
  change s4 55 = 1 - ((j + 1) / z) at e4
  have b5 := b3.add b4 room.two
  obtain ⟨s5,f5,e5⟩ := calcVal .add 54 (f4.keep e3 (by decide)) e4 (room.ok b5 (by decide))
  change s5 54 = ((j + 1) / z) + (1 - ((j + 1) / z)) at e5
  have b6 := br.sub j
  obtain ⟨s6,f6,e6⟩ := calcVal .sub 53 (((((f1.seq f2).seq f3).seq f4).seq f5).keep hr (by decide)) (((((f1.seq f2).seq f3).seq f4).seq f5).keep hj (by decide)) (room.ok b6 (by decide))
  change s6 53 = r - j at e6
  have b7 := b5.sub (r - j)
  obtain ⟨s7,f7,e7⟩ := calcVal .sub 52 (f6.keep e5 (by decide)) e6 (room.ok b7 (by decide))
  change s7 52 = (((j + 1) / z) + (1 - ((j + 1) / z))) - (r - j) at e7
  have b8 := b5.sub ((((j + 1) / z) + (1 - ((j + 1) / z))) - (r - j))
  obtain ⟨s8,f8,e8⟩ := calcVal .sub 58 ((f6.seq f7).keep e5 (by decide)) e7 (room.ok b8 (by decide))
  change s8 58 = (((j + 1) / z) + (1 - ((j + 1) / z))) - ((((j + 1) / z) + (1 - ((j + 1) / z))) - (r - j)) at e8
  have hlen : s8 58 = chunk r z j := by unfold chunk; omega
  obtain ⟨s9,f9,e9⟩ := copyVal 57 ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep ho (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep ho (by decide)) (room.ok bo (by decide))
  obtain ⟨s10,f10,e10⟩ := blockProg_correct room ((((((((f2.seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).keep e1 (by decide)) (((((((f3.seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).keep e2 (by decide)) (f9.keep hlen (by decide)) e9 hnN hxN (Nat.succ_pos j) hlx hlp (chunk_cube hnz)
  obtain ⟨t,ht,et⟩ := advance_spec room hnN hrN hlr ((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).keep hr (by decide)) ((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).keep hj (by decide)) ((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).keep hs (by decide)) ((f9.seq f10).keep hlen (by decide)) e10
  exact ⟨_,((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq ht).relax (by decide) (by nlinarith only [ticks_pos N]),et⟩


theorem divisor_loop (room : Room N m) (hnN : n ≤ N) (hrN : r ≤ N) (hnz : n ≤ z^3)
    (hp : 0 < z) (hjr : j ≤ r) (ho : s 66 = 1) (hn : s 65 = n) (hr : s 64 = r)
    (hz : s 63 = z) (hj : s 62 = j) (hs : s 61 = partialD n j) (hg : s 60 = r-j) :
    Gives m (.loop 60 divisorBody) s 62 61 (partialD n r)
      (remaining r z j * (2700*ticks N^2+2)+1) := by
  generalize hf : remaining r z j = f
  induction f using Nat.strong_induction_on generalizing j s with
  | h f ih =>
    rcases hjr.eq_or_lt with eq|lt
    · rw [eq] at hg hs
      rw [Nat.sub_self] at hg
      exact ⟨s,⟨_,.stop hg,by omega,fun _ _ => rfl⟩,hs⟩
    obtain ⟨t,ht,htj,hts,htg⟩ := divisor_step room hnN hrN hnz hp lt ho hn hr hz hj hs
    have hd := cost_down lt hp
    rw [hf] at hd
    obtain ⟨u,⟨l,hl,hl',hu⟩,he⟩ := ih _ hd (chunk_bounds lt hp).2.2
      (ht.keep ho (by decide)) (ht.keep hn (by decide)) (ht.keep hr (by decide))
      (ht.keep hz (by decide)) htj hts htg rfl
    obtain ⟨o,ho',ho'',ht'⟩ := ht
    refine ⟨u,⟨_,.next (by omega : s 60 ≠ 0) ho' hl,?_,
      fun a ha => (hu _ ha).trans (ht' _ ha)⟩,he⟩
    have := Nat.mul_le_mul_right (2700*ticks N^2+2) hd
    rw [Nat.succ_mul] at this
    omega

end Astra289113.Ram


namespace Astra289113.Ram

def divisorValue (n : ℕ) := 2*partialD n n.sqrt - n.sqrt*n.sqrt
def divisorTime (n N : ℕ) := 15000*(Nat.nthRoot 3 n+1)*ticks N^3

theorem divisor_cast (n : ℕ) : (divisorValue n : ℤ) = D n := (D_cast n).symm

theorem divisor_fit {n N : ℕ} (hN : 2 ≤ N) (hn : n ≤ N) :
    Fits N 3 (divisorValue n) := by
  have hf : Fits N 2 (partialD n n.sqrt) :=
    (partialD_bound _ _).trans ((Fits.atom ((Nat.sqrt_le_self n).trans hn)).mul (Fits.atom hn))
  exact ((Fits.atom hN).mul hf).sub _

def divisorProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (constRoot 65 66 2)
    (.one (.calc .div 64 11 66)))
    (constRoot 65 66 3))
    (.one (.calc .add 63 11 66)))
    (.one (.set 62 0)))
    (.one (.set 61 0)))
    (.one (.calc .div 60 64 66)))
    (.loop 60 divisorBody))
    (.one (.calc .mul 59 64 64)))
    (.one (.calc .add 58 61 61)))
    (.one (.calc .sub 57 58 59)))

set_option maxHeartbeats 2000000 in
theorem divisorProg_correct {s : Mem} {m n N : ℕ} (room : Room N m)
    (hn : s 65 = n) (ho : s 66 = 1) (hnlt : n < N) :
    Gives m divisorProg s 64 57 (divisorValue n) (divisorTime n N) := by
  have hnN := hnlt.le
  have hrN := (Nat.sqrt_le_self n).trans hnN
  have hz : Nat.nthRoot 3 n ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (Nat.pow_nthRoot_le (.inl (by decide)))
  have hzN : Nat.nthRoot 3 n + 1 ≤ N := by omega
  have br := Fits.atom hrN
  have bz := Fits.atom hzN
  have bn := Fits.atom hnN
  have bs : Fits N 2 (partialD n n.sqrt) := (partialD_bound _ _).trans (br.mul bn)
  have hzero : partialD n 0 = 0 := by simp [partialD]
  obtain ⟨s1,f1,e1⟩ := constSqrt_correct room hn ho (by decide) (by decide) hnN
  obtain ⟨s2,f2,e2⟩ := copyVal 64 e1 (f1.keep ho (by decide)) (room.ok br (by decide))
  obtain ⟨s3,f3,e3⟩ := constRoot_correct (k := 3) room ((f1.seq f2).keep hn (by decide)) ((f1.seq f2).keep ho (by decide)) (by decide) (by decide) hnN (by decide) (by decide)
  obtain ⟨s4,f4,e4⟩ := calcVal .add 63 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok bz (by decide))
  change s4 63 = (Nat.nthRoot 3 n) + 1 at e4
  have b5 := Fits.atom (show 0 ≤ N by have := room.big; omega)
  obtain ⟨s5,f5,e5⟩ := lit s4 62 (v := 0) (room.ok b5 (by decide))
  have b6 := Fits.atom (show 0 ≤ N by have := room.big; omega)
  obtain ⟨s6,f6,e6⟩ := lit s5 61 (v := 0) (room.ok b6 (by decide))
  obtain ⟨s7,f7,e7⟩ := copyVal 60 ((((f3.seq f4).seq f5).seq f6).keep e2 (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep ho (by decide)) (room.ok br (by decide))
  obtain ⟨s8,f8,e8⟩ := divisor_loop room hnN hrN
    (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) n).le (Nat.succ_pos _) (Nat.zero_le _)
    (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep hn (by decide)) (((((f3.seq f4).seq f5).seq f6).seq f7).keep e2 (by decide)) (((f5.seq f6).seq f7).keep e4 (by decide)) ((f6.seq f7).keep e5 (by decide)) ((f7.keep e6 (by decide)).trans hzero.symm) e7
  have b9 := br.mul br
  obtain ⟨s9,f9,e9⟩ := calcVal .mul 59 ((((((f3.seq f4).seq f5).seq f6).seq f7).seq f8).keep e2 (by decide)) ((((((f3.seq f4).seq f5).seq f6).seq f7).seq f8).keep e2 (by decide)) (room.ok b9 (by decide))
  change s9 59 = (n.sqrt) * (n.sqrt) at e9
  have b10 := bs.add bs room.two
  obtain ⟨s10,f10,e10⟩ := calcVal .add 58 (f9.keep e8 (by decide)) (f9.keep e8 (by decide)) (room.ok b10 (by decide))
  change s10 58 = (partialD n n.sqrt) + (partialD n n.sqrt) at e10
  have b11 := b10.sub ((n.sqrt) * (n.sqrt))
  obtain ⟨s11,f11,e11⟩ := calcVal .sub 57 e10 (f10.keep e9 (by decide)) (room.ok b11 (by decide))
  change s11 57 = ((partialD n n.sqrt) + (partialD n n.sqrt)) - ((n.sqrt) * (n.sqrt)) at e11
  rw [divisorValue,two_mul]
  refine ⟨_,((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).relax (by decide) ?_,e11⟩
  have ht := (cost_start n.sqrt (Nat.nthRoot 3 n+1) (Nat.succ_pos _)).trans
    (Nat.mul_le_mul_left _ (ticks_le hrN))
  have hu := Nat.mul_le_mul_right (2700*ticks N^2+2) ht
  have h1 : ticks N ≤ ticks N^3 := Nat.le_self_pow (by decide) _
  have h2 := Nat.mul_le_mul_left (Nat.nthRoot 3 n+1) h1
  unfold divisorTime
  nlinarith only [hu,h1,h2,ticks_pos N,Nat.zero_le (Nat.nthRoot 3 n * ticks N^3)]

end Astra289113.Ram

namespace Astra289113.Ram
open Finset OMA.S_mo_289113

def updateFold (d : ℕ) : List Act :=
  [.calc .add (d+3) (d+3) d, .calc .rem (d+3) (d+3) (d+1),
    .calc .sub (d+4) (d+4) (d+2)]

def sumBody (d : ℕ) (p : Cmd) := Cmd.seq p (block (updateFold d))
def sumInit (d : ℕ) : List Act := [.set (d+3) 0,.set (d+2) 1,.set (d+1) 4]
def sumProg (d : ℕ) (p : Cmd) :=
  Cmd.seq (block (sumInit d)) (.loop (d+4) (sumBody d p))

def SumSpec (m d : ℕ) (p : Cmd) (s : Mem) (n : ℕ) (f : ℕ → ℤ) (T : ℕ → ℕ) :=
  ∀ j, 0 < j → j ≤ n → ∀ t : Mem, (∀ k, d+4 < k → t k = s k) →
    t (d+4) = j → t (d+2) = 1 → t (d+1) = 4 → Gives m p t d d (res4 (f j)) (T j)

variable {s t : Mem} {d m N n : ℕ} {a b : ℤ} {p : Cmd} {f : ℕ → ℤ} {T : ℕ → ℕ}

theorem Room.small (h : Room N m) : 16 < m :=
  h.ok (i := 2) ((show 16 ≤ 5^2 by decide).trans (Nat.pow_le_pow_left h.big 2)) (by decide)

theorem fold_update (hm : 16 < m) (hn : n+1 < m) (hc : s (d+4) = n+1)
    (ha : s (d+3) = res4 a) (ho : s (d+2) = 1) (hq : s (d+1) = 4) (hb : s d = res4 b) :
    ∃ t, Frame m (block (updateFold d)) s t (d+4) 3 ∧ t (d+4) = n ∧
      t (d+3) = res4 (a+b) ∧ t (d+2) = 1 ∧ t (d+1) = 4 := by
  have ha' := res4_lt a
  have hb' := res4_lt b
  have hc' := res4_lt (a+b)
  rw [res4_add] at hc' ⊢
  refine ⟨_,⟨_,run_block _ _ _,le_rfl,fun k hk => unchanged_block
    (l := updateFold d) (lo := 0) (hi := d+5) (by simp [updateFold,Act.dst])
    k (by omega)⟩,?_⟩
  simp [updateFold,eval,Act.exec,Act.dst,Act.val,Op.eval,hc,ha,ho,hq,hb,
    Nat.mod_eq_of_lt (show res4 a + res4 b < m by omega),
    Nat.mod_eq_of_lt (show (res4 a + res4 b)%4 < m by omega),
    Nat.mod_eq_of_lt (show n < m by omega)]

theorem sumLoop_correct (hm : 16 < m) (hn : n < m) (hc : s (d+4) = n)
    (ha : s (d+3) = res4 a) (ho : s (d+2) = 1) (hq : s (d+1) = 4)
    (h : SumSpec m d p s n f T) :
    Gives m (.loop (d+4) (sumBody d p)) s (d+4) (d+3)
      (res4 (a + pref f n)) ((∑ j ∈ Ioc 0 n, T j)+5*n+1) := by
  induction n generalizing s a with
  | zero =>
    exact ⟨s,⟨_,.stop hc,by simp,fun _ _ => rfl⟩,by simpa [pref] using ha⟩
  | succ n ih =>
    obtain ⟨u,fu,eu⟩ := h (n+1) (by omega) le_rfl s (fun _ _ => rfl) hc ho hq
    obtain ⟨v,fv,ec,ea,eo,eq⟩ := fold_update hm hn (fu.keep hc (by omega))
      (fu.keep ha (by omega)) (fu.keep ho (by omega)) (fu.keep hq (by omega)) eu
    have ff := fu.seq fv
    have hh : SumSpec m d p v n f T := by
      intro j hj hj' t he
      exact h j hj (by omega) t fun k hk => (he _ hk).trans (ff.keep rfl (by omega))
    obtain ⟨w,⟨l,hl,hl',hw⟩,ew⟩ := ih (by omega) ec ea eo eq hh
    obtain ⟨o,hob,hob',hf⟩ := ff
    have he : Ioc n (n+1) = {n+1} := by ext; simp
    rw [pref,← sum_Ioc_consecutive f (Nat.zero_le n) (Nat.le_succ n),
      ← sum_Ioc_consecutive T (Nat.zero_le n) (Nat.le_succ n),he,sum_singleton,sum_singleton,
      add_comm _ (f (n+1)),← add_assoc]
    exact ⟨w,⟨_,.next (by omega : s (d+4) ≠ 0) hob hl,by omega,
      fun k hk => (hw _ hk).trans (hf _ (by omega))⟩,ew⟩

theorem sumProg_correct (hm : 16 < m) (hn : n < m) (hc : s (d+4) = n)
    (h : SumSpec m d p s n f T) :
    Gives m (sumProg d p) s (d+4) (d+3)
      (res4 (pref f n)) ((∑ j ∈ Ioc 0 n, T j)+5*n+4) := by
  let u := eval m (sumInit d) s
  have hu : Frame m (block (sumInit d)) s u (d+3) 3 :=
    ⟨_,run_block _ _ _,le_rfl,fun k hk => unchanged_block
      (l := sumInit d) (lo := 0) (hi := d+4) (by simp [sumInit,Act.dst])
      k (by omega)⟩
  have he : u (d+3) = res4 0 ∧ u (d+2) = 1 ∧ u (d+1) = 4 := by
    simp [u,eval,sumInit,Act.exec,Act.val,Act.dst,Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (show 4 < m by omega),show res4 0 = 0 by decide]
  have hh : SumSpec m d p u n f T := by
    intro j hj hj' t ht
    exact h j hj hj' t fun k hk => (ht _ hk).trans (hu.keep rfl (by omega))
  have hl := sumLoop_correct hm hn (hu.keep hc (by omega)) he.1 he.2.1 he.2.2 hh
  rw [zero_add] at hl
  exact (hl.pre hu).relax (by omega) (by omega)

end Astra289113.Ram

namespace Astra289113.Ram
open Finset OMA.S_mo_289113

def slot (b i : ℕ) := 200+b+4*i

theorem slot_large (b i : ℕ) : 199 < slot b i := by unfold slot; omega

theorem slot_eq {b c i j : ℕ} (hb : b < 4) (hc : c < 4) :
    slot b i = slot c j ↔ b = c ∧ i = j := by unfold slot; omega

def address (b r : ℕ) := Cmd.seq (.seq (.one (.set 2 4)) (.one (.calc .mul 1 2 r)))
  (.seq (.one (.set 3 (200+b))) (.one (.calc .add 0 3 1)))

def fetch (b r : ℕ) := Cmd.seq (address b r) (.one (.load 0 0))
def save (b r v : ℕ) := Cmd.seq (address b r) (.one (.store 0 v))

variable {s t : Mem} {m N b r i v j y d T : ℕ}

theorem address_correct (room : Room N m) (hb : b < 4) (hr : 3 < r)
    (hi : s r = i) (hiN : i ≤ N) :
    Gives m (address b r) s 3 0 (slot b i) 4 := by
  have hc : Fits N 4 (200+b) := le_trans (by omega : 200+b ≤ 625) (Nat.pow_le_pow_left room.big 4)
  have hq := Fits.atom (show 4 ≤ N by have := room.big; omega)
  have hf := hq.mul (Fits.atom hiN)
  obtain ⟨u,fu,eu⟩ := lit s 2 (room.ok hq (by decide))
  obtain ⟨w,fw,ew⟩ := calcVal .mul 1 eu (fu.keep hi (by omega)) (room.ok hf (by decide))
  have g := checked (m := m) (s := w) (a := .set 3 (200+b)) (room.ok hc (by decide))
  let z := Function.update w 3 (200+b)
  have ez : z 3 = 200+b := Function.update_self ..
  have ez' : z 1 = 4*i := (Function.update_of_ne (by decide : (1:ℕ) ≠ 3) _ _).trans ew
  obtain ⟨o,fo,eo⟩ := calcVal .add 0 ez ez' (room.ok (hc.add hf room.two) (by decide))
  have gz : Frame m (.one (.set 3 (200+b))) w z 3 1 :=
    ⟨_,g,le_rfl,fun k hk => Function.update_of_ne (by omega : k ≠ 3) _ _⟩
  exact ⟨_,((fu.seq fw).seq (gz.seq fo)).relax (by decide) le_rfl,eo⟩

theorem fetch_correct (room : Room N m) (hb : b < 4) (hr : 3 < r)
    (hi : s r = i) (hiN : i ≤ N) (he : s (slot b i) = y) (hy : y < m) :
    Gives m (fetch b r) s 3 0 y 5 := by
  obtain ⟨u,fu,eu⟩ := address_correct room hb hr hi hiN
  have hs := fu.keep he (lt_trans (by decide) (slot_large b i))
  have h : Gives m (.one (.load 0 0)) u 0 0 y 1 :=
    put rfl (by simp [Act.val,eu,hs]) hy
  exact (h.pre fu).relax (by decide) le_rfl

def Writes (d a v : ℕ) (s t : Mem) :=
  ∀ k, d < k → t k = if k = a then v else s k

theorem save_correct (room : Room N m) (hb : b < 4) (hr : 3 < r) (hv : 3 < v)
    (hi : s r = i) (hiN : i ≤ N) (he : s v = y) (hy : y < m) :
    Bounded m (save b r v) s (Writes 3 (slot b i) y s) 5 := by
  obtain ⟨u,fu,eu⟩ := address_correct room hb hr hi hiN
  have hu := fu.keep he hv
  have h := checked (s := u) (a := .store 0 v) (m := m) (hu.trans_lt hy)
  simp only [Act.dst,Act.val,eu,hu] at h
  obtain ⟨l,hl,hl',hf⟩ := fu
  refine ⟨_,_,.seq hl h,?_,by omega⟩
  intro k hk
  by_cases h' : k = slot b i
  · simp [h']
  rw [Function.update_of_ne h',if_neg h',hf _ hk]

def down (d : ℕ) (p : Cmd) := Cmd.loop d (.seq p (.one (.calc .sub d d (d+1))))

theorem down_correct {p : Cmd} {Q : Mem → Prop}
    (I : ℕ → Mem → Prop) (cost : ℕ → ℕ) (hm : j < m) (hs : I j s) (hj : s d = j)
    (finish : ∀ t, I 0 t → Q t)
    (body : ∀ k, k < j → ∀ u, I (k+1) u → u d = k+1 →
      Bounded m p u (fun w => w d = k+1 ∧ w (d+1) = 1 ∧
        I k (Function.update w d k)) (cost (k+1))) :
    Bounded m (down d p) s Q ((∑ a ∈ Ioc 0 j, cost a) + 3*j + 1) := by
  induction j generalizing s with
  | zero => exact ⟨s,_,.stop hj,finish _ hs,by simp⟩
  | succ j ih =>
    obtain ⟨u,l,hl,⟨hu,ho,he⟩,hl'⟩ := body j (by omega) s hs hj
    have hr : Run m (.one (.calc .sub d d (d+1))) u (Function.update u d j) 1 := by
      have hh : Act.val u (.calc .sub d d (d+1)) = j := by simp [Act.val,Op.eval,hu,ho]
      have h := checked (m := m) (s := u) (a := .calc .sub d d (d+1))
        (hh.trans_lt (by omega : j < m))
      rw [hh] at h
      exact h
    obtain ⟨w,o,hw,hq,hw'⟩ := ih (by omega) he (Function.update_self ..)
      (fun k hk => body k (by omega))
    rw [← sum_Ioc_consecutive cost (Nat.zero_le j) (Nat.le_succ j),
      show Ioc j (j+1) = {j+1} by ext; simp,sum_singleton]
    exact ⟨_,_,.next (by omega : s d ≠ 0) (.seq hl hr) hw,hq,by omega⟩

end Astra289113.Ram

namespace Astra289113.Ram
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {s : Mem} {n N m j : ℕ}

def largeVal (n j : ℕ) := M (n/j).sqrt
def firstTerm (n j : ℕ) := μ j * D (n/j^2)
def lastTerm (n j : ℕ) := tau j * (largeVal n j - M (cutoff n))

def Tables (s : Mem) (n : ℕ) : Prop :=
  (∀ j ∈ Ioc 0 (cutoff n), s (slot 0 j) = res4 (μ j)) ∧
  s (slot 1 (cutoff n)) = res4 (M (cutoff n)) ∧
  (∀ j ∈ Ioc 0 (tailSize n), s (slot 2 j) = res4 (largeVal n j))

theorem res4_D (n : ℕ) : res4 (D n) = divisorValue n % 4 := by
  rw [← divisor_cast]
  unfold res4
  omega

theorem res_fit (room : Room N m) (a : ℤ) : Fits N 1 (res4 a) :=
  Fits.atom (by have := room.big; have := res4_lt a; omega)

theorem cut_le (n : ℕ) : cutoff n ≤ n := (min_le_left _ _).trans (Nat.sqrt_le_self n)
theorem tail_le (n : ℕ) : tailSize n ≤ n := Nat.div_le_self _ _

def firstProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (fetch 0 84)
    (.one (.calc .div 77 0 82)))
    (.one (.calc .mul 76 84 84)))
    (.one (.calc .div 66 82 82)))
    (.one (.calc .div 65 90 76)))
    divisorProg)
    (.one (.calc .rem 56 57 81)))
    (.one (.calc .mul 55 77 56)))
    (.one (.calc .rem 80 55 81)))

set_option maxHeartbeats 4000000 in
theorem firstProg_correct (room : Room N m) (hnN : n < N)
    (hn : s 90 = n) (hj : s 84 = j) (ho : s 82 = 1) (hq : s 81 = 4)
    (hmem : j ∈ Ioc 0 (cutoff n)) (hμ : s (slot 0 j) = res4 (μ j)) :
    Gives m firstProg s 80 80 (res4 (firstTerm n j)) (divisorTime (n/j^2) N+12) := by
  have hjN := (mem_Ioc.mp hmem).2.trans ((cut_le n).trans hnN.le)
  have bj := Fits.atom hjN
  have bn := Fits.atom hnN.le
  have hdN := (Nat.div_le_self n (j*j)).trans_lt hnN
  obtain ⟨s1,f1,e1⟩ := fetch_correct (b := 0) room (by decide) (by decide) hj hjN hμ (room.ok (res_fit room (μ j)) (by decide))
  obtain ⟨s2,f2,e2⟩ := copyVal 77 e1 (f1.keep ho (by decide)) (room.ok (res_fit room (μ j)) (by decide))
  have b3 := bj.mul bj
  obtain ⟨s3,f3,e3⟩ := calcVal .mul 76 ((f1.seq f2).keep hj (by decide)) ((f1.seq f2).keep hj (by decide)) (room.ok b3 (by decide))
  change s3 76 = j * j at e3
  obtain ⟨s4,f4,e4⟩ := copyVal (m := m) 66 (((f1.seq f2).seq f3).keep ho (by decide)) (((f1.seq f2).seq f3).keep ho (by decide)) (by have := room.small; omega)
  have b5 := bn.div (j * j)
  obtain ⟨s5,f5,e5⟩ := calcVal .div 65 ((((f1.seq f2).seq f3).seq f4).keep hn (by decide)) (f4.keep e3 (by decide)) (room.ok b5 (by decide))
  change s5 65 = n / (j * j) at e5
  obtain ⟨s6,f6,e6⟩ := divisorProg_correct room e5 (f5.keep e4 (by decide)) hdN
  have b7 := (divisor_fit room.two hdN.le).rem 4
  obtain ⟨s7,f7,e7⟩ := calcVal .rem 56 e6 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hq (by decide)) (room.ok b7 (by decide))
  change s7 56 = (divisorValue (n/(j*j))) % 4 at e7
  rw [← res4_D] at e7
  have b8 := (res_fit room (μ j)).mul (res_fit room (D (n/(j*j))))
  obtain ⟨s8,f8,e8⟩ := calcVal .mul 55 (((((f3.seq f4).seq f5).seq f6).seq f7).keep e2 (by decide)) e7 (room.ok b8 (by decide))
  change s8 55 = (res4 (μ j)) * (res4 (D (n/(j*j)))) at e8
  have b9 := b8.rem 4
  obtain ⟨s9,f9,e9⟩ := calcVal .rem 80 e8 ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hq (by decide)) (room.ok b9 (by decide))
  change s9 80 = ((res4 (μ j)) * (res4 (D (n/(j*j))))) % 4 at e9
  rw [firstTerm,sq,res4_mul]
  exact ⟨_,((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).relax (by decide) (by omega),e9⟩

def lastProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (fetch 2 84)
    (.one (.calc .div 78 0 82)))
    (fetch 1 89))
    (.one (.calc .div 77 0 82)))
    (.one (.calc .add 76 78 81)))
    (.one (.calc .sub 75 76 77)))
    (.one (.calc .rem 74 75 81)))
    (.one (.calc .div 66 82 82)))
    (.one (.calc .div 65 84 82)))
    divisorProg)
    (.one (.calc .rem 73 57 81)))
    (.one (.calc .div 66 82 82)))
    (.one (.calc .sub 65 84 82)))
    divisorProg)
    (.one (.calc .rem 56 57 81)))
    (.one (.calc .add 55 73 81)))
    (.one (.calc .sub 54 55 56)))
    (.one (.calc .rem 53 54 81)))
    (.one (.calc .mul 52 53 74)))
    (.one (.calc .rem 80 52 81)))

set_option maxHeartbeats 4000000 in
theorem lastProg_correct (room : Room N m) (hnN : n < N)
    (hy : s 89 = cutoff n) (hj : s 84 = j) (ho : s 82 = 1) (hq : s 81 = 4)
    (hmem : j ∈ Ioc 0 (tailSize n)) (hM : s (slot 2 j) = res4 (largeVal n j))
    (hY : s (slot 1 (cutoff n)) = res4 (M (cutoff n))) :
    Gives m lastProg s 80 80 (res4 (lastTerm n j))
      (divisorTime j N+divisorTime (j-1) N+30) := by
  have hjlt := (mem_Ioc.mp hmem).2.trans_lt ((tail_le n).trans_lt hnN)
  have hjN := hjlt.le
  have hyN := (cut_le n).trans hnN.le
  have bj := Fits.atom hjN
  have bq := Fits.atom (show 4 ≤ N by have := room.big; omega)
  have hj' : j-1 < N := by omega
  obtain ⟨s1,f1,e1⟩ := fetch_correct (b := 2) room (by decide) (by decide) hj hjN hM (room.ok (res_fit room (largeVal n j)) (by decide))
  obtain ⟨s2,f2,e2⟩ := copyVal 78 e1 (f1.keep ho (by decide)) (room.ok (res_fit room (largeVal n j)) (by decide))
  obtain ⟨s3,f3,e3⟩ := fetch_correct (b := 1) room (by decide) (by decide) ((f1.seq f2).keep hy (by decide)) hyN ((f1.seq f2).keep hY (by have := slot_large 1 (cutoff n); omega)) (room.ok (res_fit room (M (cutoff n))) (by decide))
  obtain ⟨s4,f4,e4⟩ := copyVal 77 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok (res_fit room (M (cutoff n))) (by decide))
  have b5 := (res_fit room (largeVal n j)).add bq room.two
  obtain ⟨s5,f5,e5⟩ := calcVal .add 76 ((f3.seq f4).keep e2 (by decide)) ((((f1.seq f2).seq f3).seq f4).keep hq (by decide)) (room.ok b5 (by decide))
  change s5 76 = (res4 (largeVal n j)) + 4 at e5
  have b6 := b5.sub (res4 (M (cutoff n)))
  obtain ⟨s6,f6,e6⟩ := calcVal .sub 75 e5 (f5.keep e4 (by decide)) (room.ok b6 (by decide))
  change s6 75 = ((res4 (largeVal n j)) + 4) - (res4 (M (cutoff n))) at e6
  have b7 := b6.rem 4
  obtain ⟨s7,f7,e7⟩ := calcVal .rem 74 e6 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hq (by decide)) (room.ok b7 (by decide))
  change s7 74 = (((res4 (largeVal n j)) + 4) - (res4 (M (cutoff n)))) % 4 at e7
  obtain ⟨s8,f8,e8⟩ := copyVal (m := m) 66 (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (by have := room.small; omega)
  obtain ⟨s9,f9,e9⟩ := copyVal 65 ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep hj (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep ho (by decide)) (room.ok bj (by decide))
  obtain ⟨s10,f10,e10⟩ := divisorProg_correct room e9 (f9.keep e8 (by decide)) hjlt
  have b11 := (divisor_fit room.two hjlt.le).rem 4
  obtain ⟨s11,f11,e11⟩ := calcVal .rem 73 e10 ((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).keep hq (by decide)) (room.ok b11 (by decide))
  change s11 73 = (divisorValue (j)) % 4 at e11
  rw [← res4_D] at e11
  obtain ⟨s12,f12,e12⟩ := copyVal (m := m) 66 (((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).keep ho (by decide)) (((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).keep ho (by decide)) (by have := room.small; omega)
  have b13 := bj.sub 1
  obtain ⟨s13,f13,e13⟩ := calcVal .sub 65 ((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).keep hj (by decide)) ((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).keep ho (by decide)) (room.ok b13 (by decide))
  change s13 65 = j - 1 at e13
  obtain ⟨s14,f14,e14⟩ := divisorProg_correct room e13 (f13.keep e12 (by decide)) hj'
  have b15 := (divisor_fit room.two hj'.le).rem 4
  obtain ⟨s15,f15,e15⟩ := calcVal .rem 56 e14 ((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).keep hq (by decide)) (room.ok b15 (by decide))
  change s15 56 = (divisorValue (j-1)) % 4 at e15
  rw [← res4_D] at e15
  have b16 := (res_fit room (D (j))).add bq room.two
  obtain ⟨s16,f16,e16⟩ := calcVal .add 55 ((((f12.seq f13).seq f14).seq f15).keep e11 (by decide)) (((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).keep hq (by decide)) (room.ok b16 (by decide))
  change s16 55 = (res4 (D (j))) + 4 at e16
  have b17 := b16.sub (res4 (D (j-1)))
  obtain ⟨s17,f17,e17⟩ := calcVal .sub 54 e16 (f16.keep e15 (by decide)) (room.ok b17 (by decide))
  change s17 54 = ((res4 (D (j))) + 4) - (res4 (D (j-1))) at e17
  have b18 := b17.rem 4
  obtain ⟨s18,f18,e18⟩ := calcVal .rem 53 e17 (((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).keep hq (by decide)) (room.ok b18 (by decide))
  change s18 53 = (((res4 (D (j))) + 4) - (res4 (D (j-1)))) % 4 at e18
  have b19 := b18.mul b7
  obtain ⟨s19,f19,e19⟩ := calcVal .mul 52 e18 (((((((((((f8.seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).keep e7 (by decide)) (room.ok b19 (by decide))
  change s19 52 = ((((res4 (D (j))) + 4) - (res4 (D (j-1)))) % 4) * ((((res4 (largeVal n j)) + 4) - (res4 (M (cutoff n)))) % 4) at e19
  have b20 := b19.rem 4
  obtain ⟨s20,f20,e20⟩ := calcVal .rem 80 e19 (((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).keep hq (by decide)) (room.ok b20 (by decide))
  change s20 80 = (((((res4 (D (j))) + 4) - (res4 (D (j-1)))) % 4) * ((((res4 (largeVal n j)) + 4) - (res4 (M (cutoff n)))) % 4)) % 4 at e20
  rw [lastTerm,tau_diff j (mem_Ioc.mp hmem).1,res4_mul,res4_sub,res4_sub]
  exact ⟨_,(((((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).seq f18).seq f19).seq f20).relax (by decide) (by omega),e20⟩


def headTime (n N : ℕ) := (∑ j ∈ Ioc 0 (cutoff n), (divisorTime (n/j^2) N+12))+5*cutoff n+4
def tailTime (n N : ℕ) := (∑ j ∈ Ioc 0 (tailSize n),
  (divisorTime j N+divisorTime (j-1) N+30))+5*tailSize n+4

theorem first_sum (room : Room N m) (hnN : n < N) (hn : s 90 = n)
    (hy : s 84 = cutoff n) (ht : Tables s n) :
    Gives m (sumProg 80 firstProg) s 84 83 (res4 (pref (firstTerm n) (cutoff n))) (headTime n N) := by
  refine sumProg_correct (T := fun j => divisorTime (n/j^2) N+12) room.small
    (room.ok (Fits.atom ((cut_le n).trans hnN.le)) (by decide)) hy ?_
  intro j hj hj' t he hc ho hq
  have hm := mem_Ioc.mpr ⟨hj,hj'⟩
  exact firstProg_correct room hnN ((he 90 (by decide)).trans hn) hc ho hq hm
    ((he _ (lt_trans (by decide) (slot_large 0 j))).trans (ht.1 _ hm))

theorem last_sum (room : Room N m) (hnN : n < N) (hy : s 89 = cutoff n)
    (hj : s 84 = tailSize n) (ht : Tables s n) :
    Gives m (sumProg 80 lastProg) s 84 83 (res4 (pref (lastTerm n) (tailSize n))) (tailTime n N) := by
  refine sumProg_correct (T := fun j => divisorTime j N+divisorTime (j-1) N+30) room.small
    (room.ok (Fits.atom ((tail_le n).trans hnN.le)) (by decide)) hj ?_
  intro j hj hj' t he hc ho hq
  have hm := mem_Ioc.mpr ⟨hj,hj'⟩
  exact lastProg_correct room hnN ((he 89 (by decide)).trans hy) hc ho hq hm
    ((he _ (lt_trans (by decide) (slot_large 2 j))).trans (ht.2.2 _ hm))
    ((he _ (lt_trans (by decide) (slot_large 1 _))).trans ht.2.1)

end Astra289113.Ram

namespace Astra289113.Ram
open Finset

variable {s t : Mem} {n N m d T : ℕ} {p : Cmd}

theorem Tables.keep (h : Tables s n) (f : Frame m p s t d T) (hd : d < 200) : Tables t n :=
  ⟨fun j hj => f.keep (h.1 _ hj) (by have := slot_large 0 j; omega),
    f.keep h.2.1 (by have := slot_large 1 (cutoff n); omega),
    fun j hj => f.keep (h.2.2 _ hj) (by have := slot_large 2 j; omega)⟩

theorem cutoff_seven (n : ℕ) : cutoff n ≤ scale n ^ 7 :=
  (min_le_right _ _).trans (Nat.pow_le_pow_right (scale_pos n) (by decide : 6 ≤ 7))

theorem usum_time (hn : n ≤ N) :
    headTime n N + tailTime n N + 5 ≤ 100000 * scale n ^ 7 * ticks N ^ 4 := by
  let B := scale n
  let L := ticks N
  have hB : 0 < B := scale_pos n
  have hL : 0 < L := ticks_pos N
  have hy := cutoff_seven n
  have hy' : cutoff n ≤ B^7 := hy
  have hJ : tailSize n ≤ B^3 := tail_bound n
  have hJ' : tailSize n ≤ B^7 := hJ.trans (Nat.pow_le_pow_right hB (by decide))
  have hJ2 : tailSize n * tailSize n ≤ B^7 := (Nat.mul_le_mul hJ hJ).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right hB (by decide))
  have hdiv : (∑ j ∈ Ioc 0 (cutoff n), Nat.nthRoot 3 (n/j^2)) ≤ L*B^7 :=
    (divisor_cost n).trans (Nat.mul_le_mul_right _ (ticks_le ((cut_le n).trans hn)))
  have hs (f : ℕ → ℕ) (r : ℕ) (h : ∀ j ∈ Ioc 0 r, f j ≤ r) :
      (∑ j ∈ Ioc 0 r, Nat.nthRoot 3 (f j)) ≤ r*r := by
    refine (sum_le_sum (g := fun _ => r) ?_).trans (by simp)
    intro j hj
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      ((Nat.pow_nthRoot_le (.inl (by decide))).trans (h j hj))
  have h1 := (hs (fun j => j) (tailSize n) (fun _ h => (mem_Ioc.mp h).2)).trans hJ2
  have h2 := (hs (fun j => j-1) (tailSize n)
    (fun _ h => (Nat.sub_le _ _).trans (mem_Ioc.mp h).2)).trans hJ2
  have h3 : B^7 ≤ B^7*L^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : B^7*L^3 ≤ B^7*L^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide))
  have h5 : 1 ≤ B^7 := by exact Nat.one_le_pow _ _ hB
  unfold headTime tailTime divisorTime
  simp only [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_const,smul_eq_mul,
    Nat.card_Ioc,Nat.sub_zero,mul_one]
  change _ ≤ 100000*B^7*L^4
  have hh := Nat.mul_le_mul_right (ticks N^3) hdiv
  have hi := Nat.mul_le_mul_right (ticks N^3) h1
  have hj := Nat.mul_le_mul_right (ticks N^3) h2
  have hk := Nat.mul_le_mul_right (ticks N^3) hy'
  have hl := Nat.mul_le_mul_right (ticks N^3) hJ'
  unfold L B at *
  linarith only [hh,hi,hj,hk,hl,hy',hJ',h3,h4,h5]

def uSumProg : Cmd :=
  .seq (.one (.calc .div 84 89 91))
  (.seq (sumProg 80 firstProg)
  (.seq (.one (.calc .div 87 83 91))
  (.seq (.one (.calc .div 84 88 91))
  (.seq (sumProg 80 lastProg)
  (.seq (.one (.calc .add 82 87 83)) (.one (.calc .rem 81 82 92)))))))

theorem uSum_correct (room : Room N m) (hnN : n < N) (ht : Tables s n)
    (hq : s 92 = 4) (ho : s 91 = 1) (hn : s 90 = n)
    (hy : s 89 = cutoff n) (hj : s 88 = tailSize n) :
    Gives m uSumProg s 87 81 (res4 (U n)) (100000*scale n^7*ticks N^4) := by
  obtain ⟨u,fu,eu⟩ := copyVal 84 hy ho (room.ok (Fits.atom ((cut_le n).trans hnN.le)) (by decide))
  obtain ⟨v,fv,ev⟩ := first_sum room hnN (fu.keep hn (by decide)) eu (ht.keep fu (by decide))
  have f := fu.seq fv
  have ba := res_fit room (pref (firstTerm n) (cutoff n))
  obtain ⟨w,fw,ew⟩ := copyVal 87 ev (f.keep ho (by decide)) (room.ok ba (by decide))
  have g := f.seq fw
  obtain ⟨x,fx,ex⟩ := copyVal 84 (g.keep hj (by decide)) (g.keep ho (by decide))
    (room.ok (Fits.atom ((tail_le n).trans hnN.le)) (by decide))
  have l := g.seq fx
  obtain ⟨y,fy,ey⟩ := last_sum room hnN (l.keep hy (by decide)) ex (ht.keep l (by decide))
  have bb := res_fit room (pref (lastTerm n) (tailSize n))
  have bc := ba.add bb room.two
  obtain ⟨z,fz,ez⟩ := calcVal .add 82 ((fx.seq fy).keep ew (by decide)) ey
    (room.ok bc (by decide))
  have hr := calcVal .rem 81 ez (((l.seq fy).seq fz).keep hq (by decide))
    (room.ok (bc.rem 4) (by decide))
  rw [U_split (show cutoff n ≤ n.sqrt from min_le_left _ _),res4_add]
  exact ((((((hr.pre fz).pre fy).pre fx).pre fw).pre fv).pre fu).relax (by decide)
    (by have := usum_time hnN.le; omega)

end Astra289113.Ram

namespace Astra289113.Ram
open OMA.S_mo_289113

def PrefixBound (p : Cmd) (K k : ℕ) : Prop :=
  ∀ {s : Mem} {n m N : ℕ}, Room N m → 0 < n → n < N → s 150 = n →
    Bounded m p s (fun t => t 149 = res4 (twicePi n) ∧ t 151 = s 151 ∧ t 152 = s 152)
      (K * scale n ^ 7 * ticks N ^ k)

def mainInit : List Act :=
  [.set 153 1,.calc .sub 152 1 153,.calc .div 150 2 153]
def mainSwap : List Act :=
  [.set 153 1,.calc .div 151 149 153,.calc .div 150 152 153]
def mainFinish : List Act :=
  [.set 153 4,.set 154 2,.calc .add 151 151 153,.calc .sub 151 151 149,
    .calc .rem 151 151 153,.calc .div 0 151 154]
def mainProg (p : Cmd) :=
  Cmd.seq (block mainInit) (.seq p (.seq (block mainSwap) (.seq p (block mainFinish))))

theorem main_finish {m a b : ℕ} {s : Mem} (hm : 16 < m)
    (ha : s 149 = res4 (twicePi (a-1))) (hb : s 151 = res4 (twicePi b)) :
    eval m mainFinish s 0 = answer a b := by
  have h := res4_lt (twicePi b)
  have h1 := Nat.mod_eq_of_lt (show res4 (twicePi b)+4 < m by omega)
  have h2 := Nat.mod_eq_of_lt (show res4 (twicePi b)+4-res4 (twicePi (a-1)) < m by omega)
  have h3 := Nat.mod_eq_of_lt (show (res4 (twicePi b)+4-res4 (twicePi (a-1)))%4 < m by omega)
  have h4 := Nat.mod_eq_of_lt (show (res4 (twicePi b)+4-res4 (twicePi (a-1)))%4/2 < m by omega)
  change _ = res4 (twicePi b - twicePi (a-1))/2
  rw [res4_sub]
  simp [eval,mainFinish,Act.exec,Act.val,Act.dst,Op.eval,ha,hb,h1,h2,h3,h4,
    Nat.mod_eq_of_lt (show 4 < m by omega),Nat.mod_eq_of_lt (show 2 < m by omega)]

theorem main_run {p : Cmd} {K k X a b m : ℕ} (h : PrefixBound p K k)
    (hx : 2 ≤ X) (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 2*X)
    (room : Room (2*X+1) m) :
    Bounded m (mainProg p) (input X a b).mem (fun t => t 0 = answer a b)
      (K*scale b^7*bits X^k + K*scale (a-1)^7*bits X^k + 12) := by
  have hm := room.small
  have hm' := room.ok (Fits.atom (le_refl (2*X+1))) (by decide)
  let s := eval m mainInit (input X a b).mem
  have hs : s 150 = b ∧ s 152 = a-1 := by
    simp [s,eval,mainInit,Act.exec,Act.val,Act.dst,Op.eval,input,
      Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show a-1 < m by omega),
      Nat.mod_eq_of_lt (show b < m by omega)]
  obtain ⟨t,i,hi,⟨ht,_,he⟩,hit⟩ := h room (by omega : 0 < b) (by omega) hs.1
  let u := eval m mainSwap t
  have hu : u 150 = a-1 ∧ u 151 = res4 (twicePi b) := by
    have := res4_lt (twicePi b)
    simp [u,eval,mainSwap,Act.exec,Act.val,Act.dst,Op.eval,he,hs.2,ht,
      Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show a-1 < m by omega),
      Nat.mod_eq_of_lt (show res4 (twicePi b) < m by omega)]
  obtain ⟨v,j,hj,⟨hv,he',_⟩,hjt⟩ := h room (by omega : 0 < a-1) (by omega) hu.1
  refine ⟨_,_,.seq (run_block mainInit _ _) (.seq hi (.seq (run_block mainSwap _ _)
    (.seq hj (run_block mainFinish _ _)))),main_finish (a := a) hm hv (he'.trans hu.2),?_⟩
  change 6+j+3+i+3 ≤ _
  unfold bits
  unfold ticks at hit hjt
  omega

theorem main_scale {n X : ℕ} (_hx : 2 ≤ X) (hn : 1 ≤ n) (hle : n ≤ 2*X) :
    (scale n : ℝ)^7 ≤ 256 * (X:ℝ)^(7/15 : ℝ) := by
  have h : (n:ℝ) ≤ 2*X := by exact_mod_cast hle
  have h2 : (2:ℝ)^(7/15 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (7/15:ℝ) ≤ 1)
  refine (scale_seven hn).trans ?_
  have hr := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 7/15)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hr
  have := hr.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  linarith

theorem main_bound {p : Cmd} {K k : ℕ} (h : PrefixBound p K k) :
    ProgramBound (mainProg p) 24 k (512*K+13) := by
  intro X a b hx ha hab hb m hm
  refine ⟨_,main_run h hx ha hab hb ⟨by omega,hm⟩,?_⟩
  push_cast
  have h1 := main_scale (X := X) hx (by omega : 1 ≤ b) hb
  have h2 := main_scale (X := X) hx (by omega : 1 ≤ a-1) (by omega)
  have h3 : (1:ℝ) ≤ (X:ℝ)^(7/15 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have h4 : (1:ℝ) ≤ (bits X : ℝ)^k :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ bits X from Nat.succ_pos _))
  have h5 := one_le_mul_of_one_le_of_one_le h3 h4
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (show (0:ℝ) ≤ K*(bits X : ℝ)^k by positivity)
  linarith only [h5,h6]

theorem from_prefix {p : Cmd} {K k : ℕ} (h : PrefixBound p K k)
    (c ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X a b : ℕ, 2 ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
      let m := 2 ^ (24 * bits X)
      let T := ⌈C * (X:ℝ) ^ (max c (7/15) + ε)⌉₊
      let out := (step (mainProg p).code m)^[T] (input X a b)
      out.halted = true ∧ out.mem 0 = primeParity a b :=
  budget (by positivity) (main_bound h) c ε he

end Astra289113.Ram

namespace Astra289113.Ram
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {m N b Y j d i : ℕ} {s t : Mem}

theorem pre_save {r v cap T y : ℕ} {p : Cmd} (room : Room N m)
    (h : Frame m p s t cap T) (hd : 3 ≤ cap) (hb : b < 4)
    (hr : 3 < r) (hv : 3 < v) (hi : t r = i) (hiN : i ≤ N) (he : t v = y)
    (hy : y < m) :
    Bounded m (.seq p (save b r v)) s (Writes cap (slot b i) y s) (T+5) := by
  obtain ⟨u,l,hl,hu,hl'⟩ := save_correct room hb hr hv hi hiN he hy
  obtain ⟨o,ho,ho',hf⟩ := h
  refine ⟨u,_,.seq ho hl,?_,by omega⟩
  intro k hk
  rw [hu k (by omega),hf k hk]

theorem Writes.keep {r v y a : ℕ} (h : Writes d a y s t)
    (he : s r = v) (hr : d < r) (hne : r ≠ a) : t r = v := by
  rw [h _ hr,if_neg hne,he]

def Row (b Y d j : ℕ) (s t : Mem) : Prop :=
  (∀ k, 100 < k → (∀ i, i ∈ Ioc 0 Y → k ≠ slot b i) → t k = s k) ∧
  ∀ i ∈ Ioc 0 Y, t (slot b i) =
    if (j+1)*d < i ∧ d ∣ i then (s (slot b i) + 4 - s (slot b d))%4 else s (slot b i)

theorem Row.self (h : Row b Y d j s t) (hd : d ∈ Ioc 0 Y) :
    t (slot b d) = s (slot b d) := by
  have hm := Nat.le_mul_of_pos_left d (Nat.succ_pos j)
  rw [h.2 _ hd,if_neg (fun h => not_lt_of_ge hm h.1)]

theorem Row.step {w : Mem} (h : Row b Y d (j+1) s t) (hd : d ∈ Ioc 0 Y)
    (hw : Writes 95 (slot b ((j+2)*d))
      ((t (slot b ((j+2)*d))+4-t (slot b d))%4) t w)
    (hi : (j+2)*d ∈ Ioc 0 Y) :
    Row b Y d j s (Function.update w 100 j) := by
  have hd' := (mem_Ioc.mp hd).1
  have he : (j+1)*d < (j+2)*d := Nat.mul_lt_mul_of_pos_right (by omega) hd'
  constructor
  · intro k hk hn
    rw [Function.update_of_ne (by omega : k ≠ 100)]
    exact hw.keep (h.1 _ hk hn) (by omega) (hn _ hi)
  intro i hi'
  have hslot := slot_large b i
  rw [Function.update_of_ne (by omega : slot b i ≠ 100),hw _ (by omega)]
  have heq : slot b i = slot b ((j+2)*d) ↔ i = (j+2)*d := by unfold slot; omega
  simp only [heq]
  rw [h.self hd,h.2 _ hi,if_neg (by intro h; exact lt_irrefl _ h.1 : ¬((j+1+1)*d < (j+2)*d ∧ d ∣ (j+2)*d)),
    h.2 _ hi']
  by_cases he' : i = (j+2)*d
  · subst i
    rw [if_pos rfl,if_pos ⟨he,dvd_mul_left _ _⟩]
  rw [if_neg he']
  have hh : (j+1+1)*d < i ∧ d ∣ i ↔ (j+1)*d < i ∧ d ∣ i := by
    constructor
    · exact fun hg => ⟨he.trans hg.1,hg.2⟩
    · rintro ⟨hg,hdv⟩
      refine ⟨?_,hdv⟩
      obtain ⟨a,rfl⟩ := hdv
      rw [mul_comm d] at hg he' ⊢
      have hja := (Nat.mul_lt_mul_right hd').mp hg
      exact lt_of_le_of_ne (Nat.mul_le_mul_right _ hja) (Ne.symm he')
  simp only [hh]

def rowBody (b : ℕ) : Cmd :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq
    (.one (.calc .add 95 100 101)) (.one (.calc .mul 94 95 102)))
    (fetch b 94)) (.one (.calc .add 93 0 113))) (fetch b 102))
    (.one (.calc .sub 92 93 0))) (.one (.calc .rem 91 92 113)))
    (save b 94 91)

theorem rowBody_correct (room : Room N m) (hb : b < 4) (hd : d ≤ N)
    (hm : (j+2)*d ≤ N) (hj : j+2 ≤ N) (hc : s 100 = j+1)
    (ho : s 101 = 1) (he : s 102 = d) (hq : s 113 = 4)
    (ha : s (slot b ((j+2)*d)) < 4) (hv : s (slot b d) < 4) :
    Bounded m (rowBody b) s (Writes 95 (slot b ((j+2)*d))
      ((s (slot b ((j+2)*d))+4-s (slot b d))%4) s) 20 := by
  have hh := room.small
  obtain ⟨u,f1,e1⟩ := calcVal .add 95 hc ho (room.ok (Fits.atom hj) (by decide))
  obtain ⟨v,f2,e2⟩ := calcVal .mul 94 e1 (f1.keep he (by decide)) (room.ok (Fits.atom hm) (by decide))
  have h12 := f1.seq f2
  obtain ⟨w,f3,e3⟩ := fetch_correct room hb (by decide) e2 hm
    (h12.keep (rfl : s (slot b ((j+2)*d)) = _) (lt_trans (by decide) (slot_large _ _))) (by omega)
  have h123 := h12.seq f3
  obtain ⟨x,f4,e4⟩ := calcVal (m := m) .add 93 e3 (h123.keep hq (by decide))
    (by change s (slot b ((j+2)*d)) + 4 < m; omega)
  have h14 := h123.seq f4
  obtain ⟨y,f5,e5⟩ := fetch_correct room hb (by decide) (h14.keep he (by decide)) hd
    (h14.keep (rfl : s (slot b d) = _) (lt_trans (by decide) (slot_large _ _))) (by omega)
  obtain ⟨z,f6,e6⟩ := calcVal (m := m) .sub 92 (f5.keep e4 (by decide)) e5
    (by change s (slot b ((j+2)*d))+4-s (slot b d) < m; omega)
  have h16 := (h14.seq f5).seq f6
  obtain ⟨o,f7,e7⟩ := calcVal (m := m) .rem 91 e6 (h16.keep hq (by decide))
    (by change (_ : ℕ)%4 < m; omega)
  exact pre_save room (h16.seq f7) (by decide) hb (by decide) (by decide)
    (((((f3.seq f4).seq f5).seq f6).seq f7).keep e2 (by decide))
    hm e7 (by omega)

theorem row_correct (room : Room N m) (hb : b < 4) (hy : Y ≤ N)
    (hd : d ∈ Ioc 0 Y) (hc : s 100 = Y/d-1) (ho : s 101 = 1) (he : s 102 = d)
    (hq : s 113 = 4) (hs : ∀ i ∈ Ioc 0 Y, s (slot b i) < 4) :
    Bounded m (down 100 (rowBody b)) s (Row b Y d 0 s) (23*(Y/d)+1) := by
  obtain ⟨hp,hdY⟩ := mem_Ioc.mp hd
  have hy' := Nat.div_le_self Y d
  have hinit : Row b Y d (Y/d-1) s s := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro i hi
    rw [if_neg]
    intro hh
    have hlt := hh.1
    obtain ⟨k,rfl⟩ := hh.2
    have hk := (Nat.le_div_iff_mul_le hp).mpr ((mul_comm k d).le.trans (mem_Ioc.mp hi).2)
    rw [mul_comm d] at hlt
    have := (Nat.mul_lt_mul_right hp).mp hlt
    omega
  have hh : Y/d-1 < m := room.ok (Fits.atom (by omega : Y/d-1 ≤ N)) (by decide)
  refine (down_correct (p := rowBody b) (Q := Row b Y d 0 s) (fun j => Row b Y d j s)
    (fun _ => 20) hh hinit hc (fun _ h => h) ?_).weaken (fun _ h => h) ?_
  · intro k hk t ht htc
    have hi : (k+2)*d ∈ Ioc 0 Y := mem_Ioc.mpr ⟨by positivity,
      (Nat.le_div_iff_mul_le hp).mp (by omega)⟩
    have ho' := (ht.1 101 (by decide) (fun i _ => by have := slot_large b i; omega)).trans ho
    have he' := (ht.1 102 (by decide) (fun i _ => by have := slot_large b i; omega)).trans he
    have hq' := (ht.1 113 (by decide) (fun i _ => by have := slot_large b i; omega)).trans hq
    have ha : t (slot b ((k+2)*d)) < 4 := by
      rw [ht.2 _ hi,if_neg (by intro h; exact lt_irrefl _ h.1 : ¬((k+1+1)*d < (k+2)*d ∧ d ∣ (k+2)*d))]
      exact hs _ hi
    refine (rowBody_correct room hb (hdY.trans hy) ((mem_Ioc.mp hi).2.trans hy)
      (by omega) htc ho' he' hq' ha ((ht.self hd).trans_lt (hs _ hd))).weaken ?_ le_rfl
    intro w hw
    have := slot_large b ((k+2)*d)
    exact ⟨hw.keep htc (by decide) (by omega),hw.keep ho' (by decide) (by omega),
      ht.step hd hw hi⟩
  · simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul]
    omega

end Astra289113.Ram

namespace Astra289113.Ram
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {s t : Mem} {m N b Y j d : ℕ}

def Outside (b Y : ℕ) (s t : Mem) :=
  ∀ k, 110 < k → (∀ i ∈ Ioc 0 Y, k ≠ slot b i) → t k = s k

theorem Outside.read {k v : ℕ} (h : Outside b Y s t) (he : s k = v)
    (hl : 110 < k) (hu : k < 200) : t k = v :=
  (h k hl (fun i _ => by have := slot_large b i; omega)).trans he

theorem Outside.trans {w : Mem} (h : Outside b Y s t) (g : Outside b Y t w) :
    Outside b Y s w := fun k hk hne => (g k hk hne).trans (h k hk hne)

def initMuBody (b : ℕ) : Cmd :=
  .seq (.seq (.one (.calc .sub 109 110 111)) (.one (.calc .sub 108 111 109)))
    (save b 110 108)

def MuStage (b Y j : ℕ) (s t : Mem) :=
  Outside b Y s t ∧ ∀ i ∈ Ioc 0 Y, t (slot b i) = res4 (sieve j i)

theorem initMu_correct (room : Room N m) (hb : b < 4) (hy : Y ≤ N)
    (hc : s 110 = Y) (ho : s 111 = 1) :
    Bounded m (down 110 (initMuBody b)) s (MuStage b Y 0 s) (10*Y+1) := by
  let I := fun j t => Outside b Y s t ∧ ∀ i ∈ Ioc j Y, t (slot b i) = res4 (sieve 0 i)
  refine (down_correct (p := initMuBody b) (Q := MuStage b Y 0 s) I (fun _ => 7)
    (room.ok (Fits.atom hy) (by decide)) ⟨fun _ _ _ => rfl,by simp⟩ hc
    (fun _ h => h) ?_).weaken (fun _ h => h) (by simp; omega)
  rintro j hj t ⟨ht,hv⟩ he
  have ho' := ht.read ho (by decide) (by decide)
  have hjN := (show j+1 ≤ Y from hj).trans hy
  have hh := room.small
  obtain ⟨u,fu,eu⟩ := calcVal .sub 109 he ho' (room.ok ((Fits.atom hjN).sub 1) (by decide))
  obtain ⟨v,fv,ev⟩ := calcVal (m := m) .sub 108 (fu.keep ho' (by decide)) eu
    (by change 1-(j+1-1) < m; omega)
  have h := pre_save room (fu.seq fv) (by decide) hb (by decide) (by decide)
    ((fu.seq fv).keep he (by decide)) hjN ev (by change 1-(j+1-1) < m; omega)
  refine h.weaken ?_ le_rfl
  intro w hw
  have hl := slot_large b (j+1)
  refine ⟨hw.keep he (by decide) (by omega),hw.keep ho' (by decide) (by omega),?_,?_⟩
  · intro k hk hn
    rw [Function.update_of_ne (by omega : k ≠ 110)]
    exact hw.keep (ht _ hk hn) (by omega) (hn _ (mem_Ioc.mpr ⟨by omega,hj⟩))
  intro i hi
  obtain ⟨hij,hiy⟩ := mem_Ioc.mp hi
  have hli := slot_large b i
  rw [Function.update_of_ne (by omega : slot b i ≠ 110),hw _ (by omega)]
  simp only [slot_eq hb hb]
  by_cases h : i = j+1
  · subst i
    rw [if_pos (by simp),sieve]
    change 1-(j+1-1) = _
    by_cases hz : j = 0
    · subst j; decide
    rw [if_neg (by omega),show res4 0 = 0 by decide]
    omega
  rw [if_neg (by omega)]
  exact hv _ (mem_Ioc.mpr ⟨by omega,hiy⟩)

def setupRow : List Act :=
  [.calc .sub 102 112 110, .calc .add 102 102 111, .calc .div 101 111 111,
    .calc .div 100 112 102, .calc .sub 100 100 111]

def passMu (b : ℕ) := Cmd.seq (block setupRow) (down 100 (rowBody b))

theorem passMu_correct (room : Room N m) (hb : b < 4) (hy : Y ≤ N)
    (h : MuStage b Y (Y-(j+1)) s t) (hj : j < Y) (hc : t 110 = j+1)
    (ho : s 111 = 1) (he : s 112 = Y) (hq : s 113 = 4) :
    Bounded m (passMu b) t
      (fun w => w 110 = j+1 ∧ w 111 = 1 ∧ MuStage b Y (Y-j) s (Function.update w 110 j))
      (23*(Y/(Y-j))+6) := by
  let d := Y-j
  have hd : d ∈ Ioc 0 Y := mem_Ioc.mpr ⟨by unfold d; omega,Nat.sub_le _ _⟩
  have hd' : Y-(j+1)+1 = d := by unfold d; omega
  have ht1 := h.1.read ho (by decide) (by decide)
  have ht2 := h.1.read he (by decide) (by decide)
  have ht3 := h.1.read hq (by decide) (by decide)
  have hmm := room.ok (Fits.atom hy) (by decide)
  have hdY := (mem_Ioc.mp hd).2
  have hdiv := Nat.div_le_self Y d
  have hh := room.small
  let u := eval m setupRow t
  have hf : Unchanged 0 103 t u := unchanged_block (by simp [setupRow,Act.dst])
  have hu : u 100 = Y/d-1 ∧ u 101 = 1 ∧ u 102 = d := by
    simp [u,setupRow,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,
      hc,ht1,ht2,Nat.mod_eq_of_lt (show Y-(j+1) < m by omega),hd',
      Nat.mod_eq_of_lt (show d < m by omega),Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (show Y/d < m by omega),Nat.mod_eq_of_lt (show Y/d-1 < m by omega)]
  have hs (i) (hi : i ∈ Ioc 0 Y) : u (slot b i) = res4 (sieve (Y-(j+1)) i) :=
    (hf _ (by have := slot_large b i; omega)).trans (h.2 _ hi)
  obtain ⟨w,l,hl,hw,hl'⟩ := row_correct room hb hy hd hu.1 hu.2.1 hu.2.2
    ((hf _ (by decide)).trans ht3) (fun i hi => (hs i hi).trans_lt (res4_lt _))
  have hp (k) (hk : 102 < k) (hne : ∀ i ∈ Ioc 0 Y, k ≠ slot b i) : w k = t k :=
    (hw.1 _ (by omega) hne).trans (hf _ (by omega))
  refine ⟨_,_,.seq (run_block setupRow _ _) hl,⟨?_,?_,?_,?_⟩,by
    change l+5 ≤ 23*(Y/d)+6; omega⟩
  · exact (hp 110 (by decide) (fun i _ => by have := slot_large b i; omega)).trans hc
  · exact (hp 111 (by decide) (fun i _ => by have := slot_large b i; omega)).trans ht1
  · intro k hk hne
    rw [Function.update_of_ne (by omega : k ≠ 110),hp _ (by omega) hne,h.1 _ hk hne]
  intro i hi
  rw [Function.update_of_ne (by have := slot_large b i; omega : slot b i ≠ 110),
    hw.2 _ hi,hs _ hi,hs _ hd,zero_add,one_mul]
  change _ = res4 (sieve d i)
  conv => rhs; rw [← hd',res4_step,hd']

theorem sweepMu_correct (room : Room N m) (hb : b < 4) (hy : Y ≤ N)
    (hc : s 110 = Y) (ho : s 111 = 1) (he : s 112 = Y) (hq : s 113 = 4)
    (h : MuStage b Y 0 s s) :
    Bounded m (down 110 (passMu b)) s (MuStage b Y Y s) (32*ticks Y*Y+1) := by
  let F := fun j => 23*(Y/(Y-j+1))+6
  have h0 : MuStage b Y (Y-Y) s s := by simpa using h
  refine (down_correct (p := passMu b) (Q := MuStage b Y Y s)
    (fun j => MuStage b Y (Y-j) s) F (room.ok (Fits.atom hy) (by decide))
    h0 hc (fun _ h => h) ?_).weaken (fun _ h => h) ?_
  · intro j hj t ht htc
    unfold F
    rw [show Y-(j+1)+1 = Y-j by omega]
    exact passMu_correct room hb hy ht hj htc ho he hq
  · have eq : ∑ j ∈ Ioc 0 Y, Y/(Y-j+1) = ∑ j ∈ Ioc 0 Y, Y/j := by
      refine sum_bij' (fun j _ => Y-j+1) (fun j _ => Y-j+1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      all_goals intro i hi; simp only [mem_Ioc] at hi ⊢; omega
    unfold F ticks
    rw [sum_add_distrib,← mul_sum,eq,sum_const,Nat.card_Ioc,smul_eq_mul,Nat.sub_zero]
    nlinarith only [sieve_steps Y,Nat.zero_le (Y.log2*Y)]

end Astra289113.Ram

namespace Astra289113.Ram
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {s t : Mem} {m N b Y j d : ℕ}

def muProg (b : ℕ) :=
  Cmd.seq (down 110 (initMuBody b)) (.seq (.one (.calc .div 110 112 111)) (down 110 (passMu b)))

def MuReady (b Y : ℕ) (s t : Mem) :=
  Outside b Y s t ∧ ∀ i ∈ Ioc 0 Y, t (slot b i) = res4 (μ i)

theorem mu_correct (room : Room N m) (hb : b < 4) (hy : Y ≤ N)
    (hc : s 110 = Y) (ho : s 111 = 1) (he : s 112 = Y) (hq : s 113 = 4) :
    Bounded m (muProg b) s (MuReady b Y s) (45*ticks N*(Y+1)) := by
  obtain ⟨u,l,hl,⟨hu,he'⟩,hl'⟩ := initMu_correct room hb hy hc ho
  obtain ⟨v,fv,ev⟩ := copyVal 110 (hu.read he (by decide) (by decide))
    (hu.read ho (by decide) (by decide)) (room.ok (Fits.atom hy) (by decide))
  have hv : Outside b Y s v := fun k hk hn => fv.keep (hu _ hk hn) hk
  have h0 : MuStage b Y 0 v v := ⟨fun _ _ _ => rfl,fun i hi =>
    fv.keep (he' _ hi) (lt_trans (by decide) (slot_large _ _))⟩
  obtain ⟨w,a,ha,⟨hw,hw'⟩,ha'⟩ := sweepMu_correct room hb hy ev
    (hv.read ho (by decide) (by decide)) (hv.read he (by decide) (by decide))
    (hv.read hq (by decide) (by decide)) h0
  obtain ⟨c,hc',hc'',_⟩ := fv
  refine ⟨_,_,.seq hl (.seq hc' ha),⟨hv.trans hw,?_⟩,?_⟩
  · intro i hi; rw [hw' i hi,sieve_done hi]
  · have := Nat.mul_le_mul_right Y (ticks_le hy)
    have := Nat.mul_le_mul_right Y (ticks_pos N)
    nlinarith [ticks_pos N]

def Small (s : Mem) (Y : ℕ) :=
  (∀ i ∈ Ioc 0 Y, s (slot 0 i) = res4 (μ i)) ∧
  (∀ i ≤ Y, s (slot 1 i) = res4 (M i))

def Scan (Y j : ℕ) (s t : Mem) :=
  (∀ k, 110 < k → k < 200 → t k = s k) ∧
  (∀ i ∈ Ioc 0 Y, t (slot 0 i) = res4 (μ i)) ∧
  (∀ i ≤ Y-j, t (slot 1 i) = res4 (M i))

theorem M_succ (j : ℕ) : M (j+1) = M j + μ (j+1) := by
  unfold M pref
  rw [← sum_Ioc_consecutive _ (Nat.zero_le j) (Nat.le_succ j),
    show Ioc j (j+1) = {j+1} by ext; simp,sum_singleton]

def scanBody : Cmd :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq
    (.one (.calc .sub 109 112 110)) (.one (.calc .add 108 109 111)))
    (fetch 1 109)) (.one (.calc .div 107 0 111))) (fetch 0 108))
    (.one (.calc .add 106 107 0))) (.one (.calc .rem 105 106 113)))
    (save 1 108 105)

theorem scanBody_correct (room : Room N m) (hy : Y ≤ N) (hj : j < Y)
    (hc : s 110 = j+1) (ho : s 111 = 1) (he : s 112 = Y) (hq : s 113 = 4)
    (hp : s (slot 1 (Y-(j+1))) = res4 (M (Y-(j+1))))
    (hu : s (slot 0 (Y-j)) = res4 (μ (Y-j))) :
    Bounded m scanBody s (Writes 109 (slot 1 (Y-j)) (res4 (M (Y-j))) s) 20 := by
  have hh := room.small
  have hd : Y-(j+1)+1 = Y-j := by omega
  have hdN : Y-j ≤ N := by omega
  have hl := res4_lt (M (Y-(j+1)))
  have hm := res4_lt (μ (Y-j))
  obtain ⟨u,f1,e1⟩ := calcVal .sub 109 he hc (room.ok ((Fits.atom hy).sub (j+1)) (by decide))
  obtain ⟨v,f2,e2⟩ := calcVal (m := m) .add 108 e1 (f1.keep ho (by decide))
    (by change Y-(j+1)+1 < m; rw [hd]; exact room.ok (Fits.atom hdN) (by decide))
  change v 108 = Y-(j+1)+1 at e2
  rw [hd] at e2
  obtain ⟨w,f3,e3⟩ := fetch_correct (b := 1) room (by decide) (by decide) (f2.keep e1 (by decide))
    (show Y-(j+1) ≤ N by omega) ((f1.seq f2).keep hp (lt_trans (by decide) (slot_large _ _)))
    (by omega)
  obtain ⟨x,f4,e4⟩ := copyVal (m := m) 107 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (by omega)
  have h := ((f1.seq f2).seq f3).seq f4
  obtain ⟨y,f5,e5⟩ := fetch_correct (b := 0) room (by decide) (by decide)
    ((f3.seq f4).keep e2 (by decide)) hdN (h.keep hu (lt_trans (by decide) (slot_large _ _)))
    (by omega)
  obtain ⟨z,f6,e6⟩ := calcVal (m := m) .add 106 (f5.keep e4 (by decide)) e5
    (by change res4 (M (Y-(j+1)))+res4 (μ (Y-j)) < m; omega)
  have h' := (h.seq f5).seq f6
  obtain ⟨o,f7,e7⟩ := calcVal (m := m) .rem 105 e6 (h'.keep hq (by decide))
    (by change (_ : ℕ)%4 < m; omega)
  have hv : o 105 = res4 (M (Y-j)) := by
    conv => rhs; rw [← hd,M_succ,hd,res4_add]
    exact e7
  exact pre_save room (h'.seq f7) (by decide) (by decide) (by decide) (by decide)
    (((((f3.seq f4).seq f5).seq f6).seq f7).keep e2 (by decide)) hdN hv
    ((res4_lt _).trans (by omega))

theorem scan_correct (room : Room N m) (hy : Y ≤ N)
    (hc : s 110 = Y) (ho : s 111 = 1) (he : s 112 = Y) (hq : s 113 = 4)
    (hs : ∀ i ∈ Ioc 0 Y, s (slot 0 i) = res4 (μ i)) (hz : s (slot 1 0) = 0) :
    Bounded m (down 110 scanBody) s
      (fun t => Small t Y ∧ ∀ k, 110 < k → k < 200 → t k = s k) (23*Y+1) := by
  have h0 : Scan Y Y s s := by
    refine ⟨fun _ _ _ => rfl,hs,?_⟩
    intro i hi
    rw [show i = 0 by omega,hz]
    simp [M,pref,res4]
  have hh := room.ok (Fits.atom hy) (by decide)
  refine (down_correct (p := scanBody)
    (Q := fun t => Small t Y ∧ ∀ k, 110 < k → k < 200 → t k = s k)
    (fun j => Scan Y j s) (fun _ => 20) hh h0 hc
    (fun _ h => ⟨h.2,h.1⟩) ?_).weaken (fun _ h => h) (by simp; omega)
  intro j hj t ht htc
  have ht1 := (ht.1 111 (by decide) (by decide)).trans ho
  have h2 := scanBody_correct room hy hj htc ht1 ((ht.1 112 (by decide) (by decide)).trans he)
    ((ht.1 113 (by decide) (by decide)).trans hq) (ht.2.2 _ le_rfl)
    (ht.2.1 _ (mem_Ioc.mpr ⟨by omega,by omega⟩))
  refine h2.weaken ?_ le_rfl
  intro w hw
  have hh' := slot_large 1 (Y-j)
  refine ⟨hw.keep htc (by decide) (by omega),hw.keep ht1 (by decide) (by omega),?_,?_,?_⟩
  · intro k hk hk'
    rw [Function.update_of_ne (by omega : k ≠ 110)]
    exact hw.keep (ht.1 _ hk hk') (by omega) (by omega)
  · intro i hi
    have := slot_large 0 i
    rw [Function.update_of_ne (by omega : slot 0 i ≠ 110)]
    exact hw.keep (ht.2.1 _ hi) (by omega) (by unfold slot; omega)
  intro i hi
  have := slot_large 1 i
  rw [Function.update_of_ne (by omega : slot 1 i ≠ 110),hw _ (by omega)]
  by_cases h : i = Y-j
  · subst i; rw [if_pos rfl]
  rw [if_neg (by unfold slot; omega : slot 1 i ≠ slot 1 (Y-j))]
  exact ht.2.2 _ (by omega)

end Astra289113.Ram

namespace Astra289113.Ram
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {n i j k u N m Y : ℕ} {s t : Mem}

def Ready (s : Mem) (n i : ℕ) :=
  Small s (cutoff n) ∧ ∀ k, i < k → k ≤ tailSize n → s (slot 2 k) = res4 (largeVal n k)

theorem Ready.keep {p : Cmd} {d T : ℕ} (h : Ready s n i)
    (f : Frame m p s t d T) (hd : d < 200) : Ready t n i :=
  ⟨⟨fun j hj => f.keep (h.1.1 _ hj) (by have := slot_large 0 j; omega),
     fun j hj => f.keep (h.1.2 _ hj) (by have := slot_large 1 j; omega)⟩,
    fun j hj hj' => f.keep (h.2 _ hj hj') (by have := slot_large 2 j; omega)⟩

def lookLarge : Cmd :=
  .seq (.seq (.one (.calc .mul 74 79 79)) (.one (.calc .mul 73 110 74))) (fetch 2 73)

theorem lookLarge_correct (room : Room N m) (hn : n < N) (hs : Ready s n i)
    (hi : s 110 = i) (hk : s 79 = k) (hi' : 0 < i) (hk' : 1 < k)
    (h : cutoff n < (n/i).sqrt / k) :
    Gives m lookLarge s 74 0 (res4 (M ((n/i).sqrt/k))) 7 := by
  obtain ⟨hl,hr⟩ := table_index hi' hk' h
  have hN := hr.trans ((tail_le n).trans hn.le)
  have he := hs.2 _ hl hr
  rw [sq] at hl hN he
  have ht := (Nat.le_mul_of_pos_left (k*k) hi').trans hN
  obtain ⟨v,fv,ev⟩ := calcVal .mul 74 hk hk (room.ok (Fits.atom ht) (by decide))
  obtain ⟨w,fw,ew⟩ := calcVal .mul 73 (fv.keep hi (by decide)) ev (room.ok (Fits.atom hN) (by decide))
  rw [root_table hi' (by omega : 0 < k),sq]
  have g := fetch_correct (b := 2) room (by decide) (by decide) ew hN
    ((fv.seq fw).keep he (lt_trans (by decide) (slot_large _ _)))
    (room.ok (res_fit room _) (by decide))
  exact (g.pre (fv.seq fw)).relax (by decide) (by decide)

def lookup : Cmd := .branch 77 lookLarge (fetch 1 78)

theorem lookup_correct (room : Room N m) (hn : n < N) (hs : Ready s n i)
    (hi : s 110 = i) (hk : s 79 = k) (hi' : 0 < i) (hk' : 1 < k)
    (hv : s 78 = (n/i).sqrt/k) (hg : s 77 = (n/i).sqrt/k-cutoff n) :
    Gives m lookup s 74 0 (res4 (M ((n/i).sqrt/k))) 9 := by
  by_cases h : cutoff n < (n/i).sqrt/k
  · exact Gives.yes (by omega) (lookLarge_correct room hn hs hi hk hi' hk' h)
  have hl := le_of_not_gt h
  apply Gives.no (by omega)
  exact (fetch_correct (b := 1) room (by decide) (by decide) hv
    (hl.trans ((cut_le n).trans hn.le)) (hs.1.2 _ hl)
    (room.ok (res_fit room _) (by decide))).relax (by decide) (by decide)

def partA (u j : ℕ) := M (u/(j+1))
def partB (u j : ℕ) : ℤ := μ j * (((u/j : ℕ) : ℤ) - u.sqrt)

theorem sqrt_div (u : ℕ) : u/(u.sqrt+1) ≤ u.sqrt := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.lt_succ_sqrt _

theorem root_small (n i : ℕ) : (n/i).sqrt.sqrt ≤ cutoff n :=
  le_min ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_sqrt (Nat.div_le_self _ _)))
    ((root_cost n i).trans (Nat.pow_le_pow_right (scale_pos n) (by decide)))

theorem split_parts (hu : 0 < u) :
    M u = 1 - pref (partA u) (u.sqrt-1) - pref (partB u) (u/(u.sqrt+1)) := by
  have hp : 0 < u.sqrt := Nat.sqrt_pos.mpr hu
  rw [M_split hp (Nat.sqrt_le_self _)]
  unfold pref partA partB
  congr 2
  symm
  refine sum_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro a ha; simp only [mem_Ioc] at ha ⊢; omega

def partAProg : Cmd :=
  (.seq (.seq (.seq (.seq (.one (.calc .add 79 84 82))
    (.one (.calc .div 78 109 79)))
    (.one (.calc .sub 77 78 112)))
    lookup)
    (.one (.calc .div 80 0 82)))

set_option maxHeartbeats 3000000 in
theorem partAProg_correct (room : Room N m) (hnN : n < N) (hs : Ready s n i)
    (hi0 : 0 < i) (hi : s 110 = i) (hu : s 109 = (n/i).sqrt) (hy : s 112 = cutoff n)
    (hj : s 84 = j) (ho : s 82 = 1) (hm : j ∈ Ioc 0 ((n/i).sqrt.sqrt-1)) :
    Gives m partAProg s 80 80 (res4 (partA (n/i).sqrt j)) 13 := by
  have hjN := (mem_Ioc.mp hm).2.trans ((Nat.sub_le _ _).trans
    ((root_small n i).trans ((cut_le n).trans hnN.le)))
  have bj := Fits.atom hjN
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have bu := Fits.atom ((Nat.sqrt_le_self (n/i)).trans ((Nat.div_le_self _ _).trans hnN.le))
  have b1 := bj.add bo room.two
  obtain ⟨s1,f1,e1⟩ := calcVal .add 79 hj ho (room.ok b1 (by decide))
  change s1 79 = j + 1 at e1
  have b2 := bu.div (j + 1)
  obtain ⟨s2,f2,e2⟩ := calcVal .div 78 (f1.keep hu (by decide)) e1 (room.ok b2 (by decide))
  change s2 78 = (n/i).sqrt / (j + 1) at e2
  have b3 := b2.sub (cutoff n)
  obtain ⟨s3,f3,e3⟩ := calcVal .sub 77 e2 ((f1.seq f2).keep hy (by decide)) (room.ok b3 (by decide))
  change s3 77 = ((n/i).sqrt / (j + 1)) - (cutoff n) at e3
  have hk : 1 < j+1 := by have := (mem_Ioc.mp hm).1; omega
  obtain ⟨s4,f4,e4⟩ := lookup_correct room hnN (hs.keep ((f1.seq f2).seq f3) (by decide)) (((f1.seq f2).seq f3).keep hi (by decide)) ((f2.seq f3).keep e1 (by decide)) hi0 hk (f3.keep e2 (by decide)) e3
  obtain ⟨s5,f5,e5⟩ := copyVal 80 e4 ((((f1.seq f2).seq f3).seq f4).keep ho (by decide)) (room.ok (res_fit room _) (by decide))
  exact ⟨_,((((f1.seq f2).seq f3).seq f4).seq f5).relax (by decide) (by decide),e5⟩

def partBProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (fetch 0 84)
    (.one (.calc .div 79 0 82)))
    (.one (.calc .div 78 109 84)))
    (.one (.calc .sub 77 78 108)))
    (.one (.calc .rem 76 77 81)))
    (.one (.calc .mul 75 79 76)))
    (.one (.calc .rem 80 75 81)))

set_option maxHeartbeats 3000000 in
theorem partBProg_correct (room : Room N m) (hnN : n < N) (hs : Small s Y)
    (hy : Y ≤ n) (huN : u ≤ N) (hty : u.sqrt ≤ Y)
    (hu : s 109 = u) (ht : s 108 = u.sqrt)
    (hj : s 84 = j) (ho : s 82 = 1) (hq : s 81 = 4) (hm : j ∈ Ioc 0 (u/(u.sqrt+1))) :
    Gives m partBProg s 80 80 (res4 (partB u j)) 11 := by
  obtain ⟨hp,hr⟩ := mem_Ioc.mp hm
  have hle := (hr.trans (sqrt_div u)).trans hty
  have hjN := hle.trans (hy.trans hnN.le)
  have hsub : u.sqrt ≤ u/j := (Nat.le_succ _).trans
    ((div_flip u (u.sqrt+1) j (by omega) hp).mp hr)
  have bu := Fits.atom huN
  obtain ⟨s1,f1,e1⟩ := fetch_correct (b := 0) room (by decide) (by decide) hj hjN (hs.1 _ (mem_Ioc.mpr ⟨hp,hle⟩)) (room.ok (res_fit room _) (by decide))
  obtain ⟨s2,f2,e2⟩ := copyVal 79 e1 (f1.keep ho (by decide)) (room.ok (res_fit room _) (by decide))
  have b3 := bu.div j
  obtain ⟨s3,f3,e3⟩ := calcVal .div 78 ((f1.seq f2).keep hu (by decide)) ((f1.seq f2).keep hj (by decide)) (room.ok b3 (by decide))
  change s3 78 = u / j at e3
  have b4 := b3.sub (u.sqrt)
  obtain ⟨s4,f4,e4⟩ := calcVal .sub 77 e3 (((f1.seq f2).seq f3).keep ht (by decide)) (room.ok b4 (by decide))
  change s4 77 = (u / j) - (u.sqrt) at e4
  have b5 := b4.rem 4
  obtain ⟨s5,f5,e5⟩ := calcVal .rem 76 e4 ((((f1.seq f2).seq f3).seq f4).keep hq (by decide)) (room.ok b5 (by decide))
  change s5 76 = ((u / j) - (u.sqrt)) % 4 at e5
  have b6 := (res_fit room (μ j)).mul b5
  obtain ⟨s6,f6,e6⟩ := calcVal .mul 75 (((f3.seq f4).seq f5).keep e2 (by decide)) e5 (room.ok b6 (by decide))
  change s6 75 = (res4 (μ j)) * (((u / j) - (u.sqrt)) % 4) at e6
  have b7 := b6.rem 4
  obtain ⟨s7,f7,e7⟩ := calcVal .rem 80 e6 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hq (by decide)) (room.ok b7 (by decide))
  change s7 80 = ((res4 (μ j)) * (((u / j) - (u.sqrt)) % 4)) % 4 at e7
  have hres : res4 ((u/j : ℕ) - (u.sqrt : ℤ)) = (u/j-u.sqrt)%4 := by
    unfold res4
    omega
  rw [partB,res4_mul,hres]
  exact ⟨_,((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).relax (by decide) (by decide),e7⟩


theorem sumA (room : Room N m) (hnN : n < N) (hs : Ready s n i)
    (hi0 : 0 < i) (hi : s 110 = i) (hu : s 109 = (n/i).sqrt) (hy : s 112 = cutoff n)
    (hc : s 84 = (n/i).sqrt.sqrt-1) :
    Gives m (sumProg 80 partAProg) s 84 83
      (res4 (pref (partA (n/i).sqrt) ((n/i).sqrt.sqrt-1))) (18*(n/i).sqrt.sqrt+4) := by
  have hle := (root_small n i).trans ((cut_le n).trans hnN.le)
  refine (sumProg_correct (T := fun _ => 13) (f := partA (n/i).sqrt) (p := partAProg)
    (d := 80) room.small (room.ok ((Fits.atom hle).sub 1) (by decide)) hc ?_).relax le_rfl ?_
  · intro j hj hj' t he htc ho _
    have hkeep (b k) : t (slot b k) = s (slot b k) := he _ (lt_trans (by decide) (slot_large b k))
    have ht : Ready t n i := ⟨⟨fun j h => (hkeep _ _).trans (hs.1.1 _ h),
      fun j h => (hkeep _ _).trans (hs.1.2 _ h)⟩,fun j h h' => (hkeep _ _).trans (hs.2 _ h h')⟩
    exact partAProg_correct room hnN ht hi0 ((he _ (by decide)).trans hi)
      ((he _ (by decide)).trans hu) ((he _ (by decide)).trans hy) htc ho (mem_Ioc.mpr ⟨hj,hj'⟩)
  · simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul]; omega

theorem sumB (room : Room N m) (hnN : n < N) (hs : Small s (cutoff n))
    (huN : u ≤ N) (hty : u.sqrt ≤ cutoff n) (hu : s 109 = u) (ht : s 108 = u.sqrt)
    (hc : s 84 = u/(u.sqrt+1)) :
    Gives m (sumProg 80 partBProg) s 84 83
      (res4 (pref (partB u) (u/(u.sqrt+1)))) (16*u.sqrt+4) := by
  refine (sumProg_correct (T := fun _ => 11) (f := partB u) (p := partBProg) (d := 80)
    room.small (room.ok ((Fits.atom huN).div _) (by decide)) hc ?_).relax le_rfl ?_
  · intro j hj hj' t he htc ho hq
    have hkeep (b k) : t (slot b k) = s (slot b k) := he _ (lt_trans (by decide) (slot_large b k))
    have hts : Small t (cutoff n) := ⟨fun j h => (hkeep _ _).trans (hs.1 _ h),
      fun j h => (hkeep _ _).trans (hs.2 _ h)⟩
    exact partBProg_correct room hnN hts (cut_le n) huN hty ((he _ (by decide)).trans hu)
      ((he _ (by decide)).trans ht) htc ho hq (mem_Ioc.mpr ⟨hj,hj'⟩)
  · simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul]; have := sqrt_div u; omega

end Astra289113.Ram

namespace Astra289113.Ram
open Finset

variable {n i N m : ℕ} {s : Mem}

theorem root_gt (h : i ∈ Ioc 0 (tailSize n)) : cutoff n < (n/i).sqrt := by
  obtain ⟨hi,hj⟩ := mem_Ioc.mp h
  unfold tailSize at hj
  have he := (Nat.le_div_iff_mul_le (by positivity : 0 < (cutoff n+1)^2)).mp hj
  rw [mul_comm,sq] at he
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hi).mpr he)

def entryProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.one (.calc .div 107 114 110))
    (constRoot 107 111 2))
    (.one (.calc .div 109 11 111)))
    (constRoot 109 111 2))
    (.one (.calc .div 108 11 111)))
    (.one (.calc .sub 84 108 111)))
    (sumProg 80 partAProg))
    (.one (.calc .div 107 83 111)))
    (.one (.calc .add 106 108 111)))
    (.one (.calc .div 84 109 106)))
    (sumProg 80 partBProg))
    (.one (.calc .add 82 111 113)))
    (.one (.calc .sub 81 82 107)))
    (.one (.calc .rem 80 81 113)))
    (.one (.calc .add 79 80 113)))
    (.one (.calc .sub 78 79 83)))
    (.one (.calc .rem 77 78 113)))

set_option maxHeartbeats 5000000 in
theorem entryProg_correct (room : Room N m) (hnN : n < N) (hs : Ready s n i)
    (hn : s 114 = n) (hq : s 113 = 4) (hy : s 112 = cutoff n) (ho : s 111 = 1)
    (hi : s 110 = i) (hm : i ∈ Ioc 0 (tailSize n)) :
    Gives m entryProg s 109 77 (res4 (largeVal n i))
      (224*ticks N+34*(n/i).sqrt.sqrt+22) := by
  have bn := Fits.atom hnN.le
  have bq := Fits.atom (show 4 ≤ N by have := room.big; omega)
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have huN := (Nat.sqrt_le_self (n/i)).trans ((Nat.div_le_self n i).trans hnN.le)
  have bu := Fits.atom huN
  have bt := Fits.atom ((Nat.sqrt_le_self _).trans huN)
  have hu0 := lt_of_le_of_lt (Nat.zero_le _) (root_gt hm)
  let u := (n/i).sqrt
  have b1 := bn.div i
  obtain ⟨s1,f1,e1⟩ := calcVal .div 107 hn hi (room.ok b1 (by decide))
  change s1 107 = n / i at e1
  obtain ⟨s2,f2,e2⟩ := constSqrt_correct room e1 (f1.keep ho (by decide)) (by decide) (by decide) ((Nat.div_le_self _ _).trans hnN.le)
  obtain ⟨s3,f3,e3⟩ := copyVal 109 e2 ((f1.seq f2).keep ho (by decide)) (room.ok bu (by decide))
  obtain ⟨s4,f4,e4⟩ := constSqrt_correct room e3 (((f1.seq f2).seq f3).keep ho (by decide)) (by decide) (by decide) huN
  obtain ⟨s5,f5,e5⟩ := copyVal 108 e4 ((((f1.seq f2).seq f3).seq f4).keep ho (by decide)) (room.ok bt (by decide))
  have b6 := bt.sub 1
  obtain ⟨s6,f6,e6⟩ := calcVal .sub 84 e5 (((((f1.seq f2).seq f3).seq f4).seq f5).keep ho (by decide)) (room.ok b6 (by decide))
  change s6 84 = (u.sqrt) - 1 at e6
  obtain ⟨s7,f7,e7⟩ := sumA room hnN (hs.keep (((((f1.seq f2).seq f3).seq f4).seq f5).seq f6) (by decide)) (mem_Ioc.mp hm).1 ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hi (by decide)) (((f4.seq f5).seq f6).keep e3 (by decide)) ((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).keep hy (by decide)) e6
  obtain ⟨s8,f8,e8⟩ := copyVal 107 e7 (((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).keep ho (by decide)) (room.ok (res_fit room _) (by decide))
  have b9 := bt.add bo room.two
  obtain ⟨s9,f9,e9⟩ := calcVal .add 106 (((f6.seq f7).seq f8).keep e5 (by decide)) ((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).keep ho (by decide)) (room.ok b9 (by decide))
  change s9 106 = (u.sqrt) + 1 at e9
  have b10 := bu.div ((u.sqrt) + 1)
  obtain ⟨s10,f10,e10⟩ := calcVal .div 84 ((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).keep e3 (by decide)) e9 (room.ok b10 (by decide))
  change s10 84 = u / ((u.sqrt) + 1) at e10
  obtain ⟨s11,f11,e11⟩ := sumB room hnN (hs.keep (((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10) (by decide)).1 huN (root_small n i) (((((((f4.seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).keep e3 (by decide)) (((((f6.seq f7).seq f8).seq f9).seq f10).keep e5 (by decide)) e10
  have b12 := bo.add bq room.two
  obtain ⟨s12,f12,e12⟩ := calcVal .add 82 (((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).keep ho (by decide)) (((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).keep hq (by decide)) (room.ok b12 (by decide))
  change s12 82 = 1 + 4 at e12
  have b13 := b12.sub (res4 (pref (partA u) (u.sqrt-1)))
  obtain ⟨s13,f13,e13⟩ := calcVal .sub 81 e12 ((((f9.seq f10).seq f11).seq f12).keep e8 (by decide)) (room.ok b13 (by decide))
  change s13 81 = (1 + 4) - (res4 (pref (partA u) (u.sqrt-1))) at e13
  have b14 := b13.rem 4
  obtain ⟨s14,f14,e14⟩ := calcVal .rem 80 e13 (((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).keep hq (by decide)) (room.ok b14 (by decide))
  change s14 80 = ((1 + 4) - (res4 (pref (partA u) (u.sqrt-1)))) % 4 at e14
  have b15 := b14.add bq room.two
  obtain ⟨s15,f15,e15⟩ := calcVal .add 79 e14 ((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).keep hq (by decide)) (room.ok b15 (by decide))
  change s15 79 = (((1 + 4) - (res4 (pref (partA u) (u.sqrt-1)))) % 4) + 4 at e15
  have b16 := b15.sub (res4 (pref (partB u) (u/(u.sqrt+1))))
  obtain ⟨s16,f16,e16⟩ := calcVal .sub 78 e15 ((((f12.seq f13).seq f14).seq f15).keep e11 (by decide)) (room.ok b16 (by decide))
  change s16 78 = ((((1 + 4) - (res4 (pref (partA u) (u.sqrt-1)))) % 4) + 4) - (res4 (pref (partB u) (u/(u.sqrt+1)))) at e16
  have b17 := b16.rem 4
  obtain ⟨s17,f17,e17⟩ := calcVal .rem 77 e16 ((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).keep hq (by decide)) (room.ok b17 (by decide))
  change s17 77 = (((((1 + 4) - (res4 (pref (partA u) (u.sqrt-1)))) % 4) + 4) - (res4 (pref (partB u) (u/(u.sqrt+1))))) % 4 at e17
  rw [largeVal,split_parts hu0,res4_sub,res4_sub,show res4 1 = 1 by decide]
  exact ⟨_,((((((((((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).seq f10).seq f11).seq f12).seq f13).seq f14).seq f15).seq f16).seq f17).relax (by decide) (by omega),e17⟩


def largeProg := down 110 (.seq entryProg (save 2 110 77))

def Fixed (s t : Mem) := ∀ k, 110 < k → k < 200 → t k = s k

theorem Fixed.get {t : Mem} {r v : ℕ} (h : Fixed s t) (he : s r = v)
    (hr : 110 < r) (hr' : r < 200) : t r = v := (h _ hr hr').trans he

theorem Fixed.trans {t w : Mem} (h : Fixed s t) (g : Fixed t w) : Fixed s w :=
  fun _ hk hk' => (g _ hk hk').trans (h _ hk hk')

theorem large_correct (room : Room N m) (hnN : n < N) (hs : Small s (cutoff n))
    (hn : s 114 = n) (hq : s 113 = 4) (hy : s 112 = cutoff n) (ho : s 111 = 1)
    (hc : s 110 = tailSize n) :
    Bounded m largeProg s (fun t => Tables t n ∧ Fixed s t)
      (300*ticks N*scale n^7) := by
  let I := fun i t => Ready t n i ∧ Fixed s t
  let cost := fun j => 224*ticks N+34*(n/j).sqrt.sqrt+27
  have ht := (tail_le n).trans hnN.le
  have h0 : I (tailSize n) s := ⟨⟨hs,by intros; omega⟩,fun _ _ _ => rfl⟩
  refine (down_correct (p := .seq entryProg (save 2 110 77))
    (Q := fun t => Tables t n ∧ Fixed s t) I cost (room.ok (Fits.atom ht) (by decide))
    h0 hc ?_ ?_).weaken (fun _ h => h) ?_
  · rintro t ⟨⟨h,h'⟩,hf⟩
    exact ⟨⟨h.1,h.2 _ le_rfl,fun j hj => h' _ (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2⟩,hf⟩
  · rintro j hj t ⟨h,hf⟩ he
    have ho' := hf.get ho (by decide) (by decide)
    obtain ⟨w,fw,ew⟩ := entryProg_correct room hnN h (hf.get hn (by decide) (by decide))
      (hf.get hq (by decide) (by decide)) (hf.get hy (by decide) (by decide)) ho' he
      (mem_Ioc.mpr ⟨by omega,hj⟩)
    refine (pre_save room fw (by decide) (by decide : 2 < 4) (by decide) (by decide)
      (fw.keep he (by decide)) (show j+1 ≤ N by omega) ew
      (room.ok (res_fit room _) (by decide))).weaken ?_ (by unfold cost; omega)
    intro v hv
    have hh := slot_large 2 (j+1)
    refine ⟨hv.keep he (by decide) (by omega),hv.keep ho' (by decide) (by omega),
      ⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro a ha
      have := slot_large 0 a
      rw [Function.update_of_ne (by omega : slot 0 a ≠ 110)]
      exact hv.keep (h.1.1 _ ha) (by omega) (by unfold slot; omega)
    · intro a ha
      have := slot_large 1 a
      rw [Function.update_of_ne (by omega : slot 1 a ≠ 110)]
      exact hv.keep (h.1.2 _ ha) (by omega) (by unfold slot; omega)
    · intro a ha ha'
      have := slot_large 2 a
      rw [Function.update_of_ne (by omega : slot 2 a ≠ 110),hv _ (by omega)]
      by_cases e : a = j+1
      · subst a; rw [if_pos rfl]
      rw [if_neg (by unfold slot; omega : slot 2 a ≠ slot 2 (j+1))]
      exact h.2 _ (by omega) ha'
    · intro a ha ha'
      rw [Function.update_of_ne (by omega : a ≠ 110)]
      exact hv.keep (hf _ ha ha') (by omega) (by omega)
  · unfold cost
    simp only [sum_add_distrib,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul]
    have hb := (tail_bound n).trans (Nat.pow_le_pow_right (scale_pos n) (by decide : 3 ≤ 7))
    have h1 := Nat.mul_le_mul_left (ticks N) hb
    have h2 := Nat.le_mul_of_pos_left (scale n^7) (ticks_pos N)
    have h3 := Nat.one_le_pow 7 _ (scale_pos n)
    linarith only [tail_cost n,hb,h1,h2,h3]

end Astra289113.Ram

namespace Astra289113.Ram
open Finset

variable {s t : Mem} {n N m Y : ℕ}

def Stable (d : ℕ) (s t : Mem) := ∀ k, d < k → k < 200 → t k = s k

theorem Stable.get {d r v : ℕ} (h : Stable d s t) (he : s r = v)
    (hr : d < r) (hu : r < 200) : t r = v := (h _ hr hu).trans he

theorem Stable.trans {u : Mem} {d : ℕ} (h : Stable d s t) (g : Stable d t u) :
    Stable d s u := fun _ hk hu => (g _ hk hu).trans (h _ hk hu)

theorem Frame.stable {p : Cmd} {T d j : ℕ} (h : Frame m p s t j T) (hd : j ≤ d) :
    Stable d s t := fun _ hk _ => h.keep rfl (hd.trans_lt hk)

def cutProg : Cmd :=
  (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (constRoot 114 111 2)
    (.one (.calc .div 109 11 111)))
    (constRoot 114 111 15))
    (.one (.calc .add 108 11 111)))
    (.one (.calc .mul 107 108 108)))
    (.one (.calc .mul 106 107 108)))
    (.one (.calc .mul 105 106 106)))
    (.one (.calc .sub 104 109 105)))
    (.one (.calc .sub 112 109 104)))

set_option maxHeartbeats 2000000 in
theorem cutProg_correct (room : Room N m) (hnN : n < N) (hn : s 114 = n) (ho : s 111 = 1) :
    Gives m cutProg s 112 112 (cutoff n) (224*ticks N+7) := by
  have hr : Nat.nthRoot 15 n ≤ n := (Nat.le_self_pow (by decide : 15 ≠ 0) _).trans
    (Nat.pow_nthRoot_le (.inl (by decide)))
  have hz : scale n ≤ N := by unfold scale; omega
  have bz := Fits.atom hz
  have br := Fits.atom ((Nat.sqrt_le_self n).trans hnN.le)
  obtain ⟨s1,f1,e1⟩ := constSqrt_correct room hn ho (by decide) (by decide) hnN.le
  obtain ⟨s2,f2,e2⟩ := copyVal 109 e1 (f1.keep ho (by decide)) (room.ok br (by decide))
  obtain ⟨s3,f3,e3⟩ := constRoot_correct (k := 15) room ((f1.seq f2).keep hn (by decide)) ((f1.seq f2).keep ho (by decide)) (by decide) (by decide) hnN.le (by decide) (by decide)
  obtain ⟨s4,f4,e4⟩ := calcVal .add 108 e3 (((f1.seq f2).seq f3).keep ho (by decide)) (room.ok bz (by decide))
  change s4 108 = scale n at e4
  have b5 := bz.mul bz
  obtain ⟨s5,f5,e5⟩ := calcVal .mul 107 e4 e4 (room.ok b5 (by decide))
  change s5 107 = (scale n) * (scale n) at e5
  have b6 := b5.mul bz
  obtain ⟨s6,f6,e6⟩ := calcVal .mul 106 e5 (f5.keep e4 (by decide)) (room.ok b6 (by decide))
  change s6 106 = ((scale n) * (scale n)) * (scale n) at e6
  have b7 := b6.mul b6
  obtain ⟨s7,f7,e7⟩ := calcVal .mul 105 e6 e6 (room.ok b7 (by decide))
  change s7 105 = (((scale n) * (scale n)) * (scale n)) * (((scale n) * (scale n)) * (scale n)) at e7
  have b8 := br.sub ((((scale n) * (scale n)) * (scale n)) * (((scale n) * (scale n)) * (scale n)))
  obtain ⟨s8,f8,e8⟩ := calcVal .sub 104 (((((f3.seq f4).seq f5).seq f6).seq f7).keep e2 (by decide)) e7 (room.ok b8 (by decide))
  change s8 104 = (n.sqrt) - ((((scale n) * (scale n)) * (scale n)) * (((scale n) * (scale n)) * (scale n))) at e8
  have b9 := br.sub ((n.sqrt) - ((((scale n) * (scale n)) * (scale n)) * (((scale n) * (scale n)) * (scale n))))
  obtain ⟨s9,f9,e9⟩ := calcVal .sub 112 ((((((f3.seq f4).seq f5).seq f6).seq f7).seq f8).keep e2 (by decide)) e8 (room.ok b9 (by decide))
  change s9 112 = (n.sqrt) - ((n.sqrt) - ((((scale n) * (scale n)) * (scale n)) * (((scale n) * (scale n)) * (scale n)))) at e9
  refine ⟨_,((((((((f1.seq f2).seq f3).seq f4).seq f5).seq f6).seq f7).seq f8).seq f9).relax (by decide) (by omega),?_⟩
  rw [e9,show scale n * scale n * scale n * (scale n * scale n * scale n) = scale n^6 by ring]
  unfold cutoff
  omega

def tailProg : Cmd :=
  (.seq (.seq (.one (.calc .add 109 112 111))
    (.one (.calc .mul 108 109 109)))
    (.one (.calc .div 110 114 108)))

set_option maxHeartbeats 2000000 in
theorem tailProg_correct (room : Room N m) (hnN : n < N) (hn : s 114 = n)
    (hy : s 112 = cutoff n) (ho : s 111 = 1) :
    Gives m tailProg s 110 110 (tailSize n) 3 := by
  have byN := Fits.atom ((cut_le n).trans hnN.le)
  have bn := Fits.atom hnN.le
  have bo := Fits.atom (show 1 ≤ N by have := room.two; omega)
  have b1 := byN.add bo room.two
  obtain ⟨s1,f1,e1⟩ := calcVal .add 109 hy ho (room.ok b1 (by decide))
  change s1 109 = (cutoff n) + 1 at e1
  have b2 := b1.mul b1
  obtain ⟨s2,f2,e2⟩ := calcVal .mul 108 e1 e1 (room.ok b2 (by decide))
  change s2 108 = ((cutoff n) + 1) * ((cutoff n) + 1) at e2
  have b3 := bn.div (((cutoff n) + 1) * ((cutoff n) + 1))
  obtain ⟨s3,f3,e3⟩ := calcVal .div 110 ((f1.seq f2).keep hn (by decide)) e2 (room.ok b3 (by decide))
  change s3 110 = n / (((cutoff n) + 1) * ((cutoff n) + 1)) at e3
  rw [tailSize,sq]
  exact ⟨_,((f1.seq f2).seq f3).relax (by decide) le_rfl,e3⟩


def smallProg := Cmd.seq (.one (.calc .div 110 112 111))
  (.seq (muProg 0) (.seq (.one (.set 109 0))
    (.seq (save 1 109 109) (.seq (.one (.calc .div 110 112 111)) (down 110 scanBody)))))

theorem small_correct (room : Room N m) (hy : Y ≤ N)
    (ho : s 111 = 1) (he : s 112 = Y) (hq : s 113 = 4) :
    Bounded m smallProg s (fun t => Small t Y ∧ Fixed s t) (80*ticks N*(Y+1)) := by
  have hm := room.ok (Fits.atom hy) (by decide)
  obtain ⟨u,fu,eu⟩ := copyVal 110 he ho hm
  obtain ⟨v,l,hl,⟨hv,hv'⟩,hl'⟩ := mu_correct room (by decide : 0 < 4) hy eu
    (fu.keep ho (by decide)) (fu.keep he (by decide)) (fu.keep hq (by decide))
  have hz : 0 < m := by omega
  obtain ⟨w,fw,ew⟩ := lit v 109 hz
  obtain ⟨x,o,hx,hw,ho'⟩ := save_correct room (by decide : 1 < 4) (by decide)
    (by decide) ew (Nat.zero_le N) ew hz
  have hfx : Fixed s x := by
    intro k hk hk'
    exact hw.keep (fw.keep (hv.read (fu.keep (rfl : s k = _) hk) hk hk') (by omega))
      (by omega) (by have := slot_large 1 0; omega)
  obtain ⟨y,fy,ey⟩ := copyVal 110 (hfx.get he (by decide) (by decide))
    (hfx.get ho (by decide) (by decide)) hm
  have hfy := hfx.trans (fy.stable (le_refl 110))
  obtain ⟨z,a,ha,⟨hs,hz'⟩,ha'⟩ := scan_correct room hy ey
    (hfy.get ho (by decide) (by decide)) (hfy.get he (by decide) (by decide))
    (hfy.get hq (by decide) (by decide)) (by
      intro j hj
      have := slot_large 0 j
      exact fy.keep (hw.keep (fw.keep (hv' _ hj) (by omega)) (by omega)
        (by unfold slot; omega)) (by omega))
    (fy.keep (by rw [hw _ (by decide),if_pos rfl]) (by decide))
  obtain ⟨l1,hl1,hl1',_⟩ := fu
  obtain ⟨l2,hl2,hl2',_⟩ := fw
  obtain ⟨l3,hl3,hl3',_⟩ := fy
  refine ⟨_,_,.seq hl1 (.seq hl (.seq hl2 (.seq hx (.seq hl3 ha)))),
    ⟨hs,hfy.trans hz'⟩,?_⟩
  nlinarith [ticks_pos N,Nat.mul_le_mul_right Y (ticks_pos N)]

def fillProg := Cmd.seq smallProg (.seq tailProg largeProg)

theorem fill_correct (room : Room N m) (hnN : n < N) (hn : s 114 = n)
    (hy : s 112 = cutoff n) (ho : s 111 = 1) (hq : s 113 = 4) :
    Bounded m fillProg s (fun t => Tables t n ∧ Fixed s t) (500*ticks N*scale n^7) := by
  obtain ⟨u,a,ha,⟨hs,hu⟩,ha'⟩ := small_correct room ((cut_le n).trans hnN.le) ho hy hq
  obtain ⟨v,fv,ev⟩ := tailProg_correct room hnN (hu.get hn (by decide) (by decide))
    (hu.get hy (by decide) (by decide)) (hu.get ho (by decide) (by decide))
  have hv := hu.trans (fv.stable le_rfl)
  have hvs : Small v (cutoff n) :=
    ⟨fun j hj => fv.keep (hs.1 _ hj) (lt_trans (by decide) (slot_large _ _)),
      fun j hj => fv.keep (hs.2 _ hj) (lt_trans (by decide) (slot_large _ _))⟩
  obtain ⟨w,c,hc,⟨ht,hw⟩,hc'⟩ := large_correct room hnN hvs
    (hv.get hn (by decide) (by decide)) (hv.get hq (by decide) (by decide))
    (hv.get hy (by decide) (by decide)) (hv.get ho (by decide) (by decide)) ev
  obtain ⟨b,hb,hb',_⟩ := fv
  refine ⟨_,_,.seq ha (.seq hb hc),⟨ht,hv.trans hw⟩,?_⟩
  have h1 := Nat.mul_le_mul_left (ticks N) (cutoff_seven n)
  have h2 := Nat.le_mul_of_pos_right (ticks N) (Nat.one_le_pow 7 _ (scale_pos n))
  linarith only [ha',hb',hc',h1,h2,ticks_pos N]

def finishU : Cmd :=
  .seq tailProg (.seq (.one (.calc .div 92 113 111))
    (.seq (.one (.calc .div 91 111 111)) (.seq (.one (.calc .div 90 114 111))
    (.seq (.one (.calc .div 89 112 111)) (.seq (.one (.calc .div 88 110 111)) uSumProg)))))

theorem finishU_correct (room : Room N m) (hnN : n < N) (ht : Tables s n)
    (hn : s 114 = n) (hy : s 112 = cutoff n) (ho : s 111 = 1) (hq : s 113 = 4) :
    Gives m finishU s 110 81 (res4 (U n)) (100000*scale n^7*ticks N^4+8) := by
  have hm := room.small
  obtain ⟨u,f1,e1⟩ := tailProg_correct room hnN hn hy ho
  obtain ⟨v,f2,e2⟩ := copyVal (m := m) 92 (f1.keep hq (by decide))
    (f1.keep ho (by decide)) (by omega)
  have h2 := f1.seq f2
  obtain ⟨w,f3,e3⟩ := copyVal (m := m) 91 (h2.keep ho (by decide))
    (h2.keep ho (by decide)) (by omega)
  have h3 := h2.seq f3
  obtain ⟨x,f4,e4⟩ := copyVal 90 (h3.keep hn (by decide))
    (h3.keep ho (by decide)) (room.ok (Fits.atom hnN.le) (by decide))
  have h4 := h3.seq f4
  obtain ⟨y,f5,e5⟩ := copyVal 89 (h4.keep hy (by decide))
    (h4.keep ho (by decide)) (room.ok (Fits.atom ((cut_le n).trans hnN.le)) (by decide))
  have h5 := h4.seq f5
  obtain ⟨z,f6,e6⟩ := copyVal 88 ((((f2.seq f3).seq f4).seq f5).keep e1 (by decide))
    (h5.keep ho (by decide)) (room.ok (Fits.atom ((tail_le n).trans hnN.le)) (by decide))
  have h := uSum_correct room hnN (ht.keep (h5.seq f6) (by decide))
    ((((f3.seq f4).seq f5).seq f6).keep e2 (by decide))
    (((f4.seq f5).seq f6).keep e3 (by decide)) ((f5.seq f6).keep e4 (by decide))
    (f6.keep e5 (by decide)) e6
  exact ((((((h.pre f6).pre f5).pre f4).pre f3).pre f2).pre f1).relax (by decide) (by omega)

def uInit : Cmd :=
  .seq (.seq (.seq (.one (.set 113 4)) (.one (.set 111 1))) cutProg) (.one (.set 111 1))
def uProg := Cmd.seq uInit (.seq fillProg finishU)

theorem u_correct (room : Room N m) (hnN : n < N) (hn : s 114 = n) :
    Bounded m uProg s (fun t => t 81 = res4 (U n) ∧ Stable 113 s t)
      (101000*scale n^7*ticks N^4) := by
  have hm := room.small
  have h1 : 1 < m := by omega
  obtain ⟨u,fu,eu⟩ := lit s 113 (by omega : 4 < m)
  obtain ⟨v,fv,ev⟩ := lit u 111 h1
  obtain ⟨w,fw,ew⟩ := cutProg_correct room hnN ((fu.seq fv).keep hn (by decide)) ev
  obtain ⟨x,fx,ex⟩ := lit w 111 h1
  have f := ((fu.seq fv).seq fw).seq fx
  have hq := ((fv.seq fw).seq fx).keep eu (by decide)
  have hy := fx.keep ew (by decide)
  have hn' := f.keep hn (by decide)
  obtain ⟨y,l,hl,⟨ht,hf⟩,hl'⟩ := fill_correct room hnN hn' hy ex hq
  obtain ⟨z,fz,ez⟩ := finishU_correct room hnN ht (hf.get hn' (by decide) (by decide))
    (hf.get hy (by decide) (by decide)) (hf.get ex (by decide) (by decide))
    (hf.get hq (by decide) (by decide))
  have hst : Stable 113 x y := fun _ h h' => hf _ (by omega) h'
  have hz := ((f.stable (by decide : _ ≤ 113)).trans hst).trans (fz.stable (by decide))
  obtain ⟨a,ha,ha',_⟩ := f
  obtain ⟨b,hb,hb',_⟩ := fz
  refine ⟨_,_,.seq ha (.seq hl hb),⟨ez,hz⟩,?_⟩
  have h2 := Nat.le_mul_of_pos_right (ticks N) (Nat.one_le_pow 7 _ (scale_pos n))
  have h3 := Nat.mul_le_mul_left (scale n^7) (Nat.le_self_pow (by decide : 4 ≠ 0) (ticks N))
  linarith only [ha',hb',hl',ticks_pos N,h2,h3]

end Astra289113.Ram

namespace Astra289113.Ram
open OMA.S_mo_289113

def logInit : List Act :=
  [.set 138 2,.set 140 0,.calc .div 139 150 141,.calc .sub 137 139 141]
def logStep : List Act :=
  [.calc .div 139 139 138,.calc .add 140 140 141,.calc .sub 137 139 141]
def logProg := Cmd.seq (block logInit) (.loop 137 (block logStep))

variable {s : Mem} {n m N a : ℕ}

theorem log_loop (hn : n < m) (hm : a+n.log2 < m)
    (hs : s 139 = n) (ha : s 140 = a) (ho : s 141 = 1) (ht : s 138 = 2) (hg : s 137 = n-1) :
    Gives m (.loop 137 (block logStep)) s 140 140 (a+n.log2) (5*n.log2+1) := by
  induction n using Nat.strong_induction_on generalizing s a with
  | h n ih =>
    rw [Nat.log2_def] at hm ⊢
    by_cases h : 2 ≤ n
    · rw [if_pos h] at hm ⊢
      let t := eval m logStep s
      have hu : Unchanged 0 141 s t := unchanged_block (by simp [logStep,Act.dst])
      have he : t 139 = n/2 ∧ t 140 = a+1 ∧ t 138 = 2 ∧ t 137 = n/2-1 := by
        simp [t,eval,logStep,Act.exec,Act.val,Act.dst,Op.eval,hs,ha,ho,ht,
          Nat.mod_eq_of_lt (show n/2 < m by omega),Nat.mod_eq_of_lt (show a+1 < m by omega),
          Nat.mod_eq_of_lt (show n/2-1 < m by omega)]
      obtain ⟨u,⟨l,hl,hl',hf⟩,eu⟩ := ih (n/2) (by omega) (a := a+1) (by omega) (by omega)
        he.1 he.2.1 ((hu _ (by decide)).trans ho) he.2.2.1 he.2.2.2
      exact ⟨u,⟨_,.next (by omega : s 137 ≠ 0) (run_block logStep _ _) hl,
        by change l+(1+(3+1)) ≤ _; omega,fun k hk => (hf _ hk).trans (hu k (by omega))⟩,
        by omega⟩
    · rw [if_neg h] at hm ⊢
      exact ⟨_,⟨_,.stop (by omega : s 137 = 0),le_rfl,fun _ _ => rfl⟩,ha⟩

theorem log_correct (room : Room N m) (hnN : n < N) (hn : s 150 = n) (ho : s 141 = 1) :
    Gives m logProg s 140 140 n.log2 (5*ticks N) := by
  have hm := room.ok (Fits.atom hnN.le) (by decide)
  have hh := room.small
  let t := eval m logInit s
  have hu : Frame m (block logInit) s t 140 4 :=
    ⟨_,run_block _ _ _,le_rfl,fun k hk => unchanged_block (l := logInit)
      (lo := 0) (hi := 141) (by simp [logInit,Act.dst]) k (by omega)⟩
  have he : t 139 = n ∧ t 140 = 0 ∧ t 138 = 2 ∧ t 137 = n-1 := by
    simp [t,eval,logInit,Act.exec,Act.val,Act.dst,Op.eval,hn,ho,Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (show 2 < m by omega),Nat.mod_eq_of_lt (show n-1 < m by omega)]
  have g := log_loop hm (by have := Nat.log2_le_self n; omega : 0+n.log2 < m)
    he.1 he.2.1 (hu.keep ho (by decide)) he.2.2.1 he.2.2.2
  rw [zero_add] at g
  have := ticks_le hnN.le
  exact (g.pre hu).relax (by decide) (by unfold ticks at *; omega)

end Astra289113.Ram

namespace Astra289113.Ram
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {s t : Mem} {n N m k : ℕ}

def expTerm (n k : ℕ) := μ k * (U (Nat.nthRoot k n) - 1)

def evalRoot :=
  Cmd.seq (.seq (.seq (.one (.calc .div 1 140 141)) (.one (.calc .div 0 150 141)))
    rootProg) (.one (.calc .div 114 11 141))

theorem root_le {k n : ℕ} (hk : 0 < k) : Nat.nthRoot k n ≤ n :=
  (Nat.le_self_pow hk.ne' _).trans (Nat.pow_nthRoot_le (.inl hk.ne'))

theorem evalRoot_correct (room : Room N m) (hnN : n < N)
    (hk : k ∈ Ioc 0 n.log2) (hn : s 150 = n) (ho : s 141 = 1) (he : s 140 = k) :
    Gives m evalRoot s 114 114 (Nat.nthRoot k n) (30*ticks N^2) := by
  obtain ⟨hp,hl⟩ := mem_Ioc.mp hk
  have hkN := (hl.trans (Nat.log2_le_self n)).trans hnN.le
  have hkm := room.ok (Fits.atom hkN) (by decide)
  obtain ⟨u,fu,eu⟩ := copyVal 1 he ho hkm
  obtain ⟨v,fv,ev⟩ := copyVal 0 (fu.keep hn (by decide)) (fu.keep ho (by decide))
    (room.ok (Fits.atom hnN.le) (by decide))
  obtain ⟨w,fw,ew⟩ := root_frame room ev (fv.keep eu (by decide)) hnN.le hp.ne' hkm
  have h := (fu.seq fv).seq fw
  have g := copyVal 114 ew (h.keep ho (by decide))
    (room.ok (Fits.atom ((root_le hp).trans hnN.le)) (by decide))
  have hk' : k ≤ ticks N := (hl.trans (Nat.le_succ _)).trans (ticks_le hnN.le)
  exact (g.pre h).relax (by decide) (by nlinarith only [hk',ticks_pos N])

def muSetup : List Act :=
  [.set 113 4,.set 111 1,.calc .div 112 140 111,.calc .div 110 140 111]

def muAt := Cmd.seq (block muSetup) (.seq (muProg 3) (fetch 3 140))

theorem muAt_correct (room : Room N m) (hk : 0 < k) (hkN : k ≤ N) (hkt : k ≤ ticks N)
    (he : s 140 = k) :
    Bounded m muAt s (fun t => t 0 = res4 (μ k) ∧ Stable 113 s t) (100*ticks N^2) := by
  let t := eval m muSetup s
  have hm := room.ok (Fits.atom hkN) (by decide)
  have hh := room.small
  have ht : t 110 = k ∧ t 111 = 1 ∧ t 112 = k ∧ t 113 = 4 := by
    simp [t,eval,muSetup,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,he,
      Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt (show 4 < m by omega),
      Nat.mod_eq_of_lt hm]
  have ht' : Stable 113 s t := fun j hj _ => unchanged_block (lo := 0) (hi := 114)
    (l := muSetup) (by simp [muSetup,Act.dst]) j (by omega)
  obtain ⟨u,l,hl,⟨hu,he'⟩,hl'⟩ := mu_correct room (by decide : 3 < 4) hkN
    ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  have hs : Stable 113 s u := ht'.trans fun j hj hj' =>
    hu.read (rfl : t j = _) (by omega) hj'
  obtain ⟨v,fv,ev⟩ := fetch_correct (b := 3) room (by decide) (by decide)
    (hs.get he (by decide) (by decide)) hkN (he' _ (mem_Ioc.mpr ⟨hk,le_rfl⟩))
    ((res4_lt _).trans (by omega))
  have hv := hs.trans (fv.stable (by decide))
  obtain ⟨o,hv',ho,_⟩ := fv
  refine ⟨v,_,.seq (run_block muSetup _ _) (.seq hl hv'),⟨ev,hv⟩,?_⟩
  change o+l+4 ≤ _
  nlinarith only [ho,hl',hkt,ticks_pos N,Nat.mul_le_mul_left (ticks N) hkt]

def addExp : List Act :=
  [.calc .add 121 130 142,.calc .sub 121 121 141,.calc .rem 121 121 142,
    .calc .mul 120 0 121,.calc .rem 120 120 142,.calc .add 143 143 120,
    .calc .rem 143 143 142]

set_option maxHeartbeats 1000000 in
theorem addExp_correct {a b c : ℤ} (hm : 16 < m) (ha : s 143 = res4 a)
    (hb : s 0 = res4 b) (hc : s 130 = res4 c) (ho : s 141 = 1) (hq : s 142 = 4) :
    let t := eval m addExp s
    t 143 = res4 (a + b*(c-1)) ∧ t 140 = s 140 ∧ t 141 = 1 ∧ t 142 = 4 ∧ Stable 143 s t := by
  have h1 := res4_lt a
  have h2 := res4_lt b
  have h3 := res4_lt c
  have h4 := Nat.mod_eq_of_lt (show res4 c+4 < m by omega)
  have h5 := Nat.mod_eq_of_lt (show res4 c+4-1 < m by omega)
  have h6 := Nat.mod_eq_of_lt (show (res4 c+4-1)%4 < m by omega)
  have h7 := Nat.mod_eq_of_lt (show res4 b*((res4 c+4-1)%4) < m by
    have := Nat.mul_le_mul (show res4 b ≤ 3 by omega) (show (res4 c+4-1)%4 ≤ 3 by omega)
    omega)
  have h8 := Nat.mod_eq_of_lt (show (res4 b*((res4 c+4-1)%4))%4 < m by omega)
  have h9 := Nat.mod_eq_of_lt (show res4 a + (res4 b*((res4 c+4-1)%4))%4 < m by omega)
  have h10 := Nat.mod_eq_of_lt (show (res4 a + (res4 b*((res4 c+4-1)%4))%4)%4 < m by omega)
  have hu : Stable 143 s (eval m addExp s) := fun j hj _ =>
    unchanged_block (lo := 0) (hi := 144) (l := addExp) (by simp [addExp,Act.dst]) j (by omega)
  refine ⟨?_,?_,?_,?_,hu⟩
  all_goals simp (disch := decide) only [Function.update_self,Function.update_of_ne,addExp,eval,Act.exec,Act.val,Act.dst,OMA.S_mo_289113.Op.eval,
    ha,hb,hc,ho,hq,res4_add,res4_mul,res4_sub,show res4 1 = 1 by decide,
    h4,h5,h6,h7,h8,h9,h10]

def expBody := Cmd.seq evalRoot (.seq uProg (.seq (.one (.calc .div 130 81 141))
  (.seq muAt (block addExp))))

def expTime (n N : ℕ) := 102000*scale n^7*ticks N^4

theorem expBody_correct {a : ℤ} (room : Room N m) (hnN : n < N)
    (hk : k ∈ Ioc 0 n.log2) (hn : s 150 = n) (ho : s 141 = 1) (he : s 140 = k)
    (hq : s 142 = 4) (ha : s 143 = res4 a) :
    Bounded m expBody s (fun t => t 143 = res4 (a + expTerm n k) ∧ t 140 = k ∧
      t 141 = 1 ∧ t 142 = 4 ∧ Stable 143 s t) (expTime n N) := by
  obtain ⟨hp,hl⟩ := mem_Ioc.mp hk
  have hkN := (hl.trans (Nat.log2_le_self n)).trans hnN.le
  have hkt : k ≤ ticks N := (hl.trans (Nat.le_succ _)).trans (ticks_le hnN.le)
  obtain ⟨u,fu,eu⟩ := evalRoot_correct room hnN hk hn ho he
  obtain ⟨v,l,hlv,⟨ev,hv⟩,hlv'⟩ := u_correct room ((root_le hp).trans_lt hnN) eu
  have hs := (fu.stable le_rfl).trans (show Stable 114 u v from fun j h h' =>
    hv j (by omega) h')
  obtain ⟨w,fw,ew⟩ := copyVal 130 ev (hs.get ho (by decide) (by decide))
    (room.ok (res_fit room _) (by decide))
  have hw : Stable 130 s w :=
    (show Stable 130 s v from fun j h h' => hs j (by omega) h').trans (fw.stable le_rfl)
  obtain ⟨x,o,hx,⟨ex,hux⟩,hx'⟩ := muAt_correct room hp hkN hkt (hw.get he (by decide) (by decide))
  have hg := hw.trans (show Stable 130 w x from fun j h h' => hux j (by omega) h')
  obtain ⟨e1,e2,e3,e4,e5⟩ := addExp_correct room.small (hg.get ha (by decide) (by decide)) ex
    (hux.get ew (by decide) (by decide)) (hg.get ho (by decide) (by decide))
    (hg.get hq (by decide) (by decide))
  obtain ⟨b,hb,hb',_⟩ := fu
  obtain ⟨c,hc,hc',_⟩ := fw
  refine ⟨_,_,.seq hb (.seq hlv (.seq hc (.seq hx (run_block addExp _ _)))),
    ⟨e1,e2.trans (hg.get he (by decide) (by decide)),e3,e4,
      fun j hj hj' => (e5 j hj hj').trans (hg j (by omega) hj')⟩,?_⟩
  have hbnd : scale (Nat.nthRoot k n) ≤ scale n := by
    unfold scale
    apply Nat.succ_le_succ
    apply (Nat.le_nthRoot_iff (by decide : 15 ≠ 0)).mpr
    exact (Nat.pow_nthRoot_le (.inl (by decide))).trans (root_le hp)
  have h1 := Nat.mul_le_mul_right (ticks N^4) (Nat.pow_le_pow_left hbnd 7)
  have h2 := Nat.le_mul_of_pos_left (ticks N^4) (Nat.one_le_pow 7 _ (scale_pos n))
  have h3 := Nat.pow_le_pow_right (ticks_pos N) (by decide : 2 ≤ 4)
  have h4 := Nat.one_le_pow 2 _ (ticks_pos N)
  change 7+o+c+l+b ≤ _
  unfold expTime
  linarith only [hb',hc',hx',hlv',h1,h2,h3,h4]

end Astra289113.Ram

namespace Astra289113.Ram
open Finset

def expInv (s : Mem) (n j : ℕ) (t : Mem) :=
  t 143 = res4 (∑ k ∈ Ioc j n.log2, expTerm n k) ∧ t 141 = 1 ∧ t 142 = 4 ∧ Stable 143 s t

def expLoop := down 140 expBody

theorem expLoop_correct {s : Mem} {n m N : ℕ} (room : Room N m) (hnN : n < N)
    (hn : s 150 = n) (ho : s 141 = 1) (he : s 140 = n.log2)
    (hq : s 142 = 4) (ha : s 143 = 0) :
    Bounded m expLoop s (fun t => t 143 = res4 (twicePi n) ∧ Stable 143 s t)
      (103000*scale n^7*ticks N^5) := by
  have h0 : expInv s n n.log2 s := by
    refine ⟨?_,ho,hq,fun _ _ _ => rfl⟩
    simp [ha,res4]
  have hm := room.ok (Fits.atom ((Nat.log2_le_self n).trans hnN.le)) (by decide)
  refine (down_correct (p := expBody)
    (Q := fun t => t 143 = res4 (twicePi n) ∧ Stable 143 s t) (expInv s n)
    (fun _ => expTime n N) hm h0 he (fun _ h => ⟨h.1,h.2.2.2⟩) ?_).weaken (fun _ h => h) ?_
  · rintro j hj t ⟨ht,ht1,ht2,hf⟩ htc
    have hc := expBody_correct room hnN (mem_Ioc.mpr ⟨Nat.succ_pos j,hj⟩)
      (hf.get hn (by decide) (by decide)) ht1 htc ht2 ht
    refine hc.weaken ?_ le_rfl
    rintro w ⟨hw,hw1,hw2,hw3,hg⟩
    refine ⟨hw1,hw2,?_,?_,?_,?_⟩
    · rw [Function.update_of_ne (by decide : (143:ℕ) ≠ 140),hw,
        ← sum_Ioc_consecutive (expTerm n) (Nat.le_succ j) hj,
        show Ioc j (j+1) = {j+1} by ext; simp,sum_singleton,add_comm]
    · exact (Function.update_of_ne (by decide : (141:ℕ) ≠ 140) _ _).trans hw2
    · exact (Function.update_of_ne (by decide : (142:ℕ) ≠ 140) _ _).trans hw3
    · intro i hi hi'
      rw [Function.update_of_ne (by omega : i ≠ 140)]
      exact (hf.trans hg) _ hi hi'
  · rw [sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul]
    have ht : n.log2 ≤ ticks N := (Nat.le_succ _).trans (ticks_le hnN.le)
    have h1 := Nat.mul_le_mul_right (expTime n N) ht
    have h2 := Nat.le_mul_of_pos_left (ticks N^5) (Nat.one_le_pow 7 _ (scale_pos n))
    have h3 := Nat.le_self_pow (by decide : 5 ≠ 0) (ticks N)
    unfold expTime at *
    linarith only [ht,h1,h2,h3,ticks_pos N]

def prefixInit : List Act := [.set 144 1,.set 143 0,.set 142 4,.set 141 1]
def prefixProg := Cmd.seq (block prefixInit) (.seq logProg (.seq expLoop (.one (.calc .div 149 143 144))))

theorem prefix_bound : PrefixBound prefixProg 104000 5 := by
  intro s n m N room _ hnN hn
  let t := eval m prefixInit s
  have hm := room.small
  have ht : t 144 = 1 ∧ t 143 = 0 ∧ t 142 = 4 ∧ t 141 = 1 := by
    simp [t,prefixInit,eval,Act.exec,Act.val,Act.dst,Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (show 4 < m by omega)]
  have hf : Frame m (block prefixInit) s t 144 4 :=
    ⟨_,run_block _ _ _,le_rfl,fun i hi => unchanged_block (l := prefixInit)
      (lo := 0) (hi := 145) (by simp [prefixInit,Act.dst]) i (by omega)⟩
  obtain ⟨u,fu,eu⟩ := log_correct room hnN (hf.keep hn (by decide)) ht.2.2.2
  have g := hf.seq fu
  obtain ⟨v,j,hj,⟨hv,hs⟩,hj'⟩ := expLoop_correct room hnN (g.keep hn (by decide))
    (fu.keep ht.2.2.2 (by decide)) eu (fu.keep ht.2.2.1 (by decide)) (fu.keep ht.2.1 (by decide))
  obtain ⟨w,fw,ew⟩ := copyVal 149 hv
    (hs.get (fu.keep ht.1 (by decide)) (by decide) (by decide))
    (room.ok (res_fit room _) (by decide))
  have he (i : ℕ) (hi : 149 < i) (hi' : i < 200) : w i = s i :=
    fw.keep (hs.get (g.keep rfl (by omega)) (by omega) hi') hi
  have h151 := he 151 (by decide) (by decide)
  have h152 := he 152 (by decide) (by decide)
  obtain ⟨a,ha,ha',_⟩ := hf
  obtain ⟨b,hb,hb',_⟩ := fu
  obtain ⟨c,hc,hc',_⟩ := fw
  refine ⟨w,_,.seq ha (.seq hb (.seq hj hc)),⟨ew,h151,h152⟩,?_⟩
  have h2 := Nat.le_mul_of_pos_left (ticks N^5) (Nat.one_le_pow 7 _ (scale_pos n))
  have h3 := Nat.le_self_pow (by decide : 5 ≠ 0) (ticks N)
  linarith only [ha',hb',hc',hj',h2,h3,ticks_pos N]

theorem program_bound : ProgramBound (mainProg prefixProg) 24 5 (512*104000+13) := by
  simpa only [Nat.cast_ofNat] using main_bound prefix_bound

end Astra289113.Ram

open Astra289113 Astra289113.Ram

theorem OMA.solution : type_of% @OMA.S_mo_289113.main := by
  intro c ε _ _ he
  obtain ⟨C,hC,h⟩ := from_prefix prefix_bound c ε he
  refine ⟨(mainProg prefixProg).code,24,C,by decide,hC,?_⟩
  intro X a b hx ha hab hb _
  exact h X a b hx ha hab hb
