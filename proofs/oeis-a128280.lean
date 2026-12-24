import OMAStatements.S_oeis_a128280
import Mathlib

/-!
A128280: unconditional bijectivity via an exceptional-set bound for prime differences.
We prove both auxiliary estimates in this file. All finite windows and cutoffs are
chosen in the proof. No assertion on a fixed nonzero prime difference is needed.
For provenance see the credits in the corresponding sections below.
-/

section

/-!
A128280. A sufficient estimate on differences of primes.
The two inputs concern prime supply and an averaged prime-pair estimate.
Credit to TunaTuskW for the candidate, injectivity and parity lemmas below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/117605
Credit to RoaringRagnar, desk note 647257, for the missing-neighbor observation.
-- Source: https://lefttosolve.com/p/oeis-a128280
-/
namespace PrimeWalk
open OMA.S_oeis_a128280
open Finset

-- R1 lemmas begin
lemma candidate_nonempty (p : List ℕ) :
    ({m : ℕ | m ∉ p ∧ (p.getLastD 0 + m).Prime}).Nonempty := by
  have hle : ∀ x ∈ p, x ≤ p.foldl max 0 := by
    have hgen : ∀ (init : ℕ) (xs : List ℕ),
        init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
      intro init xs
      induction xs generalizing init with
      | nil => exact ⟨le_rfl, by simp⟩
      | cons y ys ih =>
        obtain ⟨h1, h2⟩ := ih (max init y)
        refine ⟨le_trans (le_max_left init y) h1, ?_⟩
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_trans (le_max_right init x) h1
        · exact h2 x hx
    exact (hgen 0 p).2
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (p.foldl max 0 + p.getLastD 0 + 1)
  refine ⟨q - p.getLastD 0, ?_, ?_⟩
  · intro hmem
    have := hle _ hmem
    omega
  · have heq : p.getLastD 0 + (q - p.getLastD 0) = q := by omega
    rwa [heq]

lemma a_succ_eq (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ (a n + m).Prime} := by
  unfold a
  rw [pre, List.getLastD_concat]

lemma a_succ_spec (n : ℕ) :
    a (n + 1) ∉ pre n ∧ (a n + a (n + 1)).Prime := by
  rw [a_succ_eq]
  exact Nat.sInf_mem (candidate_nonempty (pre n))

lemma a_mem_pre {i n : ℕ} (h : i ≤ n) : a i ∈ pre n := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp [a, pre]
  | succ k ih =>
    by_cases hik : i ≤ k
    · rw [pre]
      exact List.mem_append_left _ (ih hik)
    · have hi : i = k + 1 := by omega
      subst hi
      rw [a_succ_eq, pre]
      simp [a]

lemma a_injective : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    cases j with
    | zero => omega
    | succ k =>
      have hmem : a i ∈ pre k := a_mem_pre (by omega)
      rw [hij] at hmem
      exact (a_succ_spec k).1 hmem
  · rfl
  · exfalso
    cases i with
    | zero => omega
    | succ k =>
      have hmem : a j ∈ pre k := a_mem_pre (by omega)
      rw [← hij] at hmem
      exact (a_succ_spec k).1 hmem

lemma a_zero : a 0 = 0 := by
  rfl

lemma a_one : a 1 = 2 := by
  have hspec := a_succ_spec 0
  have hle : a 1 ≤ 2 := by
    rw [a_succ_eq]
    apply Nat.sInf_le
    refine ⟨by simp [pre], by rw [a_zero]; norm_num⟩
  have hne0 : a 1 ≠ 0 := fun h => absurd (a_injective (h.trans a_zero.symm)) (by decide)
  have hne1 : a 1 ≠ 1 := by
    intro h
    have hp := hspec.2
    rw [a_zero, h] at hp
    norm_num at hp
  omega

lemma a_two : a 2 = 1 := by
  have hpre1 : pre 1 = [0, 2] := by
    have h1 : sInf {m : ℕ | m ∉ pre 0 ∧ ((pre 0).getLastD 0 + m).Prime} = 2 := by
      have := a_succ_eq 0
      unfold a at this
      rw [← this]
      exact a_one
    rw [pre, h1]
    rfl
  have hspec := a_succ_spec 1
  have hle : a 2 ≤ 1 := by
    rw [a_succ_eq]
    apply Nat.sInf_le
    refine ⟨by simp [hpre1], by rw [a_one]; norm_num⟩
  have hne0 : a 2 ≠ 0 := fun h => hspec.1 (by simp [hpre1, ← h])
  omega

lemma odd_sum_of_ge_one {n : ℕ} (hn : 1 ≤ n) : Odd (a n + a (n + 1)) := by
  have hp : (a n + a (n + 1)).Prime := (a_succ_spec n).2
  have hne0 : a n ≠ 0 := fun h => by
    have := a_injective (h.trans a_zero.symm)
    omega
  have hne0' : a (n + 1) ≠ 0 := fun h => by
    have := a_injective (h.trans a_zero.symm)
    omega
  have hne : a n ≠ a (n + 1) := fun h => by
    have := a_injective h
    omega
  have hgt2 : a n + a (n + 1) ≠ 2 := by omega
  exact hp.odd_of_ne_two hgt2

lemma a_parity_alt (k : ℕ) : Even (a (2 * k + 1)) ∧ Odd (a (2 * k + 2)) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by norm_num, show 2 * 0 + 2 = 2 by norm_num, a_one, a_two]
    exact ⟨by decide, by decide⟩
  | succ j ih =>
    have hodd1 : Odd (a (2 * j + 2) + a (2 * j + 3)) := odd_sum_of_ge_one (by omega)
    have hev : Even (a (2 * j + 3)) := by
      obtain ⟨r, hr⟩ := ih.2
      obtain ⟨s, hs⟩ := hodd1
      exact ⟨s - r, by omega⟩
    have hodd2 : Odd (a (2 * j + 3) + a (2 * j + 4)) := odd_sum_of_ge_one (by omega)
    have hodd_next : Odd (a (2 * j + 4)) := by
      obtain ⟨r, hr⟩ := hev
      obtain ⟨s, hs⟩ := hodd2
      exact ⟨s - r, by omega⟩
    exact ⟨by simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] using hev,
           by simpa [show 2 * (j + 1) + 2 = 2 * j + 4 by omega] using hodd_next⟩

-- R1 lemmas end

lemma mem_index {v n : ℕ} (hv : v ∈ pre n) : ∃ j, a j = v := by
  induction n with
  | zero =>
    simp [pre] at hv
    exact ⟨0, a_zero.trans hv.symm⟩
  | succ n ih =>
    rw [pre, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv|hv
    · exact ih hv
    · exact ⟨n+1, (a_succ_eq n).trans hv.symm⟩

lemma greedy {v n : ℕ} (hv : ¬ ∃ j, a j = v) (hp : (a n + v).Prime) :
    a (n+1) ≤ v := by
  rw [a_succ_eq]
  exact Nat.sInf_le ⟨fun h => hv (mem_index h), hp⟩

-- Only finitely many visited neighbors of an omitted m are possible.
lemma omitted_tail {m : ℕ} (hm : ¬ ∃ j, a j = m) :
    ∃ B : ℕ, ∀ p > B, p.Prime → ¬ ∃ j, a j = p - m := by
  let S := {j : ℕ | a (j+1) ≤ m}
  have hi : Function.Injective (fun j : ℕ => a (j+1)) :=
    fun _ _ h => Nat.succ.inj (a_injective h)
  have hf : S.Finite :=
    (Set.finite_Iic m).preimage hi.injOn
  obtain ⟨K, hK⟩ := (hf.image a).bddAbove
  refine ⟨K+m, ?_⟩
  intro p hp hpr hex
  obtain ⟨j,hj⟩ := hex
  have hsum : a j + m = p := by omega
  have hjs : j ∈ S := greedy hm (hsum.symm ▸ hpr : Nat.Prime (a j + m))
  have : a j ≤ K := hK (Set.mem_image_of_mem a hjs)
  omega

lemma pre_card (n : ℕ) : (pre n).toFinset.card ≤ n+1 := by
  have : (pre n).length = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pre, ih]
  exact (List.toFinset_card_le _).trans this.le

lemma long_prefix {X Y : ℕ}
    (hp : ∀ z ≤ X, 10 * Y < ((range (X+1)).filter (fun d => Nat.Prime (z+d))).card) :
    ∀ n ≤ 10 * Y, a n ≤ X := by
  intro n
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    intro hn
    have hbig := hp (a n) (ih (by omega))
    obtain ⟨d, hd, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt ((pre_card n).trans hn) hbig)
    rw [mem_filter, mem_range] at hd
    rw [a_succ_eq]
    exact le_trans (Nat.sInf_le ⟨fun h => hu (List.mem_toFinset.mpr h), hd.2⟩) (by omega)

theorem solve (windows :
  ∀ B : ℕ, ∃ X Y : ℕ, B < Y ∧
    (∀ z ≤ X, 10 * Y < ((range (X+1)).filter (fun d => Nat.Prime (z+d))).card) ∧
    ∃ E : Finset ℕ, E.card ≤ Y ∧
      ∀ h ≤ X, Even h → h ∉ E →
        ∃ p : ℕ, Y < p ∧ p ≤ 2 * Y ∧ p.Prime ∧ (p+h).Prime) : Function.Bijective a := by
  classical
  refine ⟨a_injective, ?_⟩
  intro m
  by_contra hm
  obtain ⟨B, hB⟩ := omitted_tail hm
  obtain ⟨X,Y,hY,hP,E,hE,hgap⟩ := windows (B+m+4)
  have hb := long_prefix hP
  obtain ⟨idx, hi, hpar, hidx⟩ :
      ∃ idx : ℕ → ℕ, Function.Injective idx ∧
        (∀ j, a (idx j) % 2 = m % 2) ∧ (∀ j, idx j ≤ 2*j+2) := by
    rcases Nat.even_or_odd m with ⟨t,ht⟩|⟨t,ht⟩
    · refine ⟨fun j => 2*j+1, fun i j h => by change 2*i+1 = 2*j+1 at h; omega, fun j => ?_, fun j => by change 2*j+1 ≤ 2*j+2; omega⟩
      change a (2*j+1) % 2 = m % 2
      obtain ⟨k,hk⟩ := (a_parity_alt j).1
      omega
    · refine ⟨fun j => 2*j+2, fun i j h => by change 2*i+2 = 2*j+2 at h; omega, fun j => ?_, fun j => by change 2*j+2 ≤ 2*j+2; omega⟩
      change a (2*j+2) % 2 = m % 2
      obtain ⟨k,hk⟩ := (a_parity_alt j).2
      omega
  let I := range (5*Y)
  let S := I.filter (fun j => a (idx j) ≤ m)
  let T := I.filter (fun j => a (idx j+1) ≤ 2*Y)
  have hS : S.card ≤ m+1 := by
    rw [← card_range (m+1)]
    exact card_le_card_of_injOn (fun j => a (idx j))
      (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))
      (a_injective.comp hi).injOn
  have hT : T.card ≤ 2*Y+1 := by
    rw [← card_range (2*Y+1)]
    apply card_le_card_of_injOn (fun j => a (idx j+1))
    · exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
    · exact fun _ _ _ _ h => hi (Nat.succ.inj (a_injective h))
  have hlarge : ∀ j ∈ I \ (S ∪ T), m < a (idx j) ∧ 2*Y < a (idx j+1) := by
    intro j hj
    simp only [S,T,mem_sdiff,mem_union,mem_filter] at hj
    exact ⟨lt_of_not_ge (fun h => hj.2 (.inl ⟨hj.1,h⟩)),
      lt_of_not_ge (fun h => hj.2 (.inr ⟨hj.1,h⟩))⟩
  have hrest : (I \ (S ∪ T)).card ≤ E.card := by
    apply card_le_card_of_injOn (fun j => a (idx j) - m)
    · intro j hj
      have hj' : j < 5*Y := mem_range.mp (mem_sdiff.mp hj).1
      obtain ⟨hs,ht⟩ := hlarge j hj
      have hx := hb (idx j) (by have := hidx j; omega)
      have he : Even (a (idx j) - m) := by
        have := hpar j
        exact ⟨(a (idx j) - m)/2, by omega⟩
      by_contra h
      obtain ⟨p,hp,hp',hpp,hq⟩ := hgap _ (by omega) he h
      have hh : a (idx j) + (p-m) = p + (a (idx j)-m) := by omega
      have hle := greedy (n := idx j) (hB p (by omega) hpp) (hh.symm ▸ hq)
      omega
    · intro i hi' j hj' heq
      have := (hlarge i hi').1
      have := (hlarge j hj').1
      apply hi
      apply a_injective
      change a (idx i) - m = a (idx j) - m at heq
      omega
  have hu := card_union_le S T
  have hv := card_le_card (show I ⊆ (I \ (S ∪ T)) ∪ (S ∪ T) by
    intro j hj
    by_cases h : j ∈ S ∪ T
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩))
  have hw := card_union_le (I \ (S ∪ T)) (S ∪ T)
  have hI : I.card = 5*Y := card_range _
  omega

end PrimeWalk


namespace OMA.R_oeis_a128280_R2

/-- Ordinary prime supply. It suffices to count primes in (X/2,X] and (X,3X/2]. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ X ≥ N, ∀ z : ℕ, z ≤ X →
    10 * ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ 2⌋₊ <
      ((Finset.range (X + 1)).filter (fun d => Nat.Prime (z+d))).card

/-- An averaged difference estimate, with no requirement on any fixed positive
shift. Major arcs supply the main term. Bessel controls exceptional shifts. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    ∃ Y : ℕ, Y = ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ 2⌋₊ ∧ B < Y ∧
      ∃ E : Finset ℕ, E.card ≤ Y ∧
        ∀ h ≤ X, Even h → h ∉ E →
          ∃ p : ℕ, Y < p ∧ p ≤ 2 * Y ∧ p.Prime ∧ (p+h).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128280.main := by
  intro supply pairs
  obtain ⟨N, hN⟩ := supply
  apply PrimeWalk.solve
  intro B
  obtain ⟨X,hX,Y,hY,hB,E,hE,hgap⟩ := pairs (B+N)
  refine ⟨X,Y,by omega,?_,E,hE,hgap⟩
  rw [hY]
  exact hN X (by omega)

end OMA.R_oeis_a128280_R2

end

section

/-!
Quantitative Bertrand bound for A128280.
The small-prime estimate adapts Mathlib's proof of
centralBinom_le_of_no_bertrand_prime by retaining the large prime factors.
-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/Bertrand.lean
-/

namespace WindowSupply
open Nat Finset Filter

def upperPrimes (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

theorem central_bound (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3)) *
      (2*n)^(upperPrimes n).card := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f (x : ℕ) := x ^ n.centralBinom.factorization x
  have he : centralBinom n = (∏ p ∈ S, f p) * ∏ p ∈ upperPrimes n, f p := by
    have hd : Disjoint S (upperPrimes n) := by
      simp only [Finset.disjoint_left, S, upperPrimes, mem_filter, mem_range, mem_Ioc]
      intro p hp hp'
      omega
    rw [← prod_union hd]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro p hp
      simp only [S, upperPrimes, mem_union, mem_filter, mem_range, mem_Ioc] at *
      omega
    intro p hp h
    simp only [S, upperPrimes, mem_union, mem_filter, mem_range, mem_Ioc] at hp h
    by_cases hpr : p.Prime
    · simp only [hpr, and_true] at h
      have hpn : p ≤ n := by omega
      have h3 : 2*n < 3*p := by omega
      simp only [f, factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hpn h3,
        Nat.pow_zero]
    · simp only [f, factorization_eq_zero_of_not_prime n.centralBinom hpr, Nat.pow_zero]
  rw [he]
  apply mul_le_mul'
  · rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · rw [← prod_const]
    exact Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (mul_pos two_pos n_pos)

theorem log_bound (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) / 3 * Real.log 4 <
    (1 + Real.sqrt (2*n) + ((upperPrimes n).card : ℝ)) * Real.log (2*n) := by
  have h := (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
    (Nat.mul_le_mul_left n (central_bound n (by omega)))
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : ((2*n/3:ℕ):ℝ) ≤ 2*(n:ℝ)/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    exact_mod_cast (show (2*n/3)*3 ≤ 2*n by omega)
  rw [← Nat.cast_lt (α := ℝ)] at h
  push_cast at h
  have ht := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at ht
  simp only [Real.log_pow] at ht
  have hl : Real.log n ≤ Real.log (2*n) := Real.log_le_log hn' (by linarith)
  have hs : ((Nat.sqrt (2*n):ℕ):ℝ) ≤ Real.sqrt (2*n) := by
    exact_mod_cast (Real.nat_sqrt_le_real_sqrt (a := 2*n))
  have hn2 : (1:ℝ) ≤ 2*n := by exact_mod_cast (show 1 ≤ 2*n by omega)
  linarith only [ht, hl, mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)),
    mul_le_mul_of_nonneg_right hs (Real.log_nonneg hn2)]

end WindowSupply

open Filter Finset
theorem PrimeWalk.supply : OMA.R_oeis_a128280_R2.H1 := by
  have hlog : ∀ᶠ X : ℕ in atTop, 1000 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1000)
  have hsmall : ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ≤ Real.sqrt X / 1000 := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
      (show (0:ℝ)<1/1000 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hlog] with X hx hl
    simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (show 0 ≤ Real.log (X:ℝ) by linarith)] at hx
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlog.and hsmall)
  refine ⟨N+12, ?_⟩
  intro X hX z hz
  obtain ⟨hlogX,hsm⟩ := hN X (by omega)
  let n := (X+z)/2
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hnX : n ≤ X := by dsimp [n]; omega
  have hnx : X ≤ 3*n := by dsimp [n]; omega
  have hi : (WindowSupply.upperPrimes n).card ≤
      ((range (X+1)).filter (fun d => Nat.Prime (z+d))).card := by
    apply card_le_card_of_injOn (fun p => p - z)
    · intro p hp
      change p ∈ WindowSupply.upperPrimes n at hp
      simp only [WindowSupply.upperPrimes, mem_filter, mem_Ioc, n] at hp
      have hh : z + (p-z) = p := by omega
      exact mem_filter.mpr ⟨mem_range.mpr (by change p - z < X+1; omega), by rw [hh]; exact hp.2⟩
    · intro p hp q hq he
      change p ∈ WindowSupply.upperPrimes n at hp
      change q ∈ WindowSupply.upperPrimes n at hq
      simp only [WindowSupply.upperPrimes, mem_filter, mem_Ioc, n] at hp hq
      change p - z = q - z at he
      omega
  apply lt_of_lt_of_le _ hi
  by_contra! hc
  have Xp : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have nx : (n:ℝ) ≤ X := by exact_mod_cast hnX
  have xn : (X:ℝ) ≤ 3*n := by exact_mod_cast hnx
  have lp : 0 < Real.log (X:ℝ) := by linarith
  let C : ℝ := (WindowSupply.upperPrimes n).card
  have hC : C ≤ 10*((X:ℝ)/Real.log X ^ 2) := by
    have hh : C ≤ 10*(⌊(X:ℝ)/Real.log X ^ 2⌋₊ : ℝ) := by dsimp [C]; exact_mod_cast hc
    exact hh.trans (by gcongr; exact Nat.floor_le (by positivity))
  have hcl : C * Real.log X ≤ (X:ℝ)/100 := by
    have hcc := (le_div_iff₀ (by positivity : (0:ℝ)<Real.log X ^ 2)).mp
      (show C ≤ 10*(X:ℝ)/Real.log X ^ 2 by rw [mul_div_assoc]; exact hC)
    apply le_of_mul_le_mul_right _ lp
    nlinarith only [hcc,mul_le_mul_of_nonneg_left hlogX Xp.le]
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hsq : Real.sqrt (2*n) ≤ 2*Real.sqrt X := by
    nlinarith [Real.sqrt_nonneg (2*(n:ℝ)),Real.sqrt_nonneg (X:ℝ),
      Real.sq_sqrt (show (0:ℝ) ≤ 2*n by positivity),Real.sq_sqrt Xp.le]
  have hl2 : Real.log (2*n) ≤ 2*Real.log X := by
    rw [show 2*Real.log X = Real.log ((X:ℝ)^2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have hx : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
    nlinarith
  have hp : 0 ≤ C := Nat.cast_nonneg _
  have h1 : 1 ≤ Real.sqrt X := by linarith
  have hmain := WindowSupply.log_bound n hn
  have hbig := mul_le_mul_of_nonneg_left hl2
    (show 0 ≤ 1 + Real.sqrt (2*n) + C by positivity)
  have hsm2 := mul_le_mul_of_nonneg_left hsm (Real.sqrt_nonneg (X:ℝ))
  have hm := mul_le_mul_of_nonneg_right (show 1+Real.sqrt (2*n) ≤ 3*Real.sqrt X by linarith) lp.le
  change (n:ℝ) / 3 * Real.log 4 < (1 + Real.sqrt (2*n) + C) * Real.log (2*n) at hmain
  nlinarith only [hmain, hbig, hsm2, hm, hcl, Real.sq_sqrt Xp.le, xn, Xp,
    mul_le_mul_of_nonneg_left h4 np.le]

end

section

/-!
A128280. Transfer the correlation with a truncated Ramanujan expansion to primes.
Use the discrete Fourier transform only on a grid large enough to avoid wraparound.
Orthogonality and Parseval are adapted from the finite Fourier section of
the merged Council proof of MO 485166, with sums expanded in place.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/172215
-/
namespace PrimeTransfer
open Finset
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- Additive-character orthogonality in the normalization with counting measure. -/
theorem sum_stdAddChar_mul (r : ZMod m) :
    ∑ a : ZMod m, ZMod.stdAddChar (r * a) = if r = 0 then (m : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst r
    simp [ZMod.card, nsmul_eq_mul]
  · rw [if_neg hr]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)

theorem sum_weighted_stdAddChar {α : Type*} (s : Finset α) (w : α → ℂ) (f : α → ZMod m) :
    (∑ a : ZMod m, ∑ i ∈ s, w i * ZMod.stdAddChar (f i * a)) =
      (m : ℂ) * ∑ i ∈ s, if f i = 0 then w i else 0 := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, sum_stdAddChar_mul]
  split_ifs <;> ring

/-- Summing the product of three Fourier sums counts exactly the weighted residue triples
with `f i + g j = h k`. -/
theorem sum_triple_phaseSum {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → ZMod m) (g : β → ZMod m) (h : γ → ZMod m)
    (w : α → ℂ) (v : β → ℂ) (z : γ → ℂ) :
    (∑ a : ZMod m, (∑ i ∈ s, w i * ZMod.stdAddChar (f i * a)) * (∑ i ∈ t, v i * ZMod.stdAddChar (g i * a)) * (∑ i ∈ u, z i * ZMod.stdAddChar (h i * -a))) =
      (m : ℂ) * ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, if f i + g j = h k then w i * v j * z k else 0 := by
  calc
    _ = ∑ a : ZMod m, ∑ x ∈ (s ×ˢ t) ×ˢ u,
        (w x.1.1 * v x.1.2 * z x.2) * ZMod.stdAddChar ((f x.1.1 + g x.1.2 - h x.2) * a) := by
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [sum_product]
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, sum_mul, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      have harg : (f i + g j - h k) * a = f i * a + g j * a + h k * (-a) := by ring
      rw [harg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [sum_weighted_stdAddChar]
      simp only [sum_product, sub_eq_zero]



/-- Parseval for a finite sum embedded injectively into the cyclic grid. -/
theorem sum_phaseSum_norm_sq_of_injOn {α : Type*} (s : Finset α) (f : α → ZMod m)
    (w : α → ℂ) (hf : Set.InjOn f s) :
    (∑ a : ZMod m, ‖(∑ i ∈ s, w i * ZMod.stdAddChar (f i * a))‖ ^ 2) =
      (m : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  have hconj (x : ZMod m) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hC (a : ZMod m) :
      (∑ i ∈ s, conj (w i) * ZMod.stdAddChar (-f i * a)) = conj ((∑ i ∈ s, w i * ZMod.stdAddChar (f i * a))) := by
    simp [hconj, neg_mul]
  have h1 (a : ZMod m) :
      (∑ _i ∈ ({()} : Finset Unit), (1:ℂ) * ZMod.stdAddChar (0 * a)) = 1 := by
    simp
  have hh := sum_triple_phaseSum s s ({()} : Finset Unit)
    f (fun i ↦ -f i) (fun _ ↦ 0) w (fun i ↦ conj (w i)) (fun _ ↦ 1)
  simp only [hC, h1, mul_one, sum_singleton] at hh
  have hEq :
      ∑ i ∈ s, ∑ j ∈ s, (if f i + -f j = 0 then w i * conj (w j) else 0) =
        ∑ i ∈ s, w i * conj (w i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    refine (sum_eq_single_of_mem i hi ?_).trans ?_
    · intro j hj hji
      rw [if_neg]
      simpa only [← sub_eq_add_neg, sub_eq_zero] using fun h ↦ hji (hf hi hj h).symm
    · simp
  rw [hEq] at hh
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast] using hh


theorem grid_bound (X Y : ℕ) (D : Finset ℕ) (hm : 2*X < m)
    (hy : 2*Y ≤ X) (hd : ∀ h ∈ D, h ≤ X)
    (P R : ℕ → ℝ) (L δ : ℝ) (hδ : 0 ≤ δ)
    (hp : ∀ p ∈ Ioc Y (2*Y), |P p| ≤ L)
    (hu : ∀ b : ZMod m, ‖∑ n ∈ range (2*X+1),
      ((R n - P n : ℝ) : ℂ) * ZMod.stdAddChar ((n : ZMod m) * b)‖ ≤ δ) :
    ∑ h ∈ D, ∑ p ∈ Ioc Y (2*Y), P p * (R (h+p) - P (h+p)) ≤
      δ * ((D.card:ℝ) + (Y:ℝ)*L^2) := by
  let I := Ioc Y (2*Y)
  let J := range (2*X+1)
  let A := fun b : ZMod m => ∑ h ∈ D, (1:ℂ) * ZMod.stdAddChar ((h : ZMod m) * b)
  let B := fun b : ZMod m => ∑ p ∈ I, (P p : ℂ) * ZMod.stdAddChar ((p : ZMod m) * b)
  let C := fun b : ZMod m => ∑ n ∈ J, ((R n - P n : ℝ) : ℂ) *
      ZMod.stdAddChar ((n : ZMod m) * b)
  have hcast (i j : ℕ) (hi : i < m) (hj : j < m) (e : (i : ZMod m) = j) : i = j := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      congrArg ZMod.val e
  have hd' : Set.InjOn (fun i : ℕ => (i:ZMod m)) D := by
    intro i hi j hj he
    exact hcast _ _ (by have := hd i hi; omega) (by have := hd j hj; omega) he
  have hi' : Set.InjOn (fun i : ℕ => (i:ZMod m)) I := by
    intro i hi j hj he
    exact hcast _ _ (by have := (mem_Ioc.mp hi).2; omega)
      (by have := (mem_Ioc.mp hj).2; omega) he
  have ha : ∑ b, ‖A b‖^2 = (m:ℝ)*D.card := by
    simpa [A] using sum_phaseSum_norm_sq_of_injOn D _ (fun _ => 1) hd'
  have hb : ∑ b, ‖B b‖^2 ≤ (m:ℝ)*((Y:ℝ)*L^2) := by
    dsimp [B]
    rw [sum_phaseSum_norm_sq_of_injOn I _ (fun p => (P p : ℂ)) hi']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hI : I.card = Y := by simp [I]; omega
    calc
      _ ≤ ∑ _p ∈ I, L^2 := by
        refine sum_le_sum fun p h => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp p h) _
      _ = _ := by simp [hI]
  have hsum : (∑ b, A b * B b * C (-b)) =
      (m:ℂ) * ((∑ h ∈ D, ∑ p ∈ I, P p * (R (h+p) - P (h+p)) : ℝ):ℂ) := by
    dsimp only [A,B,C]
    rw [sum_triple_phaseSum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    refine sum_congr rfl fun h hh => sum_congr rfl fun p hp' => ?_
    have hx : h + p ≤ 2*X := by
      have := hd h hh
      have := (mem_Ioc.mp hp').2
      omega
    rw [sum_eq_single_of_mem (h+p) (show h+p ∈ J from mem_range.mpr (by omega))]
    · simp
    · intro j hj he
      rw [if_neg]
      intro H
      exact he (hcast _ _ (by omega) (by have := mem_range.mp hj; omega) (by simpa using H)).symm
  have hbound : ‖∑ b, A b * B b * C (-b)‖ ≤
      (m:ℝ) * (δ * ((D.card:ℝ) + (Y:ℝ)*L^2)) := by
    calc
      _ ≤ ∑ b, ‖A b * B b * C (-b)‖ := norm_sum_le _ _
      _ ≤ ∑ b, (‖A b‖ ^ 2 + ‖B b‖ ^ 2) * δ := by
        refine sum_le_sum fun b _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul (by nlinarith [sq_nonneg (‖A b‖-‖B b‖)])
          (hu (-b)) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul, sum_add_distrib, ha]
        linarith only [mul_le_mul_of_nonneg_right hb hδ]
  rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact le_trans (le_abs_self _) (le_of_mul_le_mul_left hbound
    (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m))

theorem transfer (X Y : ℕ) (hY : 0 < Y) (hX : 2*Y ≤ X)
    (P R : ℕ → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hp : ∀ p ∈ Ioc Y (2*Y), |P p| ≤ L)
    (hs : ∀ n, ¬ Nat.Prime n → P n = 0)
    (hu : ∀ b : ZMod (2*X+1), ‖∑ n ∈ range (2*X+1),
      ((R n - P n : ℝ) : ℂ) * ZMod.stdAddChar ((n : ZMod (2*X+1)) * b)‖ ≤
        (Y:ℝ) / (100*L^2))
    (E : Finset ℕ) (he : 2*E.card ≤ Y)
    (hc : ∀ h ≤ X, Even h → h ∉ E →
      (Y:ℝ)/4 ≤ ∑ p ∈ Ioc Y (2*Y), P p * R (h+p)) :
    ∃ F : Finset ℕ, F.card ≤ Y ∧ ∀ h ≤ X, Even h → h ∉ F →
      ∃ p : ℕ, Y < p ∧ p ≤ 2*Y ∧ p.Prime ∧ (p+h).Prime := by
  classical
  let D := (range (X+1)).filter fun h => Even h ∧ h ∉ E ∧
    ¬ ∃ p : ℕ, Y < p ∧ p ≤ 2*Y ∧ p.Prime ∧ (p+h).Prime
  have hd (h) (hh : h ∈ D) : h ≤ X := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hh).1)
  have hpos : (0:ℝ) < Y := by exact_mod_cast hY
  have hLp : 0 < L := by linarith
  have hb := grid_bound X Y D (m:=2*X+1) (by omega) hX hd P R L
    ((Y:ℝ)/(100*L^2)) (by positivity) hp hu
  have hlow : (D.card:ℝ) * ((Y:ℝ)/4) ≤
      ∑ h ∈ D, ∑ p ∈ Ioc Y (2*Y), P p * (R (h+p) - P (h+p)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨hev,hne,hbad⟩ := (mem_filter.mp hh).2
    apply le_trans (hc h (hd h hh) hev hne)
    refine sum_le_sum fun p hpm => ?_
    by_cases hpr : Nat.Prime p
    · have hn : ¬ Nat.Prime (h+p) := by
        intro hq
        exact hbad ⟨p, (mem_Ioc.mp hpm).1, (mem_Ioc.mp hpm).2, hpr, by rwa [add_comm]⟩
      rw [hs _ hn, sub_zero]
    · simp [hs _ hpr]
  have hD : 2*D.card ≤ Y := by
    have hmul := (le_div_iff₀ (show (0:ℝ)<100*L^2 by positivity)).mp
      (show (D.card:ℝ) * ((Y:ℝ)/4) ≤ (Y:ℝ)*((D.card:ℝ)+(Y:ℝ)*L^2)/(100*L^2) by
        exact (hlow.trans hb).trans_eq (by ring))
    have h0 : (1:ℝ) ≤ L^2 := by nlinarith
    have h1 : (D.card:ℝ) ≤ D.card*L^2 := le_mul_of_one_le_right (by positivity) h0
    have h2 : 2*(D.card:ℝ) ≤ Y := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<Y*L^2)
      nlinarith only [hmul, mul_le_mul_of_nonneg_left h1 hpos.le, sq_nonneg ((D.card:ℝ)*0),
        show 0 ≤ (D.card:ℝ)*Y*L^2 by positivity]
    exact_mod_cast h2
  refine ⟨D ∪ E, le_trans (card_union_le _ _) (by omega), ?_⟩
  intro h hx hev hne
  by_contra hn
  have he' : h ∉ E := fun he' => hne (mem_union_right _ he')
  exact hne (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hev,he',hn⟩))
end PrimeTransfer

namespace OMA.R_oeis_a128280_R2_H2_R1
open Finset Filter

/-- Uniform approximation of the prime exponential sum on a finite grid. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y := ⌊(X:ℝ) / (Real.log (X:ℝ))^2⌋₊
    let L := Real.log (2*(X:ℝ))
    let Q := ⌊(Real.log (X:ℝ))^40⌋₊
    let P := fun n : ℕ => if n.Prime then Real.log (n:ℝ) else 0
    let R := fun n : ℕ => ∑ q ∈ Icc 1 Q,
      ((ArithmeticFunction.moebius q : ℤ):ℝ) / (q.totient:ℝ) *
        ∑ d ∈ q.divisors, if d ∣ n then
          (d:ℝ)*((ArithmeticFunction.moebius (q/d) : ℤ):ℝ) else 0
    ∀ b : ZMod (2*X+1), ‖∑ n ∈ range (2*X+1),
      ((R n - P n : ℝ) : ℂ) * ZMod.stdAddChar ((n : ZMod (2*X+1)) * b)‖ ≤
        (Y:ℝ) / (100*L^2)

/-- Positivity of the model correlation outside a small exceptional set. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    ∃ Y : ℕ, Y = ⌊(X:ℝ) / (Real.log (X:ℝ))^2⌋₊ ∧ B < Y ∧ 2*Y ≤ X ∧
    1 ≤ Real.log (2*(X:ℝ)) ∧
    let Q := ⌊(Real.log (X:ℝ))^40⌋₊
    let P := fun n : ℕ => if n.Prime then Real.log (n:ℝ) else 0
    let R := fun n : ℕ => ∑ q ∈ Icc 1 Q,
      ((ArithmeticFunction.moebius q : ℤ):ℝ) / (q.totient:ℝ) *
        ∑ d ∈ q.divisors, if d ∣ n then
          (d:ℝ)*((ArithmeticFunction.moebius (q/d) : ℤ):ℝ) else 0
    ∃ E : Finset ℕ, 2*E.card ≤ Y ∧ ∀ h ≤ X, Even h → h ∉ E →
      (Y:ℝ)/4 ≤ ∑ p ∈ Ioc Y (2*Y), P p * R (h+p)

theorem main : H1 → H2 → OMA.R_oeis_a128280_R2.H2 := by
  intro h1 h2 B
  obtain ⟨N,hN⟩ := eventually_atTop.1 h1
  obtain ⟨X,hX,Y,hY,hB,hXY,hL,E,hE,hcorr⟩ := h2 (B+N)
  let Q := ⌊(Real.log (X:ℝ))^40⌋₊
  let P := fun n : ℕ => if n.Prime then Real.log (n:ℝ) else 0
  let R := fun n : ℕ => ∑ q ∈ Icc 1 Q,
    ((ArithmeticFunction.moebius q : ℤ):ℝ) / (q.totient:ℝ) *
      ∑ d ∈ q.divisors, if d ∣ n then
        (d:ℝ)*((ArithmeticFunction.moebius (q/d) : ℤ):ℝ) else 0
  have hu := hN X (by omega)
  refine ⟨X,by omega,Y,hY,by omega,?_⟩
  refine PrimeTransfer.transfer X Y (by omega) hXY P R _ hL ?_ ?_ ?_ E hE hcorr
  · intro p hp
    dsimp [P]
    split
    · rename_i hpr
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))]
      apply Real.log_le_log (by exact_mod_cast hpr.pos)
      have := (mem_Ioc.mp hp).2
      exact_mod_cast (show p ≤ 2*X by omega)
    · rw [abs_zero]
      linarith
  · intro n hn
    simp [P,hn]
  · rw [hY]
    exact hu

end OMA.R_oeis_a128280_R2_H2_R1

end

section

-- Adapted for OEIS A128280 from the Council proof of MO 485166.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/172215

-- Siegel–Walfisz dependency slice from OpenAI's public PrimeGaps library.
-- Apache-2.0: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/LICENSE
-- https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PrimeGaps

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0

theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [primeCharacterError,mul_sub,Finset.sum_sub_distrib]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp

theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)

theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]

theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq

theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ

theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)

theorem characterMeanError_le_primitive_average (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*x:ℝ))

@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]

theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hpi : Real.pi≠0 := ne_of_gt Real.pi_pos
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem bvExp_sub_int (x : ℝ) (m : ℤ) : bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]

noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)

theorem abs_bvCentered_le (x : ℝ) : |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem centered_difference_separated {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring

theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

theorem rational_frequency_separation {r t : ℚ} {Q : ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := Nat.le_of_dvd (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := Nat.mul_le_mul hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _),one_mul] using h

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s

theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs

theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

open Complex Filter Topology Set MeasureTheory Asymptotics

noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))

lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf

lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

open Finset

lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)

noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t

lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))

lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring

lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]

lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring

lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp

lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring

lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)

lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le

lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring

lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊

lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith

lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs

lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring

lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

open Complex Filter Topology Set MeasureTheory Asymptotics

open Finset

open Complex Filter Topology Finset

lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp

lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]

lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr

open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]

lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith

open Complex Filter Topology Finset Set MeasureTheory

noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1

lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs

lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]

lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs

lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h

lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith

lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]

noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s

lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd

lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring

lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring

open Complex Finset ArithmeticFunction

open scoped ComplexOrder

def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)

lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl

lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]

lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]

lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]

lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]

lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))

lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring

lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h

lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,Complex.mul_im,hc,he]

lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]

lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]

lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]

open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one

lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)

end

section

open Complex Finset ArithmeticFunction

noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h

lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]

lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc

lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]

end

section

open Complex Filter Topology Set MeasureTheory Finset

open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring

lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (Complex.re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith

end

open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]

lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)

lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring

lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)

lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]

lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this

lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := Nat.cast_nonneg r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩

lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)

lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)

theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset

lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)

lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp

lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]

lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have := Nat.lt_floor_add_one t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring

lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]

lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring

noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)

lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith

lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

end

lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith

open Complex Filter Topology Finset

lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]

lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)

lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]

lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo

lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh

lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv

lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Filter Topology

lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv

lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring

lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh

lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv

lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring

lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Filter Topology

noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))

lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith

lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring

lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))

lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp

lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]

lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))

lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh

lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]

lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm

lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith

lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb

lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]

open Complex Filter Topology

lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))

lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))

lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))

lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb

lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]

open Complex Real Set MeasureTheory Filter Topology

lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]

lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring

lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring

lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _

lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))

lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]

lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]

open Complex Real Set MeasureTheory Filter Topology

noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)

lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf

lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')

lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))

lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]

lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring

lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)

lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring

lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t

lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring

lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)

lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring

open Complex Real Set MeasureTheory Filter Topology

noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0

lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num

lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤Real.log n := by
  rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring

lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi

lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he

lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

open Complex Real Set MeasureTheory Filter Topology

noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n

lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring

lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)

lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn

open Complex Real Set MeasureTheory Filter Topology

lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring

lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2 := by
    have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := Nat.le_ceil a
      gcongr

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → (Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖primeCharacterError x χ‖≤M*x*(Real.log x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := Real.one_le_rpow hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring

theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ (Real.log x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog

end LargePrimeGaps

end OAI

namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
open OAI.LargePrimeGaps

/-- Pass the primitive-character estimate to an arbitrary reduced residue class. -/
theorem residueError_le_primitive_bound {Y q c : ℕ} (hq : 0 < q) (hc : c < q)
    (hcop : c.Coprime q) (M : ℝ)
    (hM : ∀ d : ℕ, 0 < d → d ≤ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ‖primeCharacterError (Y : ℝ) χ‖ ≤ M) :
    |residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤
      M + (Nat.log 2 Y : ℝ) * Real.log q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hspec (χ : DirichletCharacter ℂ q) :
      ‖primeCharacterError (Y : ℝ) χ.primitiveCharacter‖ ≤ M :=
    hM χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (Nat.le_of_dvd hq χ.conductor_dvd_level) _ χ.primitiveCharacter_isPrimitive
  have hparent := characterMeanError_le_primitive_average (Y : ℝ) hq
  rw [Nat.floor_natCast] at hparent
  calc
    _ ≤ characterMeanError (Y : ℝ) q := by
      simpa only [Nat.floor_natCast, characterMeanError] using
        endpointClassError_le_character_sum (Y : ℝ) hq hc hcop
    _ ≤ _ := hparent.trans (add_le_add_left (by
      apply (div_le_iff₀ hphi).mpr
      calc
        _ ≤ ∑ _χ : DirichletCharacter ℂ q, M := sum_le_sum fun χ _ ↦ hspec χ
        _ = _ := by simp [hcard, nsmul_eq_mul, mul_comm]) _)

open Filter

/-- A prime distribution estimate on every prefix below the top of the current window.
The small prefixes require only the pointwise bound on the von Mangoldt function. -/
theorem eventually_uniform_residueError (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ X : ℕ in atTop, ∀ Y ≤ X, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log X) ^ B → ∀ c < q, c.Coprime q →
        |residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤
          E * (X : ℝ) / (Real.log X) ^ A := by
  obtain ⟨M, hM, x₀, hx₀, hsw⟩ := siegelWalfisz (A : ℝ) (B + 1 : ℝ)
    (by exact_mod_cast hA) (by positivity)
  let T := max x₀ (Real.exp ((2 : ℝ)^B))
  have hT : 1 ≤ T := (le_of_lt hx₀).trans (le_max_left _ _)
  have hlarge : ∀ᶠ X : ℕ in atTop, T^2 ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T^2))
  have hsqrt : ∀ᶠ X : ℕ in atTop, (Real.log X)^(A+2) ≤ Real.sqrt X :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
        eventually_log_rpow_le_rpow ((A+2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/2))
  have hsmallQ : ∀ᶠ X : ℕ in atTop, (Real.log X)^B ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        eventually_log_rpow_le_rpow (B : ℝ) (by norm_num : (0 : ℝ) < 1))
  refine ⟨2 + M * (2 : ℝ)^A + 1 / Real.log 2, by positivity, ?_⟩
  filter_upwards [hlarge, hsqrt, hsmallQ] with X hX hLog hQ
  intro Y hY q hq hqlog c hc hcop
  let x : ℝ := X
  let y : ℝ := Y
  let L := Real.log x
  have hTle : T ≤ Real.sqrt x := (Real.le_sqrt (by positivity) (by positivity)).mpr hX
  have hxT : T ≤ x := by have := sq_nonneg (T-1); nlinarith
  have hx : 0 < x := by linarith
  have hyx : y ≤ x := by dsimp [y, x]; exact_mod_cast hY
  have hL : 1 ≤ L := by
    have hTe : Real.exp ((2 : ℝ)^B) ≤ T := le_max_right _ _
    have h := Real.log_le_log (Real.exp_pos _) (hTe.trans hxT)
    rw [Real.log_exp] at h
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h
  have hLpos : 0 < L := by linarith
  have hLA : 0 < L^A := by positivity
  have hx1 : 1 ≤ x := hT.trans hxT
  have hsle : Real.sqrt x ≤ x := (Real.sqrt_le_iff).mpr
    ⟨hx.le, by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]⟩
  have hxe : (L^(A+2)) ≤ x := hLog.trans hsle
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases hYS : y ≤ Real.sqrt x
  · have hpos : 0 ≤ residuePrefix Λ Y q c := by
      unfold residuePrefix residueSlice
      exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
    have hres : residuePrefix Λ Y q c ≤ y * L := by
      unfold residuePrefix residueSlice
      calc
        _ ≤ (((Ioc 0 Y).filter fun n ↦ n % q = c).card : ℝ) * L := by
          rw [← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun n hn ↦ ?_
          have hn' := mem_Ioc.mp (mem_filter.mp hn).1
          exact vonMangoldt_le_log.trans (Real.log_le_log
            (by exact_mod_cast hn'.1) (by dsimp [x]; exact_mod_cast hn'.2.trans hY))
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hLpos.le
          have hF := card_filter_le (Ioc 0 Y) (fun n ↦ n % q = c)
          dsimp [y]
          exact_mod_cast (by simpa using hF :
            ((Ioc 0 Y).filter fun n ↦ n % q = c).card ≤ Y)
    have habs : |residuePrefix Λ Y q c - y / q.totient| ≤ y * (L + 1) := by
      have h := abs_sub_le (residuePrefix Λ Y q c) 0 (y / q.totient)
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hpos, abs_of_nonneg (by positivity : 0 ≤ y / q.totient)] at h
      linarith [div_le_self (by positivity : 0 ≤ y) hphi]
    have hs : L^(A+1) ≤ Real.sqrt x := (pow_le_pow_right₀ hL (by omega : A+1 ≤ A+2)).trans hLog
    have htwice : y * (L + 1) ≤ 2 * x / L^A := by
      apply (le_div_iff₀ hLA).mpr
      calc
        _ ≤ (Real.sqrt x * (2*L)) * L^A :=
          mul_le_mul_of_nonneg_right (mul_le_mul hYS (by linarith) (by positivity) (by positivity)) hLA.le
        _ = (2 * Real.sqrt x) * L^(A+1) := by rw [pow_succ]; ring
        _ ≤ (2 * Real.sqrt x) * Real.sqrt x := by gcongr
        _ = 2 * x := by nlinarith [Real.sq_sqrt hx.le]
    refine habs.trans (htwice.trans ?_)
    have hP : 0 ≤ M * (2 : ℝ)^A := by positivity
    have hR : 0 ≤ 1 / Real.log 2 := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le) hLA.le
  · have hTy : T ≤ y := hTle.trans (le_of_lt (not_le.mp hYS))
    have hy : 0 < y := by linarith
    have hx₀y : x₀ ≤ y := (le_max_left _ _).trans hTy
    have hLy : (2 : ℝ)^B ≤ Real.log y := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _ : _ ≤ T).trans hTy)
    have hlypos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hLy
    have hlogs : L ≤ 2 * Real.log y := by
      have hyy : x ≤ y^2 := by nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x]
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hx hyy
    have hqY : (q : ℝ) ≤ (Real.log y)^(B+1) := by
      calc
        _ ≤ L^B := hqlog
        _ ≤ (2 * Real.log y)^B := by gcongr
        _ = (Real.log y)^B * (2 : ℝ)^B := by rw [mul_pow, mul_comm]
        _ ≤ _ := by rw [pow_succ]; gcongr
    have hqY' : (q : ℝ) ≤ (Real.log y)^(B+1 : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
      exact hqY
    have hraw := residueError_le_primitive_bound (Y := Y) hq hc hcop (M*y / (Real.log y)^A)
      (fun d hd hdq χ hχ ↦ by
        have hd' := (show (d : ℝ) ≤ (q : ℝ) by exact_mod_cast hdq).trans hqY'
        have hh := hsw y hx₀y d hd hd' χ hχ
        simpa only [Real.rpow_neg hlypos.le, Real.rpow_natCast, div_eq_mul_inv] using hh)
    have hD : M*y / (Real.log y)^A ≤ M * (2 : ℝ)^A * x / L^A := by
      calc
        _ ≤ M*x / (L/2)^A := by
          gcongr
          linarith
        _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring
    have hlog₂ : (Nat.log 2 Y : ℝ) ≤ Real.log y / Real.log 2 := by
      apply (le_div_iff₀ h2).mpr
      rw [← Real.log_pow]
      dsimp [y] at hy ⊢
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (show Y ≠ 0 by exact_mod_cast hy.ne'))
    have hlogq : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq) (hqlog.trans hQ)
    have hcErr : (Nat.log 2 Y : ℝ) * Real.log q ≤ (1 / Real.log 2) * x / L^A := by
      calc
        _ ≤ (L / Real.log 2) * L := by
          gcongr
          exact hlog₂.trans (div_le_div_of_nonneg_right (Real.log_le_log hy hyx) h2.le)
        _ ≤ _ := by
          apply (le_div_iff₀ hLA).mpr
          have h := mul_le_mul_of_nonneg_left hxe (show 0 ≤ 1 / Real.log 2 by positivity)
          rw [pow_add] at h
          convert h using 1
          ring
    exact hraw.trans ((add_le_add hD hcErr).trans (by
      calc
        _ ≤ 2*x / L^A + (M * (2 : ℝ)^A * x / L^A + (1 / Real.log 2) * x / L^A) := by
          linarith [show 0 ≤ 2*x / L^A by positivity]
        _ = _ := by ring))

end OMA.Mo485166
namespace WalkDist
open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
-- Adapted from The Council's proof of MO 485166.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/172215
open scoped Classical in
/-- Every proper prime power below `X` comes from a base at most `√X` and an exponent at most
`log₂ X`. -/
theorem card_proper_prime_powers_le (X : ℕ) :
    ((range (X + 1)).filter fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k).card
      ≤ X.sqrt * Nat.log 2 X := by
  classical
  let B := Icc 1 X.sqrt ×ˢ Icc 1 (Nat.log 2 X)
  have hs : (range (X + 1)).filter (fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k)
      ⊆ B.image (fun x ↦ x.1 ^ x.2) := by
    intro n hn
    obtain ⟨hn, p, k, hp, hk, rfl⟩ := mem_filter.mp hn
    have hpow : p ^ k ≤ X := by simpa [mem_range, Nat.lt_succ_iff] using hn
    have hp₂ := hp.two_le
    have hsq : p * p ≤ X := by
      simpa [pow_two] using (Nat.pow_le_pow_right hp.pos hk).trans hpow
    have hlog : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp₂ k).trans hpow)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr hsq⟩, mem_Icc.mpr ⟨by omega, hlog⟩⟩, rfl⟩
  calc
    _ ≤ (B.image (fun x ↦ x.1 ^ x.2)).card := card_le_card hs
    _ ≤ B.card := card_image_le
    _ = _ := by simp [B, Nat.card_Icc]


def wt (n : ℕ) : ℝ := if n.Prime then Real.log (n:ℝ) else 0

theorem power_discard (X : ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ X) :
    |∑ n ∈ S, wt n - ∑ n ∈ S, Λ n| ≤
      (X.sqrt:ℝ) * (Nat.log 2 X:ℝ) * Real.log X := by
  classical
  let T := (range (X + 1)).filter fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k
  have hc : (T.card:ℝ) ≤ (X.sqrt:ℝ) * (Nat.log 2 X:ℝ) := by
    exact_mod_cast (show T.card ≤ _ from card_proper_prime_powers_le X)
  have hl := Real.log_natCast_nonneg X
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hz (n : ℕ) (hn : n ∈ S) (ht : n ∉ T) : |wt n - Λ n| = 0 := by
    by_cases hp : n.Prime
    · simp [wt, hp, vonMangoldt_apply_prime hp]
    have h0 : Λ n = 0 := by
      by_contra hne
      obtain ⟨p,k,hp',hk,hpk⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hne)
      have hk₁ : k ≠ 1 := by
        rintro rfl
        exact hp (by simpa [← hpk] using hp')
      exact ht (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hS n hn)),
        p,k,hp',by omega,hpk.symm⟩)
    simp [wt,hp,h0]
  calc
    _ = ∑ n ∈ S ∩ T, |wt n - Λ n| := by
      symm
      apply sum_subset inter_subset_left
      exact fun n hn he => hz n hn (fun ht => he (mem_inter.mpr ⟨hn,ht⟩))
    _ ≤ ∑ _n ∈ S ∩ T, Real.log X := by
      refine sum_le_sum fun n hn => ?_
      by_cases hp : n.Prime
      · simpa [wt,hp,vonMangoldt_apply_prime hp] using hl
      rw [wt,if_neg hp,zero_sub,abs_neg,abs_of_nonneg vonMangoldt_nonneg]
      by_cases hnz : n = 0
      · simpa [hnz] using hl
      exact (vonMangoldt_le_log).trans (Real.log_le_log (by positivity)
        (by exact_mod_cast hS n (mem_inter.mp hn).1))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      exact le_trans (by exact_mod_cast (card_le_card (show S ∩ T ⊆ T from inter_subset_right)) :
        ((S ∩ T).card:ℝ) ≤ T.card) hc

theorem small_power (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, (X.sqrt:ℝ) * (Nat.log 2 X:ℝ) * Real.log X ≤
      (1/Real.log 2) * X / (Real.log X)^A := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : ∀ᶠ X : ℕ in atTop, (Real.log X)^(A+2) ≤ Real.sqrt X :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
        eventually_log_rpow_le_rpow ((A+2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [hsqrt,eventually_ge_atTop (2:ℕ)] with X hs hX
  have hp : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog : (Nat.log 2 X : ℝ) ≤ Real.log X / Real.log 2 := by
    apply (le_div_iff₀ h₂).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ Real.sqrt X * (Real.log X / Real.log 2) * Real.log X * (Real.log X)^A := by
      gcongr
      exact Real.nat_sqrt_le_real_sqrt
    _ = (1/Real.log 2) * Real.sqrt X * (Real.log X)^(A+2) := by rw [pow_add]; ring
    _ ≤ (1/Real.log 2) * Real.sqrt X * Real.sqrt X := by gcongr
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

theorem uniform (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ X : ℕ in atTop, ∀ Y ≤ X, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log X) ^ B → ∀ c < q, c.Coprime q →
        |residuePrefix wt Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤
          E * (X : ℝ) / (Real.log X) ^ A := by
  obtain ⟨E,hE,hu⟩ := OMA.Mo485166.eventually_uniform_residueError A B hA hB
  refine ⟨1/Real.log 2 + E, by positivity, ?_⟩
  filter_upwards [hu,small_power A] with X hx hp
  intro Y hy q hq hq' c hc hcop
  have hs : |residuePrefix wt Y q c - residuePrefix Λ Y q c| ≤
      (1/Real.log 2)*X/(Real.log X)^A := by
    refine le_trans (power_discard X ((Ioc 0 Y).filter (fun n => n % q = c)) ?_) hp
    intro n hn
    exact (mem_Ioc.mp (mem_filter.mp hn).1).2.trans hy
  rw [add_mul,add_div]
  exact (abs_sub_le _ (residuePrefix Λ Y q c) _).trans
    (add_le_add hs (hx Y hy q hq hq' c hc hcop))

theorem swap {d h p : ℕ} (hd : d ∣ h+p) (hc : h.Coprime d) : p.Coprime d := by
  have ha : p.gcd d ∣ h+p := (Nat.gcd_dvd_right p d).trans hd
  have hb : p.gcd d ∣ h := (Nat.dvd_add_iff_left (Nat.gcd_dvd_left p d)).mpr ha
  have hg := Nat.dvd_gcd hb (Nat.gcd_dvd_right p d)
  rw [hc.gcd_eq_one] at hg
  exact Nat.dvd_one.mp hg

theorem class_sum (h d Y : ℕ) (hd : 0 < d) (hdY : d ≤ Y)
    (E : ℝ) (hE : 0 ≤ E)
    (hw : ∀ t ≤ 2*Y, ∀ c < d, Nat.Coprime c d →
      |residuePrefix wt t d c - (t:ℝ)/(d.totient:ℝ)| ≤ E) :
    |(∑ p ∈ Ioc Y (2*Y), if d ∣ h+p then wt p else 0) -
      (Y:ℝ)*(if h.Coprime d then 1/(d.totient:ℝ) else 0)| ≤ 2*E := by
  by_cases hc : h.Coprime d
  · let : NeZero d := ⟨hd.ne'⟩
    let c := (-(h : ZMod d)).val
    have hc' : c < d := ZMod.val_lt _
    have he (p : ℕ) : d ∣ h+p ↔ p % d = c := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, add_eq_zero_iff_eq_neg,
        ← ZMod.val_natCast]
      exact ⟨fun hu => congrArg ZMod.val hu, fun hu => by
        have ht := congrArg (fun n : ℕ => (n:ZMod d)) hu
        simpa [c] using ht⟩
    have hcop := swap ((he c).mpr (Nat.mod_eq_of_lt hc')) hc
    have hsum : (∑ p ∈ Ioc Y (2*Y), if d ∣ h+p then wt p else 0) =
        residuePrefix wt (2*Y) d c - residuePrefix wt Y d c := by
      unfold residuePrefix residueSlice
      simp_rw [sum_filter, he]
      rw [eq_sub_iff_add_eq, add_comm, sum_Ioc_consecutive _ (by omega) (by omega)]
    rw [hsum,if_pos hc]
    have h1 := hw (2*Y) le_rfl c hc' hcop
    have h2 := hw Y (by omega) c hc' hcop
    rw [abs_le] at h1 h2 ⊢
    push_cast at h1
    simp only [mul_one_div, mul_div_assoc] at *
    constructor <;> linarith
  · have hzero : (∑ p ∈ Ioc Y (2*Y), if d ∣ h+p then wt p else 0) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      split
      · rename_i hv
        have hn : ¬ p.Prime := by
          intro hpr
          have hpd := hpr.coprime_iff_not_dvd.mpr
            (fun hv' => (hdY.trans_lt (mem_Ioc.mp hp).1).not_ge (Nat.le_of_dvd hd hv'))
          exact hc (swap (by rwa [add_comm]) hpd)
        simp [wt,hn]
      · rfl
    rw [hzero, if_neg hc, mul_zero, sub_zero, abs_zero]
    positivity

end
end WalkDist

namespace WalkSeries
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem expand {q : ℕ} (hq : Squarefree q) (f g : ℕ → ℝ) :
    ∏ p ∈ q.primeFactors, (f p + g p) =
      ∑ d ∈ q.divisors, (∏ p ∈ d.primeFactors, f p) *
        ∏ p ∈ (q/d).primeFactors, g p := by
  rw [prod_add, ← divisors_filter_squarefree_of_squarefree hq,
      sum_divisors_filter_squarefree hq.ne_zero, factors_eq]
  apply sum_congr rfl
  intro s hs
  have ht := mem_powerset.mp hs
  rw [s.prod_val, Function.id_def, ← prod_primeFactors_sdiff_of_squarefree hq ht,
    primeFactors_prod (fun p hp => prime_of_mem_primeFactors (ht hp)),
    primeFactors_prod (fun p hp => prime_of_mem_primeFactors (sdiff_subset hp))]

theorem phi {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul q, prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul, Nat.cast_prod]
  exact prod_congr rfl fun _ hp => by
    rw [Nat.cast_sub (prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]

theorem mob {q : ℕ} (hq : Squarefree q) :
    (μ q : ℝ) = ∏ _p ∈ q.primeFactors, (-1 : ℝ) := by
  rw [← isMultiplicative_moebius.prod_primeFactors hq, Int.cast_prod]
  exact prod_congr rfl fun _ hp => by rw [moebius_apply_prime (prime_of_mem_primeFactors hp)]; norm_num

def localTerm (h p : ℕ) : ℝ :=
  if p ∣ h then 1 / ((p:ℝ)-1) else -1 / ((p:ℝ)-1)^2

def term (h q : ℕ) : ℝ :=
  (μ q : ℝ) / (q.totient : ℝ) *
    ∑ d ∈ q.divisors, ((d:ℝ) * (μ (q/d) : ℝ)) *
      (if Nat.Coprime h d then 1/(d.totient:ℝ) else 0)

theorem term_eq {q : ℕ} (hq : Squarefree q) (h : ℕ) :
    term h q = ∏ p ∈ q.primeFactors, localTerm h p := by
  let f (p : ℕ) : ℝ := if Nat.Coprime h p then (p:ℝ)/((p:ℝ)-1) else 0
  have hf (d : ℕ) (hd : Squarefree d) : (∏ p ∈ d.primeFactors, f p) =
      (d:ℝ) * (if Nat.Coprime h d then 1/(d.totient:ℝ) else 0) := by
    have he : Nat.Coprime h d ↔ ∀ p ∈ d.primeFactors, Nat.Coprime h p := by
      rw [← Nat.coprime_prod_right_iff, prod_primeFactors_of_squarefree hd]
    by_cases hc : Nat.Coprime h d
    · rw [if_pos hc, phi hd, mul_one_div]
      calc
        _ = ∏ p ∈ d.primeFactors, ((p:ℝ)/((p:ℝ)-1)) :=
          prod_congr rfl fun p hp => if_pos ((he.mp hc) p hp)
        _ = _ := by rw [prod_div_distrib, ← Nat.cast_prod, prod_primeFactors_of_squarefree hd]
    · rw [if_neg hc, mul_zero, prod_eq_zero_iff]
      rw [he] at hc
      push Not at hc
      obtain ⟨p,hp,hc⟩ := hc
      exact ⟨p,hp,if_neg hc⟩
  have hu : (∑ d ∈ q.divisors, ((d:ℝ) * (μ (q/d) : ℝ)) *
        (if Nat.Coprime h d then 1/(d.totient:ℝ) else 0)) =
      ∏ p ∈ q.primeFactors, (f p + (-1:ℝ)) := by
    rw [expand hq f (fun _ => -1)]
    refine sum_congr rfl fun d hd => ?_
    have hdq := dvd_of_mem_divisors hd
    rw [hf d (hq.squarefree_of_dvd hdq), mob (hq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdq))]
    ring
  unfold term
  rw [hu, mob hq, phi hq, ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpr := prime_of_mem_primeFactors hp
  have hpos : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
  have hn : (p:ℝ)-1 ≠ 0 := by linarith
  have hc : Nat.Coprime h p ↔ ¬p ∣ h := Nat.coprime_comm.trans hpr.coprime_iff_not_dvd
  simp only [localTerm, f, hc]
  by_cases hdiv : p ∣ h <;> simp [hdiv] <;> field_simp <;> ring

theorem factors_lower (h : ℕ) (hh : Even h) (Q : ℕ) (hQ : 2 ≤ Q) :
    (Q:ℝ)/((Q:ℝ)-1) ≤ ∏ p ∈ primesLE Q, (1 + localTerm h p) := by
  induction Q, hQ using Nat.le_induction with
  | base =>
    have h2 : primesLE 2 = {2} := by decide
    rw [h2, prod_singleton, localTerm, if_pos (even_iff_two_dvd.mp hh)]
    norm_num
  | succ n hn ih =>
    have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (0:ℝ) < (n:ℝ)-1 := by linarith
    have hn2 : (0:ℝ) < n := by linarith
    have h0 : 0 ≤ 1 - 1/(n:ℝ)^2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    have hprod := mul_le_mul_of_nonneg_left ih h0
    have hstep : ((n+1:ℕ):ℝ)/(((n+1:ℕ):ℝ)-1) =
        (1 - 1/(n:ℝ)^2) * ((n:ℝ)/((n:ℝ)-1)) := by
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
    rw [hstep, primesLE_succ]
    apply le_trans hprod
    have hnp := (show 0 ≤ (n:ℝ)/((n:ℝ)-1) by positivity).trans ih
    split
    · rw [prod_insert (notMem_primesLE n)]
      apply mul_le_mul_of_nonneg_right _ hnp
      unfold localTerm
      push_cast
      rw [add_sub_cancel_right]
      split
      · linarith [show (0:ℝ) ≤ 1/n by positivity, show (0:ℝ) ≤ 1/(n:ℝ)^2 by positivity]
      · exact le_of_eq (by ring)
    · exact mul_le_of_le_one_left hnp (sub_le_self _ (by positivity))

theorem full_lower (h : ℕ) (hh : Even h) (Q : ℕ) (hQ : 2 ≤ Q) :
    1 ≤ ∑ q ∈ (primorial Q).divisors, term h q := by
  have hsf := squarefree_primorial Q
  have ht : (∏ p ∈ (primorial Q).primeFactors, (localTerm h p + (1:ℝ))) =
      ∑ q ∈ (primorial Q).divisors, term h q := by
    rw [expand hsf (localTerm h) (fun _ => 1)]
    refine sum_congr rfl fun q hq => ?_
    rw [term_eq (hsf.squarefree_of_dvd (dvd_of_mem_divisors hq)), prod_const_one, mul_one]
  rw [← ht, primeFactors_primorial]
  simp_rw [add_comm (localTerm h _)]
  apply le_trans _ (factors_lower h hh Q hQ)
  have : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  rw [le_div_iff₀ (by linarith : 0 < (Q:ℝ)-1)]
  linarith


end
end WalkSeries
namespace WalkSeries
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem term_bound {q : ℕ} (hq : Squarefree q) {h : ℕ} (hh : h ≠ 0) :
    |term h q| * (q.totient:ℝ)^2 ≤
      ∑ d ∈ q.divisors, if d ∣ h then (d:ℝ) else 0 := by
  let f (p : ℕ) : ℝ := if p ∣ h then (p:ℝ) else 0
  have hf (d : ℕ) (hd : Squarefree d) :
      (∏ p ∈ d.primeFactors, f p) = if d ∣ h then (d:ℝ) else 0 := by
    by_cases ht : d ∣ h
    · rw [if_pos ht]
      calc
        _ = ∏ p ∈ d.primeFactors, (p:ℝ) :=
          prod_congr rfl fun p hp => if_pos ((dvd_of_mem_primeFactors hp).trans ht)
        _ = _ := by rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hd]
    · rw [if_neg ht, prod_eq_zero_iff]
      by_contra! hc
      apply ht
      rw [← prod_primeFactors_of_squarefree hd]
      refine prod_primeFactors_dvd_iff hh |>.mpr fun p hp => ?_
      exact mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp,
        of_not_not (fun hn => hc p hp (if_neg hn)),hh⟩
  have hu : (∏ p ∈ q.primeFactors, (f p + 1)) =
      ∑ d ∈ q.divisors, if d ∣ h then (d:ℝ) else 0 := by
    rw [expand hq f (fun _ => 1)]
    refine sum_congr rfl fun d hd => ?_
    rw [hf d (hq.squarefree_of_dvd (dvd_of_mem_divisors hd)), prod_const_one, mul_one]
  rw [← hu, term_eq hq, phi hq, Finset.abs_prod, ← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod (by intros; positivity) fun p hp => ?_
  have hpos : (1:ℝ) < p := by exact_mod_cast (prime_of_mem_primeFactors hp).one_lt
  have hn : 0 < (p:ℝ)-1 := by linarith
  unfold localTerm f
  by_cases hv : p ∣ h
  · rw [if_pos hv, if_pos hv, abs_of_pos (by positivity)]
    field_simp
    linarith
  · rw [if_neg hv, if_neg hv, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    field_simp
    simp

theorem term_total {q : ℕ} (hq : Squarefree q) (X : ℕ) :
    (∑ h ∈ range X, |term (h+1) q|) * (q.totient:ℝ)^2 ≤
        (q.divisors.card:ℝ)*X := by
  rw [sum_mul]
  refine le_trans (sum_le_sum (s:=range X) fun h _ => term_bound hq (Nat.succ_ne_zero h)) ?_
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, sum_const, card_multiples, nsmul_eq_mul]
  exact_mod_cast Nat.div_mul_le_self X d

theorem card_eq {q : ℕ} (hq : Squarefree q) :
    (q.divisors.card:ℝ) = ∏ _p ∈ q.primeFactors, (2:ℝ) := by
  have h := expand hq (fun _ => 1) (fun _ => 1)
  simpa [one_add_one_eq_two] using h.symm

def K : ℝ := 8^64
lemma Kpos : 0 < K := by unfold K; positivity

theorem divisor_bound {q : ℕ} (hq : Squarefree q) :
    (q.divisors.card:ℝ) * (q:ℝ)^2 ≤ K * Real.sqrt q * (q.totient:ℝ)^2 := by
  let w (p : ℕ) : ℝ := if p < 64 then 8 else 1
  have hw : (∏ p ∈ q.primeFactors, w p) ≤ K := by
    have he : (∏ p ∈ q.primeFactors, w p) =
        ∏ _p ∈ q.primeFactors.filter (· < 64), (8:ℝ) := by
      rw [prod_filter]
    rw [he, prod_const]
    unfold K
    apply pow_le_pow_right₀ (by norm_num)
    exact le_trans (card_le_card (show q.primeFactors.filter (· < 64) ⊆ range 64 from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)) (card_range 64).le
  have he : (q:ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg q)) (sq_nonneg _))
  rw [card_eq hq, phi hq, he, Real.sqrt_prod _ (by intros; positivity),
    ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod (by intros; positivity) fun p hp => ?_
  have ht : (2:ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
  have hu : (8:ℝ) ≤ w p * Real.sqrt p := by
    unfold w
    split
    · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr (by linarith))
    · rename_i hn
      rw [one_mul, Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast le_of_not_gt hn
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  nlinarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ p)
    (show (p:ℝ) ≤ 2*((p:ℝ)-1) by linarith) 2]

theorem delta {q : ℕ} (hq : 2 ≤ q) :
    Real.sqrt q / (q:ℝ)^2 ≤ 2 * (1 / Real.sqrt (q-1:ℕ) - 1 / Real.sqrt q) := by
  have ha : 0 < q-1 := by omega
  let r := Real.sqrt (q-1:ℕ)
  let s := Real.sqrt q
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hsr : r ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q 1)
  have hsq : s^2 = (q:ℝ) := Real.sq_sqrt (by positivity)
  have hrq : r^2 = (q:ℝ)-1 := by
    unfold r
    rw [Real.sq_sqrt (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
  have h : 1 ≤ 2*s*(s-r) := by nlinarith [sq_nonneg (s-r)]
  change s / (q:ℝ)^2 ≤ 2*(1/r-1/s)
  rw [← hsq]
  field_simp
  nlinarith only [hsr, mul_le_mul_of_nonneg_right h hs.le]

def upper (X q : ℕ) := (2*K*X) * (1 / Real.sqrt (q-1:ℕ) - 1 / Real.sqrt q)

theorem upper_bound {q : ℕ} (hq : Squarefree q) (hq2 : 2 ≤ q) (X : ℕ) :
    (∑ h ∈ range X, |term (h+1) q|) ≤ upper X q := by
  have hk := Kpos
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  calc
    _ ≤ K * X * (Real.sqrt q / (q:ℝ)^2) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (q.totient:ℝ)^2)
      apply (term_total hq X).trans
      rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (divisor_bound hq) (Nat.cast_nonneg (α:=ℝ) X)]
    _ ≤ K * X * (2 * (1 / Real.sqrt (q-1:ℕ) - 1 / Real.sqrt q)) :=
      mul_le_mul_of_nonneg_left (delta hq2) (mul_nonneg hk.le (Nat.cast_nonneg X))
    _ = _ := by unfold upper; ring

theorem sum_upper (X Q N : ℕ) (_hQ : 1 ≤ Q) (hN : Q ≤ N) :
    ∑ q ∈ Ioc Q N, upper X q = (2*K*X) * (1 / Real.sqrt Q - 1 / Real.sqrt N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn, ih, upper, Nat.add_sub_cancel]
    ring

def tail (Q : ℕ) := (primorial Q).divisors.filter (Q < ·)
def error (Q h : ℕ) := ∑ q ∈ tail Q, |term h q|

theorem error_sum (X Q : ℕ) (hQ : 2 ≤ Q) :
    ∑ h ∈ range X, error Q (h+1) ≤ 2*K*X / Real.sqrt Q := by
  let N := max Q (primorial Q)
  have hN : Q ≤ N := le_max_left _ _
  have hsub : tail Q ⊆ Ioc Q N := by
    intro q hq
    obtain ⟨hd,hl⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨hl, le_trans (Nat.le_of_dvd (primorial_pos _) (dvd_of_mem_divisors hd))
      (le_max_right _ _)⟩
  unfold error
  rw [sum_comm]
  have hk := Kpos
  calc
    _ ≤ ∑ q ∈ tail Q, upper X q := by
      refine sum_le_sum fun q hq => upper_bound
        ((squarefree_primorial Q).squarefree_of_dvd (dvd_of_mem_divisors (mem_filter.mp hq).1))
        (hQ.trans (mem_Ioc.mp (hsub hq)).1.le) X
    _ ≤ ∑ q ∈ Ioc Q N, upper X q := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro q hq _
      have hq' := (mem_Ioc.mp hq).1
      have hp : 0 < q-1 := by omega
      unfold upper
      apply mul_nonneg (by positivity)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by
        exact_mod_cast Nat.sub_le q 1))
    _ ≤ _ := by
      rw [sum_upper X Q N (by omega) hN, div_eq_mul_one_div (2*K*X)]
      apply mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem lower (h : ℕ) (hh : Even h) (Q : ℕ) (hQ : 2 ≤ Q) :
    1 ≤ (∑ q ∈ Icc 1 Q, term h q) + error Q h := by
  have hs : (primorial Q).divisors.filter (fun q => ¬ Q < q) ⊆ Icc 1 Q := by
    intro q hq
    obtain ⟨hd,hb⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨pos_of_mem_divisors hd, le_of_not_gt hb⟩
  have he : (∑ q ∈ (primorial Q).divisors with ¬ Q < q, term h q) =
      ∑ q ∈ Icc 1 Q, term h q := by
    apply sum_subset hs
    intro q hq hn
    have hsf : ¬ Squarefree q := by
      intro hsf
      have hle := (mem_Icc.mp hq).2
      exact hn (mem_filter.mpr ⟨mem_divisors.mpr
        ⟨hsf.dvd_primorial.trans (primorial_dvd_primorial hle), primorial_ne_zero Q⟩,not_lt.mpr hle⟩)
    simp [term, moebius_eq_zero_of_not_squarefree hsf]
  apply (full_lower h hh Q hQ).trans
  rw [← sum_filter_add_sum_filter_not (primorial Q).divisors (Q < ·), he, add_comm]
  exact add_le_add le_rfl (sum_le_sum fun q _ => le_abs_self _)

theorem few_exceptions (X Q Y : ℕ) (hQ : 2 ≤ Q) (hY : 4 ≤ Y)
    (hsmall : 2*K*X / Real.sqrt Q ≤ (Y:ℝ)/8) :
    ∃ E : Finset ℕ, 2*E.card ≤ Y ∧ ∀ h ≤ X, Even h → h ∉ E →
      (1:ℝ)/2 ≤ ∑ q ∈ Icc 1 Q, term h q := by
  let D := (range X).filter (fun i => (1:ℝ)/2 < error Q (i+1))
  have hD : 4*D.card ≤ Y := by
    have hb : (D.card:ℝ)*(1/2) ≤ (Y:ℝ)/8 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine le_trans ?_ ((error_sum X Q hQ).trans hsmall)
      apply le_trans (b:=∑ i ∈ D, error Q (i+1))
      · exact sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          sum_nonneg fun _ _ => abs_nonneg _
    exact_mod_cast (by linarith : 4*(D.card:ℝ) ≤ Y)
  refine ⟨insert 0 (D.image (·+1)),?_,?_⟩
  · have hc := card_insert_le 0 (D.image (·+1))
    have hi : (D.image (·+1)).card ≤ D.card := card_image_le
    omega
  intro h hx hev hne
  have he : error Q h ≤ 1/2 := by
    by_contra! he
    apply hne
    cases h with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,rfl⟩)
  linarith [lower h hev Q hQ]

end
end WalkSeries
namespace WalkDist
open WalkSeries Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def model (Q n : ℕ) := ∑ q ∈ Icc 1 Q,
  (μ q:ℝ) / (q.totient:ℝ) *
    ∑ d ∈ q.divisors, if d ∣ n then (d:ℝ) * (μ (q/d):ℝ) else 0

def classWeight (h d Y : ℕ) :=
  ∑ p ∈ Ioc Y (2*Y), if d ∣ h+p then wt p else 0

theorem model_expand (h Y Q : ℕ) :
    (∑ p ∈ Ioc Y (2*Y), wt p * model Q (h+p)) =
    ∑ q ∈ Icc 1 Q, (μ q:ℝ) / (q.totient:ℝ) *
      ∑ d ∈ q.divisors, ((d:ℝ) * (μ (q/d):ℝ)) * classWeight h d Y := by
  unfold model
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  unfold classWeight
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  split <;> ring

theorem model_error (h Y Q : ℕ) (hY : Q ≤ Y)
    (E : ℝ) (hE : 0 ≤ E)
    (hw : ∀ d : ℕ, 0 < d → d ≤ Q → ∀ t ≤ 2*Y, ∀ c < d, Nat.Coprime c d →
      |residuePrefix wt t d c - (t:ℝ)/(d.totient:ℝ)| ≤ E) :
    |(∑ p ∈ Ioc Y (2*Y), wt p * model Q (h+p)) -
      (Y:ℝ) * ∑ q ∈ Icc 1 Q, term h q| ≤ Q^3 * (2*E) := by
  have hm (q : ℕ) : |(μ q:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=q)
  rw [model_expand, mul_sum, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, (Q:ℝ)*(Q*(2*E)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
      have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hb : |(μ q:ℝ) / (q.totient:ℝ)| ≤ 1 := by
        have he : |(q.totient:ℝ)| = q.totient := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_div,he,div_le_iff₀ (by linarith)]
        simpa using (hm q).trans ht
      unfold term
      rw [mul_left_comm (Y:ℝ), ← mul_sub, abs_mul]
      apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hb)
      rw [mul_sum, ← sum_sub_distrib]
      apply le_trans (abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ _d ∈ q.divisors, (Q:ℝ)*(2*E) := by
          refine sum_le_sum fun d hd => ?_
          have hd1 := Nat.pos_of_mem_divisors hd
          have hd2 := (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd)).trans hq2
          rw [mul_left_comm (Y:ℝ), ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
          refine mul_le_mul ?_ (class_sum h d Y hd1 (hd2.trans hY) E hE (hw d hd1 hd2))
            (abs_nonneg _) (by positivity)
          exact (mul_le_of_le_one_right (Nat.cast_nonneg d) (hm _)).trans (by exact_mod_cast hd2)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : q.divisors ⊆ Icc 1 Q := fun d hd => mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd)).trans hq2⟩
          exact_mod_cast (show q.divisors.card ≤ Q by simpa [Nat.card_Icc] using card_le_card hsub)
    _ = _ := by simp [Nat.card_Icc]; ring

theorem scales {X Y Q : ℕ} {L E : ℝ}
    (hE : 0 < E) (hL : 2 ≤ L) (hK : 32*K ≤ L) (hE' : 16*E ≤ L)
    (hX : L^44 ≤ (X:ℝ)) (hQ : Q = ⌊L^40⌋₊) (hY : Y = ⌊(X:ℝ)/L^2⌋₊) :
    2 ≤ Q ∧ Q ≤ Y ∧ 2*Y ≤ X ∧
    2*K*X / Real.sqrt Q ≤ (Y:ℝ)/8 ∧
    (Q:ℝ)^3 * (2 * (E * X / L^124)) ≤ (Y:ℝ)/4 := by
  have hk := Kpos
  have hl : 1 ≤ L := by linarith
  have hlp : 0 < L := by linarith
  have h2 : 2 ≤ L^2 := by nlinarith
  have hu : (Q:ℝ) ≤ L^40 := by rw [hQ]; exact Nat.floor_le (by positivity)
  have hv : L^40 < (Q:ℝ)+1 := by rw [hQ]; exact Nat.lt_floor_add_one _
  have h6 : L^6 ≤ (Q:ℝ) := by
    have h7 := pow_le_pow_right₀ hl (by decide : 7 ≤ 40)
    have h6' := one_le_pow₀ (n:=6) hl
    have ha := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L^6)
    rw [show (7:ℕ) = 6+1 from rfl, pow_succ] at h7
    linarith only [hv,h7,h6',ha]
  have hq2 : 2 ≤ Q := by
    have : (2:ℝ) ≤ Q := le_trans hL (le_trans
      (by simpa using (pow_le_pow_right₀ hl (by decide : 1 ≤ 6))) h6)
    exact_mod_cast this
  have hq : (Q:ℝ) * L^2 ≤ X := by
    calc
      _ ≤ L^40 * L^2 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ L^44 := by rw [← pow_add]; exact pow_le_pow_right₀ hl (by decide)
      _ ≤ _ := hX
  have hqy : Q ≤ Y := by
    rw [hY]
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hq)
  have hy : (Y:ℝ) * L^2 ≤ X := by
    rw [hY]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hy2 : 2*Y ≤ X := by
    have ha := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) Y)
    exact_mod_cast (show 2*(Y:ℝ) ≤ X by linarith only [hy,ha])
  have hx : (X:ℝ) ≤ 2*Y*L^2 := by
    have hm : (X:ℝ)/L^2 < Y+1 := by rw [hY]; exact Nat.lt_floor_add_one _
    have hyy : (1:ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
    apply (div_le_iff₀ (by positivity)).mp
    linarith
  refine ⟨hq2,hqy,hy2,?_,?_⟩
  · have hs : L^3 ≤ Real.sqrt Q := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
      exact h6
    have hqp : 0 < Real.sqrt Q := lt_of_lt_of_le (by positivity) hs
    rw [div_le_iff₀ hqp]
    calc
      _ ≤ 2*K*(2*Y*L^2) := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) hk.le)
      _ = (Y:ℝ)/8 * (32*K*L^2) := by ring
      _ ≤ (Y:ℝ)/8 * L^3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_right hK (sq_nonneg L)).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  · calc
      _ ≤ (L^40)^3 * (2 * (E * (2*Y*L^2) / L^124)) := by gcongr
      _ = (Y:ℝ)/4 * (16*E/L^2) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by positivity)).mpr
        (by rw [one_mul]; exact hE'.trans (by nlinarith)))

end
end WalkDist

open WalkDist WalkSeries Finset Filter OAI.LargePrimeGaps

theorem PrimeWalk.positive : OMA.R_oeis_a128280_R2_H2_R1.H2 := by
  intro B
  obtain ⟨E,hE,hd⟩ := uniform 124 40 (by decide) (by decide)
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : ∀ᶠ X : ℕ in atTop, (Real.log X)^44 ≤ (X:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        eventually_log_rpow_le_rpow ((44 : ℕ) : ℝ) (by norm_num : (0:ℝ) < 1))
  obtain ⟨X,hX,hgX,hlarge,hk,he,hb⟩ := (hd.and (hg.and
    ((hl.eventually (eventually_ge_atTop 2)).and
    ((hl.eventually (eventually_ge_atTop (32*K))).and
    ((hl.eventually (eventually_ge_atTop (16*E))).and
      (hl.eventually (eventually_ge_atTop ((B+4:ℕ):ℝ)))))))).exists
  let L := Real.log (X:ℝ)
  let Q := ⌊L^40⌋₊
  let Y := ⌊(X:ℝ)/L^2⌋₊
  obtain ⟨hQ,hQY,hY,hsm,hsm'⟩ := scales (Y:=Y) (Q:=Q) hE hlarge hk he hgX rfl rfl
  have hbig : B+4 ≤ Q := by
    apply Nat.le_floor
    exact le_trans hb (by simpa using
      (pow_le_pow_right₀ (show 1 ≤ L by change 2 ≤ L at hlarge; linarith)
        (by decide : 1 ≤ 40)))
  obtain ⟨F,hF,hc⟩ := few_exceptions X Q Y hQ (by omega) hsm
  have hlp : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hlarge
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : 1 ≤ Real.log (2*(X:ℝ)) :=
    le_trans (le_trans (by norm_num : (1:ℝ) ≤ 2) hlarge) (Real.log_le_log hp (by linarith))
  refine ⟨X,by omega,Y,rfl,by omega,hY,hlog,F,hF,?_⟩
  intro h hx hev hn
  have hu := model_error h Y Q hQY (E*X/L^124) (by positivity) (by
    intro d hd0 hdQ t ht c hc' hcop
    have hdn : (d:ℝ) ≤ L^40 := (show (d:ℝ) ≤ Q by exact_mod_cast hdQ).trans
      (Nat.floor_le (by positivity))
    exact hX t (ht.trans hY) d hd0 hdn c hc' hcop)
  have huv := (abs_le.mp (hu.trans hsm')).1
  have hv := mul_le_mul_of_nonneg_left (hc h hx hev hn) (Nat.cast_nonneg (α:=ℝ) Y)
  change (Y:ℝ)/4 ≤ ∑ p ∈ Ioc Y (2*Y), wt p * model Q (h+p)
  linarith only [huv,hv]

end

section

-- Dependency slice of the merged Erdős 878 subsequence proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos878.erdos_878.variants.second_question_subsequence.lean
/-!
The Vaughan identity and moment estimates below are
adapted and dependency-pruned from Kenta Kitamura's Apache-2.0 formalization:
https://github.com/KitaKen1/erdos-878-lean/blob/d4a8eecf0606b3eee7342c2040a31c8c30eb5d76/lean4web/PartsIILean4Web.lean .

Copyright (c) 2026 Kenta Kitamura, Gershon Bialer, Arend Mellendijk, Math Inc., Evan Chen,
Kenny Lau, Seewoo Lee, Ken Ono, and Jujian Zhang. Released under the Apache License 2.0.
-/
open Filter

open scoped BigOperators Topology
section

namespace Local878

namespace TrackB

open scoped ArithmeticFunction BigOperators

noncomputable def lambdaLE (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

noncomputable def lambdaGT (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if V < n then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

noncomputable def muLE (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

noncomputable def muGT (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if U < n then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

@[simp] theorem lambdaLE_apply (V n : ℕ) :
    lambdaLE V n = if n ≤ V then ArithmeticFunction.vonMangoldt n else 0 :=
  rfl

@[simp] theorem lambdaGT_apply (V n : ℕ) :
    lambdaGT V n = if V < n then ArithmeticFunction.vonMangoldt n else 0 :=
  rfl

@[simp] theorem muLE_apply (U n : ℕ) :
    muLE U n = if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0 :=
  rfl

@[simp] theorem muGT_apply (U n : ℕ) :
    muGT U n = if U < n then (ArithmeticFunction.moebius n : ℝ) else 0 :=
  rfl

theorem muLE_add_muGT (U : ℕ) :
    muLE U + muGT U = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
  ext n
  by_cases hn : n ≤ U
  · have hnot : ¬ U < n := not_lt.mpr hn
    simp [hn, hnot]
  · have hlt : U < n := lt_of_not_ge hn
    simp [hn, hlt]

theorem lambdaLE_add_lambdaGT (V : ℕ) :
    lambdaLE V + lambdaGT V =
      (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) := by
  ext n
  by_cases hn : n ≤ V
  · have hnot : ¬ V < n := not_lt.mpr hn
    simp [hn, hnot]
  · have hlt : V < n := lt_of_not_ge hn
    simp [hn, hlt]

noncomputable def vaughanTypeILog (U : ℕ) : ArithmeticFunction ℝ :=
  muLE U * ArithmeticFunction.log

noncomputable def vaughanTypeILambda (U V : ℕ) : ArithmeticFunction ℝ :=
  muLE U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lambdaLE V)

noncomputable def vaughanTypeII (U V : ℕ) : ArithmeticFunction ℝ :=
  lambdaGT V * (muGT U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))

theorem vaughan_identity_function (U V : ℕ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      lambdaLE V + vaughanTypeILog U - vaughanTypeILambda U V + vaughanTypeII U V := by
  have hMuZeta :
      (muLE U + muGT U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    rw [muLE_add_muGT, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  have hLambdaHigh :
      lambdaGT V = vaughanTypeILog U - vaughanTypeILambda U V + vaughanTypeII U V := by
    have hExpand :
        lambdaGT V = lambdaGT V *
            ((muLE U + muGT U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
      rw [hMuZeta, mul_one]
    have hDistribute :
        lambdaGT V *
            ((muLE U + muGT U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
          muLE U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lambdaGT V) +
            vaughanTypeII U V := by
      unfold vaughanTypeII
      ring
    have hLambdaHighEq :
        lambdaGT V =
          (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) - lambdaLE V := by
      have hsplit := lambdaLE_add_lambdaGT V
      rw [← hsplit]
      abel
    have hFirst :
        muLE U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lambdaGT V) =
          vaughanTypeILog U - vaughanTypeILambda U V := by
      rw [hLambdaHighEq, mul_sub, ArithmeticFunction.zeta_mul_vonMangoldt]
      unfold vaughanTypeILog vaughanTypeILambda
      ring
    rw [hExpand, hDistribute, hFirst]
  rw [← lambdaLE_add_lambdaGT V, hLambdaHigh]
  abel

theorem vaughan_identity (U V n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      lambdaLE V n + vaughanTypeILog U n - vaughanTypeILambda U V n +
        vaughanTypeII U V n := by
  have h := congrArg (fun a : ArithmeticFunction ℝ ↦ a n)
    (vaughan_identity_function U V)
  simpa only [ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg] using h

noncomputable def weightedArithmeticSum
    (I : Finset ℕ) (w : ℕ → ℂ) (a : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ I, (a n : ℂ) * w n

theorem vaughan_weighted_sum (U V : ℕ) (I : Finset ℕ) (w : ℕ → ℂ) :
    weightedArithmeticSum I w
        (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      weightedArithmeticSum I w (lambdaLE V) +
        weightedArithmeticSum I w (vaughanTypeILog U) -
        weightedArithmeticSum I w (vaughanTypeILambda U V) +
        weightedArithmeticSum I w (vaughanTypeII U V) := by
  unfold weightedArithmeticSum
  calc
    (∑ n ∈ I, ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) n : ℂ) * w n) =
        ∑ n ∈ I,
          ((lambdaLE V n : ℂ) * w n +
            (vaughanTypeILog U n : ℂ) * w n -
            (vaughanTypeILambda U V n : ℂ) * w n +
            (vaughanTypeII U V n : ℂ) * w n) := by
      apply Finset.sum_congr rfl
      intro n _hn
      have hreal := vaughan_identity U V n
      have hcomplex :
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
            (lambdaLE V n : ℂ) + (vaughanTypeILog U n : ℂ) -
              (vaughanTypeILambda U V n : ℂ) + (vaughanTypeII U V n : ℂ) := by
        exact_mod_cast hreal
      rw [hcomplex]
      ring
    _ = (∑ n ∈ I, (lambdaLE V n : ℂ) * w n) +
          (∑ n ∈ I, (vaughanTypeILog U n : ℂ) * w n) -
          (∑ n ∈ I, (vaughanTypeILambda U V n : ℂ) * w n) +
          (∑ n ∈ I, (vaughanTypeII U V n : ℂ) * w n) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

end TrackB

end Local878

end

section

namespace Local878.TrackB

open Finset

noncomputable section

theorem sum_Icc_inv_le_one_add_log (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ))⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have heq : ((harmonic N : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 N, ((d : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  linarith [heq ▸ h]

theorem sum_Icc_ite_dvd_inv_le (N g : ℕ) (hg : 1 ≤ g) :
    ∑ d ∈ Finset.Icc 1 N, (if g ∣ d then ((d : ℝ))⁻¹ else 0) ≤
      ((g : ℝ))⁻¹ * ∑ e ∈ Finset.Icc 1 N, ((e : ℝ))⁻¹ := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hsub : {d ∈ Finset.Icc 1 N | g ∣ d} ⊆
      (Finset.Icc 1 N).image (fun e => g * e) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdN⟩, hgd⟩ := hd
    refine Finset.mem_image.mpr ⟨d / g, ?_, Nat.mul_div_cancel' hgd⟩
    rw [Finset.mem_Icc]
    refine ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hgd),
      (Nat.div_le_self d g).trans hdN⟩
  calc ∑ d ∈ {d ∈ Finset.Icc 1 N | g ∣ d}, ((d : ℝ))⁻¹
      ≤ ∑ d ∈ (Finset.Icc 1 N).image (fun e => g * e), ((d : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = ∑ e ∈ Finset.Icc 1 N, (((g * e : ℕ) : ℝ))⁻¹ :=
        Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)
    _ = ((g : ℝ))⁻¹ * ∑ e ∈ Finset.Icc 1 N, ((e : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        push_cast
        rw [mul_inv]

theorem sum_Ioc_card_divisors_sq_le (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, ((m.divisors.card : ℕ) : ℝ) ^ 2 ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 := by
  classical
  set H : ℝ := ∑ e ∈ Finset.Icc 1 N, ((e : ℝ))⁻¹ with hH
  have hH_nonneg : 0 ≤ H := Finset.sum_nonneg fun e _ => by positivity
  have hH_le : H ≤ 1 + Real.log N := sum_Icc_inv_le_one_add_log N
  
  set A : ℕ → ℝ := fun g => ∑ d ∈ Finset.Icc 1 N,
    (if g ∣ d then ((d : ℝ))⁻¹ else 0) with hA
  have hA_nonneg : ∀ g, 0 ≤ A g := fun g =>
    Finset.sum_nonneg fun d _ => by by_cases h : g ∣ d <;> simp [h]
  have hA_le : ∀ g, 1 ≤ g → A g ≤ ((g : ℝ))⁻¹ * H := fun g hg =>
    sum_Icc_ite_dvd_inv_le N g hg
  
  have hcard : ∀ m ∈ Finset.Ioc 0 N,
      ((m.divisors.card : ℕ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) else 0) := by
    intro m hm
    obtain ⟨hm0, hmN⟩ := Finset.mem_Ioc.mp hm
    have hset : m.divisors = {d ∈ Finset.Icc 1 N | d ∣ m} := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        have hd0 : d ≠ 0 := by
          rintro rfl
          exact absurd (zero_dvd_iff.mp hdvd) (by omega)
        exact ⟨⟨by omega, (Nat.le_of_dvd hm0 hdvd).trans hmN⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hset, Finset.sum_boole]
  
  have hmain : ∑ m ∈ Finset.Ioc 0 N, ((m.divisors.card : ℕ) : ℝ) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
        ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
    calc ∑ m ∈ Finset.Ioc 0 N, ((m.divisors.card : ℕ) : ℝ) ^ 2
        = ∑ m ∈ Finset.Ioc 0 N, ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
            (if d₁ ∣ m then (1 : ℝ) else 0) * (if d₂ ∣ m then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hcard m hm, sq, Finset.sum_mul_sum]
      _ = ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ioc 0 N,
            (if d₁ ∣ m then (1 : ℝ) else 0) * (if d₂ ∣ m then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
            ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          have hpt : ∀ m : ℕ,
              (if d₁ ∣ m then (1 : ℝ) else 0) * (if d₂ ∣ m then (1 : ℝ) else 0) =
                (if Nat.lcm d₁ d₂ ∣ m then (1 : ℝ) else 0) := by
            intro m
            by_cases h1 : d₁ ∣ m <;> by_cases h2 : d₂ ∣ m
            · simp [h1, h2, Nat.lcm_dvd h1 h2]
            · have : ¬ Nat.lcm d₁ d₂ ∣ m := fun h =>
                h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
              simp [h1, h2, this]
            · have : ¬ Nat.lcm d₁ d₂ ∣ m := fun h =>
                h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
              simp [h1, h2, this]
            · have : ¬ Nat.lcm d₁ d₂ ∣ m := fun h =>
                h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
              simp [h1, h2, this]
          simp_rw [hpt]
          rw [Finset.sum_boole]
          norm_cast
          exact Nat.Ioc_filter_dvd_card_eq_div N (Nat.lcm d₁ d₂)
  rw [hmain]
  
  have hstep4 : ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
      ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
        ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
          (N : ℝ) * (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
    obtain ⟨h11, _⟩ := Finset.mem_Icc.mp hd₁
    obtain ⟨h21, _⟩ := Finset.mem_Icc.mp hd₂
    have hlcm0 : 0 < Nat.lcm d₁ d₂ :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have h1 : ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) :=
      Nat.cast_div_le
    refine h1.trans (le_of_eq ?_)
    have hgl : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hgpos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (by omega)
    have hgcd0 : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hgl, mul_comm (N : ℝ) ((Nat.gcd d₁ d₂ : ℕ) : ℝ),
      mul_div_mul_left _ _ hgcd0]
  refine hstep4.trans ?_
  
  have hgcd_le : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N,
      ((Nat.gcd d₁ d₂ : ℕ) : ℝ) ≤
        ∑ g ∈ Finset.Icc 1 N, (if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0) := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨h11, h1N⟩ := Finset.mem_Icc.mp hd₁
    have hgpos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (by omega)
    have hgle : Nat.gcd d₁ d₂ ≤ d₁ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)
    have hgmem : Nat.gcd d₁ d₂ ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsingle := Finset.single_le_sum
      (f := fun g => if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0)
      (fun g _ => by by_cases h : g ∣ d₁ ∧ g ∣ d₂ <;> simp [h]) hgmem
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using hsingle
  
  have hstep6 : ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
      (N : ℝ) * (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) ≤
        (N : ℝ) * ∑ g ∈ Finset.Icc 1 N, (g : ℝ) * (A g * A g) := by
    have hpoint : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N,
        (N : ℝ) * (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) ≤
          ∑ g ∈ Finset.Icc 1 N, (N : ℝ) *
            ((if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0) *
              (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) * (g : ℝ)) := by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨h11, _⟩ := Finset.mem_Icc.mp hd₁
      obtain ⟨h21, _⟩ := Finset.mem_Icc.mp hd₂
      have hfact : ∀ g : ℕ,
          (N : ℝ) * ((if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0) *
            (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) * (g : ℝ)) =
          (N : ℝ) * (if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0) /
            ((d₁ : ℝ) * (d₂ : ℝ)) := by
        intro g
        by_cases h1 : g ∣ d₁
        · by_cases h2 : g ∣ d₂
          · simp only [h1, h2, and_self, ite_true, div_eq_mul_inv, mul_inv]
            ring
          · simp [h1, h2]
        · simp [h1]
      simp_rw [hfact]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgcd_le d₁ hd₁ d₂ hd₂) (Nat.cast_nonneg N))
        (by positivity)
    calc ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
          (N : ℝ) * (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))
        ≤ ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
            ∑ g ∈ Finset.Icc 1 N, (N : ℝ) *
              ((if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0) *
                (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) * (g : ℝ)) :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ =>
            hpoint d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ Finset.Icc 1 N, ∑ g ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
            (N : ℝ) * ((if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0) *
              (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) * (g : ℝ)) :=
          Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ g ∈ Finset.Icc 1 N, ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
            (N : ℝ) * ((if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0) *
              (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) * (g : ℝ)) :=
          Finset.sum_comm
      _ = (N : ℝ) * ∑ g ∈ Finset.Icc 1 N, (g : ℝ) * (A g * A g) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [hA]
          have hterm : ∀ d₁ d₂ : ℕ,
              (N : ℝ) * ((if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0) *
                (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) * (g : ℝ)) =
              ((N : ℝ) * (g : ℝ) * (if g ∣ d₁ then ((d₁ : ℝ))⁻¹ else 0)) *
                (if g ∣ d₂ then ((d₂ : ℝ))⁻¹ else 0) := fun _ _ => by ring
          simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
          ring
  refine hstep6.trans ?_
  
  have hstep7 : ∑ g ∈ Finset.Icc 1 N, (g : ℝ) * (A g * A g) ≤ H * H * H := by
    have hterm : ∀ g ∈ Finset.Icc 1 N,
        (g : ℝ) * (A g * A g) ≤ ((g : ℝ))⁻¹ * (H * H) := by
      intro g hg
      obtain ⟨hg1, _⟩ := Finset.mem_Icc.mp hg
      have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hg1
      have hAg := hA_le g hg1
      have hAg0 := hA_nonneg g
      have hinvH : 0 ≤ ((g : ℝ))⁻¹ * H := mul_nonneg (by positivity) hH_nonneg
      calc (g : ℝ) * (A g * A g)
          ≤ (g : ℝ) * ((((g : ℝ))⁻¹ * H) * (((g : ℝ))⁻¹ * H)) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hgpos)
            exact mul_le_mul hAg hAg hAg0 hinvH
        _ = ((g : ℝ))⁻¹ * (H * H) := by
            field_simp
    calc ∑ g ∈ Finset.Icc 1 N, (g : ℝ) * (A g * A g)
        ≤ ∑ g ∈ Finset.Icc 1 N, ((g : ℝ))⁻¹ * (H * H) := Finset.sum_le_sum hterm
      _ = H * (H * H) := by rw [← Finset.sum_mul, ← hH]
      _ = H * H * H := by ring
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc (N : ℝ) * ∑ g ∈ Finset.Icc 1 N, (g : ℝ) * (A g * A g)
      ≤ (N : ℝ) * (H * H * H) := mul_le_mul_of_nonneg_left hstep7 hN0
    _ ≤ (N : ℝ) * ((1 + Real.log N) * (1 + Real.log N) * (1 + Real.log N)) := by
        have h1 : H * H * H ≤ (1 + Real.log N) * (1 + Real.log N) * (1 + Real.log N) := by
          have hl0 : (0 : ℝ) ≤ 1 + Real.log N := hH_nonneg.trans hH_le
          exact mul_le_mul (mul_le_mul hH_le hH_le hH_nonneg hl0) hH_le hH_nonneg
            (mul_nonneg hl0 hl0)
        exact mul_le_mul_of_nonneg_left h1 hN0
    _ = (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

end

end Local878.TrackB

end

section

namespace Local878.TrackB

open scoped ArithmeticFunction BigOperators

noncomputable def typeICoeff (U V : ℕ) : ArithmeticFunction ℝ :=
  muLE U * lambdaLE V

noncomputable def typeIICoeff (U : ℕ) : ArithmeticFunction ℝ :=
  muGT U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

theorem abs_muLE_le_one (U n : ℕ) : |muLE U n| ≤ 1 := by
  by_cases h : n ≤ U
  · simp only [muLE_apply, if_pos h]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · simp [h]

theorem abs_muGT_le_one (U n : ℕ) : |muGT U n| ≤ 1 := by
  by_cases h : U < n
  · simp only [muGT_apply, if_pos h]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · simp [h]

theorem lambdaLE_nonneg (V n : ℕ) : 0 ≤ lambdaLE V n := by
  simp only [lambdaLE_apply]
  split_ifs <;> positivity

theorem lambdaGT_nonneg (V n : ℕ) : 0 ≤ lambdaGT V n := by
  simp only [lambdaGT_apply]
  split_ifs <;> positivity

theorem lambdaLE_le_vonMangoldt (V n : ℕ) :
    lambdaLE V n ≤ ArithmeticFunction.vonMangoldt n := by
  simp only [lambdaLE_apply]
  split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg

theorem lambdaGT_le_log (V n : ℕ) : lambdaGT V n ≤ Real.log n := by
  simp only [lambdaGT_apply]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_le_log
  · exact Real.log_natCast_nonneg n

theorem vaughanTypeILambda_eq (U V : ℕ) :
    vaughanTypeILambda U V =
      typeICoeff U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  unfold vaughanTypeILambda typeICoeff
  ring

theorem abs_typeICoeff_le_log (U V n : ℕ) : |typeICoeff U V n| ≤ Real.log n := by
  rw [typeICoeff, ArithmeticFunction.mul_apply]
  calc
    |∑ ab ∈ n.divisorsAntidiagonal, muLE U ab.1 * lambdaLE V ab.2|
        ≤ ∑ ab ∈ n.divisorsAntidiagonal, |muLE U ab.1 * lambdaLE V ab.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ab ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ab.2 := by
      apply Finset.sum_le_sum
      intro ab _
      rw [abs_mul, abs_of_nonneg (lambdaLE_nonneg V ab.2)]
      exact (mul_le_mul_of_nonneg_right (abs_muLE_le_one U ab.1)
        (lambdaLE_nonneg V ab.2)).trans (by simpa using lambdaLE_le_vonMangoldt V ab.2)
    _ = Real.log n := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ b ↦ ArithmeticFunction.vonMangoldt b)]
      exact ArithmeticFunction.vonMangoldt_sum

theorem typeICoeff_eq_zero_of_mul_lt (U V n : ℕ) (hn : U * V < n) :
    typeICoeff U V n = 0 := by
  rw [typeICoeff, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have heq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : ab.1 ≤ U
  · have hb : ¬ ab.2 ≤ V := by
      intro hb
      have := Nat.mul_le_mul ha hb
      omega
    simp [hb]
  · simp [ha]

theorem abs_typeIICoeff_le_card_divisors (U n : ℕ) :
    |typeIICoeff U n| ≤ (n.divisors.card : ℝ) := by
  rw [typeIICoeff, ArithmeticFunction.coe_mul_zeta_apply]
  calc
    |∑ d ∈ n.divisors, muGT U d| ≤ ∑ d ∈ n.divisors, |muGT U d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ abs_muGT_le_one U d
    _ = _ := by simp

theorem typeIICoeff_eq_zero_of_le (U n : ℕ) (hn : n ≤ U) :
    typeIICoeff U n = 0 := by
  rw [typeIICoeff, ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have hdu : d ≤ U := (Nat.divisor_le hd).trans hn
  simp [not_lt.mpr hdu]

theorem weightedArithmeticSum_lambdaLE_eq_zero
    (V : ℕ) (I : Finset ℕ) (w : ℕ → ℂ) (hI : ∀ n ∈ I, V < n) :
    weightedArithmeticSum I w (lambdaLE V) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  simp [not_le.mpr (hI n hn)]

theorem sum_typeIICoeff_sq_le (U N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, typeIICoeff U n ^ 2) ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 := by
  apply le_trans _ (sum_Ioc_card_divisors_sq_le N)
  apply Finset.sum_le_sum
  intro n _
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_typeIICoeff_le_card_divisors U n) 2

theorem sum_typeIICoeff_sq_le_on_dyadic
    (U M : ℕ) (I : Finset ℕ) (hI : I ⊆ Finset.Ioc M (2 * M)) :
    (∑ n ∈ I, typeIICoeff U n ^ 2) ≤
      2 * (M : ℝ) * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
  have hsub : I ⊆ Finset.Ioc 0 (2 * M) :=
    hI.trans (Finset.Ioc_subset_Ioc (Nat.zero_le M) le_rfl)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_typeIICoeff_sq_le U (2 * M)

theorem sum_lambdaGT_sq_le_on_dyadic
    (V M : ℕ) (I : Finset ℕ) (hI : I ⊆ Finset.Ioc M (2 * M)) :
    (∑ n ∈ I, lambdaGT V n ^ 2) ≤
      (M : ℝ) * Real.log (2 * (M : ℝ) + 1) ^ 2 := by
  calc
    (∑ n ∈ I, lambdaGT V n ^ 2) ≤
        ∑ n ∈ Finset.Ioc M (2 * M), lambdaGT V n ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ ∑ _n ∈ Finset.Ioc M (2 * M), Real.log (2 * (M : ℝ) + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn0, hnM⟩ := Finset.mem_Ioc.mp hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le M).trans_lt hn0
      apply pow_le_pow_left₀ (lambdaGT_nonneg V n) _ 2
      refine (lambdaGT_le_log V n).trans (Real.log_le_log hnpos ?_)
      exact_mod_cast (show n ≤ 2 * M + 1 by omega)
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      congr 2
      omega

end Local878.TrackB

end

section

namespace Local878.TrackB

open Finset

noncomputable section

theorem dyadicBoxCount_le_three_log (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log n := by
  have hn0 : n ≠ 0 := by omega
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hpowR : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hcpos : (0 : ℝ) < Real.log 2 := by linarith
  have hlogpow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hX_pos : (0 : ℝ) < Real.log n := lt_of_lt_of_le hcpos hlogn
  have key : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log n := by
    have : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 =
        (Nat.log 2 n : ℝ) * Real.log 2 + Real.log 2 := by ring
    rw [this]
    linarith
  have key2 : 2 * Real.log n ≤ 3 * Real.log n * Real.log 2 := by nlinarith
  have h1 : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤
      3 * Real.log n * Real.log 2 := key.trans key2
  have h2 : ((Nat.log 2 n : ℝ) + 1) ≤ 3 * Real.log n :=
    le_of_mul_le_mul_right h1 hcpos
  push_cast
  exact h2

theorem Ioc_zero_eq_dyadic_biUnion (N : ℕ) (hN : 1 ≤ N) :
    Finset.Ioc 0 N =
      insert 1 ((Finset.range (Nat.log 2 N + 1)).biUnion
        (fun j => Finset.Ioc (2 ^ j) (min (2 ^ (j + 1)) N))) := by
  ext m
  simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
    le_min_iff]
  constructor
  · rintro ⟨hm0, hmN⟩
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    · refine Or.inr ⟨Nat.log 2 (m - 1), ?_, ?_, ?_, hmN⟩
      · have hle : m - 1 ≤ N := by omega
        exact Nat.lt_succ_of_le (Nat.log_mono_right hle)
      · have h := Nat.pow_log_le_self 2 (x := m - 1) (by omega)
        omega
      · have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (m - 1)
        omega
  · rintro (rfl | ⟨j, _, hjm, hm2, hmN⟩)
    · exact ⟨one_pos, hN⟩
    · exact ⟨lt_of_le_of_lt (Nat.zero_le _) hjm, hmN⟩

theorem dyadic_blocks_pairwiseDisjoint (N : ℕ) :
    Set.PairwiseDisjoint ↑(Finset.range (Nat.log 2 N + 1))
      (fun j => Finset.Ioc (2 ^ j) (min (2 ^ (j + 1)) N)) := by
  have key : ∀ i j : ℕ, i < j →
      Disjoint (Finset.Ioc (2 ^ i) (min (2 ^ (i + 1)) N))
        (Finset.Ioc (2 ^ j) (min (2 ^ (j + 1)) N)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro m hm hm'
    obtain ⟨_, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hm3, _⟩ := Finset.mem_Ioc.mp hm'
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
    have := le_min_iff.mp hm2
    omega
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem sum_Ioc_eq_one_add_dyadic {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Ioc 0 N, f n) = f 1 +
      ∑ j ∈ range (Nat.log 2 N + 1),
        ∑ n ∈ Ioc (2 ^ j) (min (2 ^ (j + 1)) N), f n := by
  classical
  have hnot : 1 ∉ (range (Nat.log 2 N + 1)).biUnion
      (fun j ↦ Ioc (2 ^ j) (min (2 ^ (j + 1)) N)) := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp h
    have := (mem_Ioc.mp hj).1
    have := Nat.one_le_two_pow (n := j)
    omega
  rw [Ioc_zero_eq_dyadic_biUnion N hN, sum_insert hnot,
    sum_biUnion (dyadic_blocks_pairwiseDisjoint N)]

theorem sum_Ioc_eq_dyadic_of_one_eq_zero {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (N : ℕ) (hf : f 1 = 0) :
    (∑ n ∈ Ioc 0 N, f n) =
      ∑ j ∈ range (Nat.log 2 N + 1),
        ∑ n ∈ Ioc (2 ^ j) (min (2 ^ (j + 1)) N), f n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [sum_Ioc_eq_one_add_dyadic f N hN, hf, zero_add]

theorem sum_sum_Ioc_eq_dyadic (f : ℕ → ℕ → ℂ) (X Y : ℕ)
    (hleft : ∀ n, f 1 n = 0) (hright : ∀ m, f m 1 = 0) :
    (∑ m ∈ Ioc 0 X, ∑ n ∈ Ioc 0 Y, f m n) =
      ∑ i ∈ range (Nat.log 2 X + 1), ∑ j ∈ range (Nat.log 2 Y + 1),
        ∑ m ∈ Ioc (2 ^ i) (min (2 ^ (i + 1)) X),
          ∑ n ∈ Ioc (2 ^ j) (min (2 ^ (j + 1)) Y), f m n := by
  rw [sum_Ioc_eq_dyadic_of_one_eq_zero (fun m ↦ ∑ n ∈ Ioc 0 Y, f m n)
    X (by simp [hleft])]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_Ioc_eq_dyadic_of_one_eq_zero (f _) Y (hright _)]
  rw [sum_comm]

theorem correlation_product_filter_eq_Ioc (M B P Y n₁ n₂ : ℕ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    {m ∈ Ioc M B | P < m * n₁ ∧ m * n₁ ≤ Y ∧ P < m * n₂ ∧ m * n₂ ≤ Y} =
      Ioc (max M (max (P / n₁) (P / n₂)))
        (min B (min (Y / n₁) (Y / n₂))) := by
  ext m
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff,
    Nat.div_lt_iff_lt_mul hn₁, Nat.div_lt_iff_lt_mul hn₂,
    Nat.le_div_iff_mul_le hn₁, Nat.le_div_iff_mul_le hn₂]
  tauto

theorem sum_correlation_product_filter_eq_Ioc (M B P Y n₁ n₂ : ℕ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (f : ℕ → ℂ) :
    (∑ m ∈ Ioc M B,
      if P < m * n₁ ∧ m * n₁ ≤ Y ∧ P < m * n₂ ∧ m * n₂ ≤ Y then f m else 0) =
      ∑ m ∈ Ioc (max M (max (P / n₁) (P / n₂)))
        (min B (min (Y / n₁) (Y / n₂))), f m := by
  rw [← sum_filter, correlation_product_filter_eq_Ioc M B P Y n₁ n₂ hn₁ hn₂]

end

end Local878.TrackB

end

section

namespace Local878.TrackB

open Finset

open scoped ArithmeticFunction

noncomputable section

theorem sum_Ioc_divisors_swap (M : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ m ∈ Finset.Ioc 0 M, ∑ e ∈ m.divisors, F e m =
      ∑ e ∈ Finset.Ioc 0 M, ∑ f ∈ Finset.Ioc 0 (M / e), F e (e * f) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (i := fun p => ⟨p.2, p.1 / p.2⟩)
    (j := fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, e⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hm0, hmM⟩, hdvd, hne⟩ := hp
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos hdvd hm0
    refine ⟨⟨he0, le_trans (Nat.le_of_dvd hm0 hdvd) hmM⟩, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hm0 hdvd) he0
    · exact Nat.div_le_div_right hmM
  · rintro ⟨e, f⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨he0, heM⟩, hf0, hfM⟩ := hp
    have hefM : e * f ≤ M := by
      have hfe := (Nat.le_div_iff_mul_le he0).mp hfM
      calc e * f = f * e := Nat.mul_comm e f
        _ ≤ M := hfe
    exact ⟨⟨by positivity, hefM⟩, Dvd.intro f rfl, by positivity⟩
  · rintro ⟨m, e⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp
    obtain ⟨_, hdvd, _⟩ := hp
    simp [Nat.mul_div_cancel' hdvd]
  · rintro ⟨e, f⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
    obtain ⟨⟨he0, _⟩, _, _⟩ := hp
    simp [Nat.mul_div_cancel_left f he0]
  · rintro ⟨m, e⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp
    obtain ⟨_, hdvd, _⟩ := hp
    simp [Nat.mul_div_cancel' hdvd]

theorem weightedArithmeticSum_convolution_Ioc
    (a b : ArithmeticFunction ℝ) (Y : ℕ) (w : ℕ → ℂ) :
    weightedArithmeticSum (Ioc 0 Y) w (a * b) =
      ∑ m ∈ Ioc 0 Y, ∑ n ∈ Ioc 0 (Y / m),
        (a m : ℂ) * (b n : ℂ) * w (m * n) := by
  unfold weightedArithmeticSum
  have hexpand :
      (∑ r ∈ Ioc 0 Y, ((a * b) r : ℂ) * w r) =
        ∑ r ∈ Ioc 0 Y, ∑ m ∈ r.divisors,
          (a m : ℂ) * (b (r / m) : ℂ) * w r := by
    apply sum_congr rfl
    intro r _
    simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul]
    exact Nat.sum_divisorsAntidiagonal (fun m n ↦ (a m : ℂ) * (b n : ℂ) * w r)
  rw [hexpand]
  rw [sum_Ioc_divisors_swap]
  apply sum_congr rfl
  intro m hm
  have hmpos := (mem_Ioc.mp hm).1
  apply sum_congr rfl
  intro n _
  rw [Nat.mul_div_cancel_left n hmpos]

theorem Ioc_div_eq_product_filter (Y m : ℕ) (hm : 0 < m) :
    Ioc 0 (Y / m) = {n ∈ Ioc 0 Y | m * n ≤ Y} := by
  ext n
  simp only [mem_Ioc, mem_filter]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨⟨hn, h.trans (Nat.div_le_self Y m)⟩, ?_⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm).mp h
  · rintro ⟨⟨hn, _⟩, h⟩
    exact ⟨hn, (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using h)⟩

def productBandTerm (a b : ArithmeticFunction ℝ) (P Y : ℕ) (w : ℕ → ℂ)
    (m n : ℕ) : ℂ :=
  if P < m * n ∧ m * n ≤ Y then (a m : ℂ) * (b n : ℂ) * w (m * n) else 0

theorem productBandTerm_swap (a b : ArithmeticFunction ℝ) (P Y : ℕ)
    (w : ℕ → ℂ) (m n : ℕ) :
    productBandTerm a b P Y w m n = productBandTerm b a P Y w n m := by
  unfold productBandTerm
  rw [Nat.mul_comm n m]
  split_ifs <;> ring

theorem sum_productBandTerm_swap (a b : ArithmeticFunction ℝ) (P Y : ℕ)
    (w : ℕ → ℂ) (I J : Finset ℕ) :
    (∑ m ∈ I, ∑ n ∈ J, productBandTerm a b P Y w m n) =
      ∑ n ∈ J, ∑ m ∈ I, productBandTerm b a P Y w n m := by
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  exact productBandTerm_swap a b P Y w m n

theorem weightedArithmeticSum_convolution_band
    (a b : ArithmeticFunction ℝ) (P Y : ℕ) (w : ℕ → ℂ) :
    weightedArithmeticSum (Ioc P Y) w (a * b) =
      ∑ m ∈ Ioc 0 Y, ∑ n ∈ Ioc 0 Y, productBandTerm a b P Y w m n := by
  have hband : {n ∈ Ioc 0 Y | P < n} = Ioc P Y := by
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  have hweight :
      weightedArithmeticSum (Ioc P Y) w (a * b) =
        weightedArithmeticSum (Ioc 0 Y) (fun n ↦ if P < n then w n else 0) (a * b) := by
    unfold weightedArithmeticSum
    rw [← hband, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : P < n <;> simp only [hn, ite_true, ite_false, mul_zero]
  rw [hweight, weightedArithmeticSum_convolution_Ioc]
  apply sum_congr rfl
  intro m hm
  rw [Ioc_div_eq_product_filter Y m (mem_Ioc.mp hm).1, sum_filter]
  apply sum_congr rfl
  intro n _
  unfold productBandTerm
  by_cases hlo : P < m * n <;> by_cases hhi : m * n ≤ Y <;> simp [hlo, hhi]

theorem weightedArithmeticSum_typeII_eq_dyadic (U V P Y : ℕ) (hU : 1 ≤ U)
    (w : ℕ → ℂ) :
    weightedArithmeticSum (Ioc P Y) w (vaughanTypeII U V) =
      ∑ i ∈ range (Nat.log 2 Y + 1), ∑ j ∈ range (Nat.log 2 Y + 1),
        ∑ m ∈ Ioc (2 ^ i) (min (2 ^ (i + 1)) Y),
          ∑ n ∈ Ioc (2 ^ j) (min (2 ^ (j + 1)) Y),
            productBandTerm (lambdaGT V) (typeIICoeff U) P Y w m n := by
  change weightedArithmeticSum (Ioc P Y) w (lambdaGT V * typeIICoeff U) = _
  rw [weightedArithmeticSum_convolution_band]
  apply sum_sum_Ioc_eq_dyadic
  · intro n
    simp [productBandTerm, lambdaGT_apply]
  · intro m
    simp [productBandTerm, typeIICoeff_eq_zero_of_le U 1 hU]

theorem norm_weightedArithmeticSum_typeII_le_dyadic (U V P Y : ℕ) (hU : 1 ≤ U)
    (w : ℕ → ℂ) :
    ‖weightedArithmeticSum (Ioc P Y) w (vaughanTypeII U V)‖ ≤
      ∑ i ∈ range (Nat.log 2 Y + 1), ∑ j ∈ range (Nat.log 2 Y + 1),
        ‖∑ m ∈ Ioc (2 ^ i) (min (2 ^ (i + 1)) Y),
          ∑ n ∈ Ioc (2 ^ j) (min (2 ^ (j + 1)) Y),
            productBandTerm (lambdaGT V) (typeIICoeff U) P Y w m n‖ := by
  rw [weightedArithmeticSum_typeII_eq_dyadic U V P Y hU w]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)

theorem norm_weightedArithmeticSum_typeII_le_of_box_bound
    (U V P Y : ℕ) (hU : 1 ≤ U) (hY : 2 ≤ Y) (w : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hbox : ∀ i ∈ range (Nat.log 2 Y + 1), ∀ j ∈ range (Nat.log 2 Y + 1),
      ‖∑ m ∈ Ioc (2 ^ i) (min (2 ^ (i + 1)) Y),
        ∑ n ∈ Ioc (2 ^ j) (min (2 ^ (j + 1)) Y),
          productBandTerm (lambdaGT V) (typeIICoeff U) P Y w m n‖ ≤ B) :
    ‖weightedArithmeticSum (Ioc P Y) w (vaughanTypeII U V)‖ ≤
      9 * Real.log (Y : ℝ) ^ 2 * B := by
  calc
    ‖weightedArithmeticSum (Ioc P Y) w (vaughanTypeII U V)‖ ≤
        ∑ _i ∈ range (Nat.log 2 Y + 1), ∑ _j ∈ range (Nat.log 2 Y + 1), B :=
      (norm_weightedArithmeticSum_typeII_le_dyadic U V P Y hU w).trans
        (sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hbox i hi j hj)
    _ = ((Nat.log 2 Y + 1 : ℕ) : ℝ) ^ 2 * B := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ (3 * Real.log (Y : ℝ)) ^ 2 * B :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (dyadicBoxCount_le_three_log Y hY) 2) hB
    _ = _ := by ring

end

end Local878.TrackB

end
section

namespace Local878.TrackB

open Finset

open scoped ComplexConjugate

noncomputable section

theorem ofReal_sum_norm_sq_eq_sum_correlation
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (b : β → ℝ) (phi878 : α → β → ℂ) :
    ((∑ m ∈ I, ‖∑ n ∈ J, (b n : ℂ) * phi878 m n‖ ^ 2) : ℂ) =
      ∑ n₁ ∈ J, ∑ n₂ ∈ J, ((b n₁ * b n₂ : ℝ) : ℂ) *
        ∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂) := by
  simp_rw [← Complex.mul_conj']
  simp_rw [map_sum, map_mul, Complex.conj_ofReal]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ hn₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ hn₂
  apply Finset.sum_congr rfl
  intro m hm
  rw [Complex.ofReal_mul]
  ring

theorem sum_norm_sq_inner_le_sum_abs_mul_norm_correlation
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (b : β → ℝ) (phi878 : α → β → ℂ) :
    (∑ m ∈ I, ‖∑ n ∈ J, (b n : ℂ) * phi878 m n‖ ^ 2) ≤
      ∑ n₁ ∈ J, ∑ n₂ ∈ J, |b n₁| * |b n₂| *
        ‖∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂)‖ := by
  let R : ℝ := ∑ m ∈ I, ‖∑ n ∈ J, (b n : ℂ) * phi878 m n‖ ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand := ofReal_sum_norm_sq_eq_sum_correlation I J b phi878
  change R ≤ _
  calc
    R = ‖(R : ℂ)‖ := by simp [abs_of_nonneg hR]
    _ = ‖∑ n₁ ∈ J, ∑ n₂ ∈ J, ((b n₁ * b n₂ : ℝ) : ℂ) *
        ∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂)‖ :=
      congrArg norm (by simpa [R] using hexpand)
    _ ≤ ∑ n₁ ∈ J, ‖∑ n₂ ∈ J, ((b n₁ * b n₂ : ℝ) : ℂ) *
        ∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂)‖ := norm_sum_le _ _
    _ ≤ ∑ n₁ ∈ J, ∑ n₂ ∈ J, ‖((b n₁ * b n₂ : ℝ) : ℂ) *
        ∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂)‖ := by
      apply Finset.sum_le_sum
      intro n₁ hn₁
      exact norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n₁ hn₁
      apply Finset.sum_congr rfl
      intro n₂ hn₂
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_sq_sum_mul_sum_le_sq_sum_mul_correlation
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (a : α → ℝ) (b : β → ℝ) (phi878 : α → β → ℂ) :
    ‖∑ m ∈ I, (a m : ℂ) * ∑ n ∈ J, (b n : ℂ) * phi878 m n‖ ^ 2 ≤
      (∑ m ∈ I, a m ^ 2) *
        ∑ n₁ ∈ J, ∑ n₂ ∈ J, |b n₁| * |b n₂| *
          ‖∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂)‖ := by
  let v : α → ℂ := fun m => ∑ n ∈ J, (b n : ℂ) * phi878 m n
  have htri :
      ‖∑ m ∈ I, (a m : ℂ) * v m‖ ≤ ∑ m ∈ I, |a m| * ‖v m‖ := by
    calc
      _ ≤ ∑ m ∈ I, ‖(a m : ℂ) * v m‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsquare :
      ‖∑ m ∈ I, (a m : ℂ) * v m‖ ^ 2 ≤ (∑ m ∈ I, |a m| * ‖v m‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq I (fun m => |a m|) (fun m => ‖v m‖)
  have hcorr := sum_norm_sq_inner_le_sum_abs_mul_norm_correlation I J b phi878
  change ‖∑ m ∈ I, (a m : ℂ) * v m‖ ^ 2 ≤ _
  calc
    _ ≤ (∑ m ∈ I, |a m| * ‖v m‖) ^ 2 := hsquare
    _ ≤ (∑ m ∈ I, a m ^ 2) * ∑ m ∈ I, ‖v m‖ ^ 2 := by
      simpa only [sq_abs] using hcauchy
    _ ≤ (∑ m ∈ I, a m ^ 2) *
        ∑ n₁ ∈ J, ∑ n₂ ∈ J, |b n₁| * |b n₂| *
          ‖∑ m ∈ I, phi878 m n₁ * conj (phi878 m n₂)‖ :=
      mul_le_mul_of_nonneg_left hcorr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem sum_abs_mul_ite_eq_diagonal_add_offDiagonal
    (J : Finset ℕ) (b : ℕ → ℝ) (D : ℝ) (K : ℕ → ℕ → ℝ) :
    (∑ n₁ ∈ J, ∑ n₂ ∈ J, |b n₁| * |b n₂| *
        (if n₁ = n₂ then D else K n₁ n₂)) =
      D * (∑ n ∈ J, b n ^ 2) +
        ∑ n₁ ∈ J, ∑ n₂ ∈ J,
          if n₁ = n₂ then 0 else |b n₁| * |b n₂| * K n₁ n₂ := by
  calc
    _ = ∑ n₁ ∈ J, (|b n₁| ^ 2 * D +
        ∑ n₂ ∈ J, if n₁ = n₂ then 0 else |b n₁| * |b n₂| * K n₁ n₂) := by
      apply Finset.sum_congr rfl
      intro n₁ hn₁
      calc
        _ = (∑ n₂ ∈ J, if n₁ = n₂ then |b n₁| * |b n₂| * D else 0) +
            ∑ n₂ ∈ J, if n₁ = n₂ then 0 else |b n₁| * |b n₂| * K n₁ n₂ := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro n₂ hn₂
          split_ifs <;> ring
        _ = _ := by simp [hn₁, pow_two]
    _ = (∑ n ∈ J, |b n| ^ 2 * D) +
        ∑ n₁ ∈ J, ∑ n₂ ∈ J,
          if n₁ = n₂ then 0 else |b n₁| * |b n₂| * K n₁ n₂ := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [← Finset.sum_mul]
      simp_rw [sq_abs]
      ring

end

end Local878.TrackB

end

section

namespace Local878.TrackB

open Finset

noncomputable section

def typeIIUpperPairs (J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (J ×ˢ J).filter fun p => p.1 < p.2

def typeIIShiftPairs (N : ℕ) (J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 N ×ˢ J).filter fun p => p.2 + p.1 ∈ J

theorem sum_typeIIUpperPairs_eq_sum_typeIIShiftPairs
    {R : Type*} [AddCommMonoid R] (N : ℕ) (J : Finset ℕ)
    (F : ℕ → ℕ → R) (hJ : J ⊆ Finset.Ioc N (2 * N)) :
    ∑ p ∈ typeIIUpperPairs J, F p.1 p.2 =
      ∑ p ∈ typeIIShiftPairs N J, F p.2 (p.2 + p.1) := by
  refine Finset.sum_nbij'
    (i := fun p : ℕ × ℕ => (p.2 - p.1, p.1))
    (j := fun p : ℕ × ℕ => (p.2, p.2 + p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n₁, n₂⟩ hp
    simp only [typeIIUpperPairs, typeIIShiftPairs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hn₁, hn₂⟩, hlt⟩ := hp
    have hn₁Ioc := Finset.mem_Ioc.mp (hJ hn₁)
    have hn₂Ioc := Finset.mem_Ioc.mp (hJ hn₂)
    refine ⟨⟨⟨Nat.sub_pos_iff_lt.mpr hlt, ?_⟩, hn₁⟩, ?_⟩
    · omega
    · simpa [Nat.add_sub_of_le hlt.le] using hn₂
  · rintro ⟨d, n⟩ hp
    simp only [typeIIUpperPairs, typeIIShiftPairs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hd, hn⟩, hnd⟩ := hp
    exact ⟨⟨hn, hnd⟩, by omega⟩
  · rintro ⟨n₁, n₂⟩ hp
    simp only [typeIIUpperPairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨_, hlt⟩ := hp
    simp [Nat.add_sub_of_le hlt.le]
  · rintro ⟨d, n⟩ hp
    simp
  · rintro ⟨n₁, n₂⟩ hp
    simp only [typeIIUpperPairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨_, hlt⟩ := hp
    simp [Nat.add_sub_of_le hlt.le]

theorem sum_typeIIUpperPairs_eq_sum_lt
    {R : Type*} [AddCommMonoid R] (J : Finset ℕ) (F : ℕ → ℕ → R) :
    ∑ p ∈ typeIIUpperPairs J, F p.1 p.2 =
      ∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ < n₂ then F n₁ n₂ else 0 := by
  rw [typeIIUpperPairs, Finset.sum_filter, Finset.sum_product]

theorem sum_offDiagonal_eq_two_mul_sum_typeIIUpperPairs
    {R : Type*} [CommSemiring R] (J : Finset ℕ) (F : ℕ → ℕ → R)
    (hsymm : ∀ n₁ ∈ J, ∀ n₂ ∈ J, F n₁ n₂ = F n₂ n₁) :
    (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ = n₂ then 0 else F n₁ n₂) =
      2 * ∑ p ∈ typeIIUpperPairs J, F p.1 p.2 := by
  have hsplit :
      (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ = n₂ then 0 else F n₁ n₂) =
        (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ < n₂ then F n₁ n₂ else 0) +
        (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₂ < n₁ then F n₁ n₂ else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n₁ hn₁
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n₂ hn₂
    rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · have hnot : ¬n₂ < n₁ := Nat.not_lt.mpr hlt.le
      simp [hlt, hlt.ne, hnot]
    · subst n₂
      simp
    · have hnot : ¬n₁ < n₂ := Nat.not_lt.mpr hgt.le
      simp [hgt, hgt.ne', hnot]
  have hlower :
      (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₂ < n₁ then F n₁ n₂ else 0) =
        ∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ < n₂ then F n₁ n₂ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n₁ hn₁
    apply Finset.sum_congr rfl
    intro n₂ hn₂
    by_cases hlt : n₁ < n₂
    · simp [hlt, hsymm n₂ hn₂ n₁ hn₁]
    · simp [hlt]
  rw [hsplit, hlower, ← sum_typeIIUpperPairs_eq_sum_lt J F]
  ring

theorem sum_typeIIShiftPairs_eq_sum_shift
    {R : Type*} [AddCommMonoid R] (N : ℕ) (J : Finset ℕ)
    (G : ℕ → ℕ → R) :
    ∑ p ∈ typeIIShiftPairs N J, G p.1 p.2 =
      ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ J,
        if n + d ∈ J then G d n else 0 := by
  rw [typeIIShiftPairs, Finset.sum_filter, Finset.sum_product]

theorem sum_offDiagonal_eq_two_mul_sum_shifts
    {R : Type*} [CommSemiring R] (N : ℕ) (J : Finset ℕ)
    (F : ℕ → ℕ → R) (hJ : J ⊆ Finset.Ioc N (2 * N))
    (hsymm : ∀ n₁ ∈ J, ∀ n₂ ∈ J, F n₁ n₂ = F n₂ n₁) :
    (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ = n₂ then 0 else F n₁ n₂) =
      2 * ∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ J,
        if n + d ∈ J then F n (n + d) else 0 := by
  rw [sum_offDiagonal_eq_two_mul_sum_typeIIUpperPairs J F hsymm]
  rw [sum_typeIIUpperPairs_eq_sum_typeIIShiftPairs N J F hJ]
  rw [sum_typeIIShiftPairs_eq_sum_shift N J
    (fun d n => F n (n + d))]

theorem sum_sq_shift_le_sum_sq (J : Finset ℕ) (b : ℕ → ℝ) (d : ℕ) :
    (∑ n ∈ J.filter (fun n => n + d ∈ J), b (n + d) ^ 2) ≤
      ∑ n ∈ J, b n ^ 2 := by
  let S := J.filter fun n => n + d ∈ J
  have hinj : Set.InjOn (fun n : ℕ => n + d) (↑S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ h
    exact Nat.add_right_cancel h
  have himage : Finset.image (fun n : ℕ => n + d) S ⊆ J := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_filter.mp hn).2
  change (∑ n ∈ S, b (n + d) ^ 2) ≤ _
  calc
    _ = ∑ k ∈ Finset.image (fun n : ℕ => n + d) S, b k ^ 2 := by
      symm
      exact Finset.sum_image hinj
    _ ≤ ∑ n ∈ J, b n ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg himage
        (fun n hnJ hnimage => sq_nonneg (b n))

theorem sum_abs_mul_shift_le_sum_sq (J : Finset ℕ) (b : ℕ → ℝ) (d : ℕ) :
    (∑ n ∈ J.filter (fun n => n + d ∈ J), |b n| * |b (n + d)|) ≤
      ∑ n ∈ J, b n ^ 2 := by
  let S := J.filter fun n => n + d ∈ J
  have hfirst : (∑ n ∈ S, b n ^ 2) ≤ ∑ n ∈ J, b n ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro n hnJ hnS
    exact sq_nonneg (b n)
  have hsecond : (∑ n ∈ S, b (n + d) ^ 2) ≤ ∑ n ∈ J, b n ^ 2 := by
    simpa [S] using sum_sq_shift_le_sum_sq J b d
  change (∑ n ∈ S, |b n| * |b (n + d)|) ≤ _
  calc
    _ ≤ ∑ n ∈ S, (b n ^ 2 + b (n + d) ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := two_mul_le_add_sq |b n| |b (n + d)|
      rw [sq_abs, sq_abs] at h
      linarith
    _ = ((∑ n ∈ S, b n ^ 2) + ∑ n ∈ S, b (n + d) ^ 2) / 2 := by
      calc
        _ = (∑ n ∈ S, b n ^ 2 / 2) +
            ∑ n ∈ S, b (n + d) ^ 2 / 2 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro n hn
          ring
        _ = _ := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          ring
    _ ≤ ((∑ n ∈ J, b n ^ 2) + ∑ n ∈ J, b n ^ 2) / 2 := by
      gcongr
    _ = ∑ n ∈ J, b n ^ 2 := by ring

theorem sum_shift_kernel_le_moment_mul_sum
    (N : ℕ) (J : Finset ℕ) (b : ℕ → ℝ) (K : ℕ → ℝ)
    (hK : ∀ d ∈ Finset.Ioc 0 N, 0 ≤ K d) :
    (∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ J,
        if n + d ∈ J then |b n| * |b (n + d)| * K d else 0) ≤
      (∑ n ∈ J, b n ^ 2) * ∑ d ∈ Finset.Ioc 0 N, K d := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_abs_mul_shift_le_sum_sq J b d) (hK d hd)

theorem sum_offDiagonal_distanceKernel_le
    (N : ℕ) (J : Finset ℕ) (b : ℕ → ℝ) (K : ℕ → ℝ)
    (hJ : J ⊆ Finset.Ioc N (2 * N))
    (hK : ∀ d ∈ Finset.Ioc 0 N, 0 ≤ K d) :
    (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ = n₂ then 0 else
        |b n₁| * |b n₂| * K (max n₁ n₂ - min n₁ n₂)) ≤
      2 * (∑ n ∈ J, b n ^ 2) * ∑ d ∈ Finset.Ioc 0 N, K d := by
  let F : ℕ → ℕ → ℝ := fun n₁ n₂ =>
    |b n₁| * |b n₂| * K (max n₁ n₂ - min n₁ n₂)
  have hsymm : ∀ n₁ ∈ J, ∀ n₂ ∈ J, F n₁ n₂ = F n₂ n₁ := by
    intro n₁ hn₁ n₂ hn₂
    dsimp [F]
    rw [max_comm, min_comm]
    ring
  rw [show (∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ = n₂ then 0 else
      |b n₁| * |b n₂| * K (max n₁ n₂ - min n₁ n₂)) =
      ∑ n₁ ∈ J, ∑ n₂ ∈ J, if n₁ = n₂ then 0 else F n₁ n₂ by rfl]
  rw [sum_offDiagonal_eq_two_mul_sum_shifts N J F hJ hsymm]
  have hshift := sum_shift_kernel_le_moment_mul_sum N J b K hK
  calc
    2 * (∑ d ∈ Finset.Ioc 0 N, ∑ n ∈ J,
        if n + d ∈ J then F n (n + d) else 0) ≤
        2 * ((∑ n ∈ J, b n ^ 2) * ∑ d ∈ Finset.Ioc 0 N, K d) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [F] using hshift
      · norm_num
    _ = 2 * (∑ n ∈ J, b n ^ 2) * ∑ d ∈ Finset.Ioc 0 N, K d := by ring

theorem productBandTerm_typeII_ne_zero_properties
    (U V P Y m n : ℕ) (w : ℕ → ℂ)
    (ht : productBandTerm (lambdaGT V) (typeIICoeff U) P Y w m n ≠ 0) :
    (P < m * n ∧ m * n ≤ Y) ∧ V < m ∧ U < n := by
  have hb : P < m * n ∧ m * n ≤ Y := by
    by_contra h
    simp [productBandTerm, h] at ht
  have hm : V < m := by
    by_contra h
    simp [productBandTerm, lambdaGT_apply, h] at ht
  have hn : U < n := by
    by_contra h
    have hz := typeIICoeff_eq_zero_of_le U n (by omega)
    simp [productBandTerm, hz] at ht
  exact ⟨hb, hm, hn⟩

end
end Local878.TrackB
end

end

section

-- Phase and spacing lemmas adapted from the Council proof of MO 485166.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/172215
namespace OMA.Mo485166

open Finset

noncomputable def realPhase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

theorem realPhase_add (x y : ℝ) :
    realPhase (x + y) = realPhase x * realPhase y := by
  unfold realPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem realPhase_zero : realPhase 0 = 1 := by simp [realPhase]

@[simp] theorem norm_realPhase (x : ℝ) : ‖realPhase x‖ = 1 := by
  simp [realPhase, Complex.norm_exp]

theorem realPhase_intCast (m : ℤ) : realPhase (m : ℝ) = 1 := by
  unfold realPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem realPhase_add_int (x : ℝ) (m : ℤ) : realPhase (x + m) = realPhase x := by
  rw [realPhase_add, realPhase_intCast, mul_one]

theorem stdAddChar_intCast_eq_realPhase {m : ℕ} [NeZero m] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod m) = realPhase ((n : ℝ) / m) := by
  rw [ZMod.stdAddChar_coe, realPhase]
  congr 1
  push_cast
  ring

theorem norm_realPhase_sub_le (x y : ℝ) :
    ‖realPhase x - realPhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : realPhase x - realPhase y = (realPhase (x - y) - 1) * realPhase y := by
    rw [sub_mul, ← realPhase_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_realPhase, mul_one, realPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * (x - y) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hsin
  linarith

theorem norm_realPhase_sub_one_ge (x : ℝ) :
    4 * ‖(x : UnitAddCircle)‖ ≤ ‖realPhase x - 1‖ := by
  rw [UnitAddCircle.norm_eq]
  let y := x - (round x : ℤ)
  have hxy : realPhase x = realPhase y := by
    rw [← realPhase_add_int y (round x)]
    congr 1
    exact (sub_add_cancel x (round x)).symm
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  rw [hxy]
  change 4 * |y| ≤ _
  rw [realPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hsmall : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have h := Real.mul_abs_le_abs_sin hsmall
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |y|) = 2 * |y| by field_simp] at h
  linarith

private theorem sum_prefix_by_parts (f g : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, f j * g j) =
      (∑ j ∈ range n, f j) * g n -
        ∑ k ∈ range n, (∑ j ∈ range (k + 1), f j) * (g (k + 1) - g k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    rw [sum_range_succ (f := f)]
    ring

/-- Partial summation against an additive character of a monotone phase.
The estimate applies equally to an arithmetic progression weight and to a periodic phase. -/
theorem norm_sum_modulated_le (f : ℕ → ℂ) (g : ℕ → ℝ) (hg : Monotone g)
    (b E : ℝ) (hE : 0 ≤ E) (n : ℕ)
    (hf : ∀ k ≤ n, ‖∑ j ∈ range k, f j‖ ≤ E) :
    ‖∑ j ∈ range n, f j * realPhase (b * g j)‖ ≤
      E * (1 + 2 * Real.pi * |b| * (g n - g 0)) := by
  rw [sum_prefix_by_parts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_realPhase, mul_one]
  calc
    _ ≤ E + ∑ k ∈ range n, ‖(∑ j ∈ range (k + 1), f j) *
        (realPhase (b * g (k + 1)) - realPhase (b * g k))‖ :=
      add_le_add (hf n le_rfl) (norm_sum_le _ _)
    _ ≤ E + ∑ k ∈ range n, E * (2 * Real.pi * |b| * (g (k + 1) - g k)) := by
      apply add_le_add_right
      refine sum_le_sum fun k hk ↦ ?_
      rw [norm_mul]
      have hphase := norm_realPhase_sub_le (b * g (k + 1)) (b * g k)
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ k)))] at hphase
      exact mul_le_mul (hf (k+1) (mem_range.mp hk)) (by simpa [mul_assoc] using hphase)
        (norm_nonneg _) hE
    _ = _ := by
      rw [← mul_sum, ← mul_sum, sum_range_sub]
      ring

/-- Deviations from the complete mean of a periodic bounded weight have
uniformly bounded prefix sums. -/
theorem norm_sum_periodic_sub_mean_le (f : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hper : Function.Periodic f q) (hf : ∀ j, ‖f j‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ range n, (f j - (∑ j ∈ range q, f j) / q)‖ ≤ 2 * (q : ℝ) := by
  let c := (∑ j ∈ range q, f j) / (q : ℂ)
  let w := fun j ↦ f j - c
  have hc : ‖c‖ ≤ 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hq), one_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum (s := range q) fun j _ ↦ hf j)
  have hw : ∀ j, ‖w j‖ ≤ 2 := fun j ↦
    (norm_sub_le _ _).trans (by linarith [hf j])
  have hzero : (∑ j ∈ range q, w j) = 0 := by
    simp only [w, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, c]
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq']; ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : q ≤ n
    · have he : n = q + (n - q) := by omega
      have htail : ∀ j : ℕ, w (q + j) = w j := fun j ↦ by
        dsimp [w]
        rw [add_comm q j, hper j]
      conv_lhs => rw [he]
      rw [sum_range_add, hzero, zero_add]
      simpa only [htail, w, c] using ih (n - q) (by omega)
    · calc
        _ ≤ ∑ j ∈ range n, ‖w j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ range n, (2 : ℝ) := sum_le_sum fun j _ ↦ hw j
        _ = 2 * (n : ℝ) := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := by gcongr; omega

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

private theorem rational_abs_ge_inv_den (r : ℚ) (hr : r ≠ 0) :
    1 / (r.den : ℝ) ≤ |(r : ℝ)| := by
  have hn : r.num ≠ 0 := fun h ↦ hr (Rat.zero_of_num_zero h)
  have ha : (1 : ℝ) ≤ |(r.num : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def, abs_div, abs_of_pos (by exact_mod_cast r.den_pos : (0 : ℝ) < r.den)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

/-- The multiples of a reduced fraction cannot approach an integer more
closely than a single step of the denominator. -/
theorem rational_mul_int_spacing {r : ℚ} {d : ℤ} (hd : 0 < d) (hq : d < r.den)
    (z : ℤ) : 1 / (r.den : ℝ) ≤ |(r : ℝ) * d - z| := by
  let u := r * (d : ℚ) - (z : ℚ)
  have hu : u ≠ 0 := by
    intro h
    have he : r * (d : ℚ) = (z : ℚ) := sub_eq_zero.mp h
    have hv : r = (z : ℚ) / (d : ℚ) :=
      (eq_div_iff (by exact_mod_cast hd.ne')).mpr he
    have hdvd := Rat.den_dvd z d
    rw [← Rat.intCast_div_eq_divInt, ← hv] at hdvd
    exact (not_le_of_gt hq) (Int.le_of_dvd hd hdvd)
  have hden : u.den ≤ r.den := by
    dsimp [u]
    rw [Rat.sub_intCast_den]
    exact Nat.le_of_dvd r.den_pos (by simpa using Rat.mul_den_dvd r (d : ℚ))
  have hle : (u.den : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hden
  have hpos : 0 < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have h := (one_div_le_one_div_of_le hpos hle).trans (rational_abs_ge_inv_den u hu)
  simpa [u] using h

/-- For a real close to a reduced fraction, the first half block of multiples
still has spacing at least half a step, even after reduction modulo one. -/
theorem near_rational_mul_spacing {r : ℚ} {θ : ℝ}
    (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    {d : ℤ} (hd : 0 < d) (hq : 2 * d ≤ (r.den : ℤ))
    (z : ℤ) : 1 / (2 * (r.den : ℝ)) ≤ |θ * d - z| := by
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdrq : 2 * (d : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hq
  have h := rational_mul_int_spacing (r := r) (d := d) hd (by omega) z
  have habs : |(θ - r) * (d : ℝ)| ≤ 1 / (2 * (r.den : ℝ)) := by
    rw [abs_mul, abs_of_pos hdr]
    calc
      _ ≤ (1 / (r.den : ℝ)^2) * d := mul_le_mul_of_nonneg_right hθ hdr.le
      _ ≤ (1 / (r.den : ℝ)^2) * ((r.den : ℝ) / 2) := by gcongr; linarith
      _ = _ := by field_simp
  have ht := abs_add_le (θ * (d : ℝ) - (z : ℝ)) (-((θ - r) * (d : ℝ)))
  rw [show θ * (d : ℝ) - (z : ℝ) + -((θ - r) * (d : ℝ)) = (r : ℝ) * d - z by ring,
    abs_neg] at ht
  have he : 1 / (r.den : ℝ) = 2 * (1 / (2 * (r.den : ℝ))) := by ring
  linarith

/-- A reciprocal truncated at `A`, including the value at zero. -/
noncomputable def reciprocalCap (A x : ℝ) : ℝ :=
  if x = 0 then A else min A (1 / x)

private theorem reciprocalCap_nonneg {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    0 ≤ reciprocalCap A x := by
  unfold reciprocalCap
  split_ifs <;> positivity

private theorem reciprocalCap_le (A x : ℝ) : reciprocalCap A x ≤ A := by
  unfold reciprocalCap
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem sum_reciprocalCap_le_harmonic {α : Type*} (s : Finset α)
    (t : α → ℝ) {D : ℕ} (hD : 0 < D) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (D : ℝ) ≤ |t i - t j|) :
    (∑ i ∈ s, reciprocalCap A (t i)) ≤ A + (D : ℝ) * (harmonic D : ℝ) := by
  let k := fun i ↦ ⌊(D : ℝ) * t i⌋₊
  let M := fun j : ℕ ↦ if j = 0 then A else (D : ℝ) / j
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hfloor (i : α) (hi : i ∈ s) : (k i : ℝ) ≤ (D : ℝ) * t i :=
    Nat.floor_le (mul_nonneg hDr.le (ht i hi).1)
  have hk (i : α) (hi : i ∈ s) : k i ∈ range (D + 1) := by
    have h : (D : ℝ) * t i ≤ D := mul_le_of_le_one_right hDr.le (ht i hi).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le h))
  have hinj : Set.InjOn k s := by
    intro i hi j hj hij
    by_contra hne
    have hil := hfloor i hi
    have hjl := hfloor j hj
    have hiu : (D : ℝ) * t i < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hju : (D : ℝ) * t j < (k j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hij] at hil hiu
    have hd := mul_le_mul_of_nonneg_left (hsep i hi j hj hne) hDr.le
    rw [mul_one_div_cancel hDr.ne', ← abs_of_pos hDr, ← abs_mul, mul_sub] at hd
    rcases le_abs.mp hd with h | h <;> linarith
  have hn : ∀ j, 0 ≤ M j := by
    intro j
    unfold M
    split_ifs <;> positivity
  have hc (i : α) (hi : i ∈ s) : reciprocalCap A (t i) ≤ M (k i) := by
    by_cases h : k i = 0
    · simpa only [M, if_pos h] using reciprocalCap_le A (t i)
    have hpos : 0 < (k i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hp : 0 < t i := by
      by_contra! hp
      have : (k i : ℝ) ≤ 0 := (hfloor i hi).trans (mul_nonpos_of_nonneg_of_nonpos hDr.le hp)
      exact (not_le_of_gt hpos) this
    simp only [M, if_neg h, reciprocalCap, if_neg hp.ne']
    refine (min_le_right _ _).trans ?_
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ (1 / t i) * ((D : ℝ) * t i) := mul_le_mul_of_nonneg_left (hfloor i hi) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ i ∈ s, M (k i) := sum_le_sum hc
    _ = ∑ j ∈ s.image k, M j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range (D + 1), M j :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hk) fun j _ _ ↦ hn j
    _ = _ := by
      have hset : (range (D + 1)).erase 0 = Icc 1 D := by
        ext j
        simp only [mem_erase, mem_range, mem_Icc]
        omega
      rw [← sum_erase_add _ _ (mem_range.mpr (Nat.zero_lt_succ D)), hset]
      have hs : (∑ j ∈ Icc 1 D, M j) = (D : ℝ) * (harmonic D : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
        simp [M, hj0, div_eq_mul_inv]
      rw [hs]
      simp [M, add_comm]

/-- A bound for the squared capped reciprocal on a separated collection
of signed representatives. -/
theorem sum_reciprocalCap_sq_of_separated {α : Type*} (s : Finset α)
    (t : α → ℝ) {D : ℕ} (hD : 0 < D) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ i ∈ s, |t i| ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (D : ℝ) ≤ |t i - t j|) :
    (∑ i ∈ s, reciprocalCap A |t i| ^ 2)
      ≤ 2 * A * (A + (D : ℝ) * (harmonic D : ℝ)) := by
  have splitBound (b : Bool) :
      (∑ i ∈ s.filter (fun i ↦ decide (0 ≤ t i) = b), reciprocalCap A |t i|)
        ≤ A + (D : ℝ) * (harmonic D : ℝ) := by
    apply sum_reciprocalCap_le_harmonic _ _ hD hA
    · intro i hi
      exact ⟨abs_nonneg _, ht i (mem_filter.mp hi).1⟩
    · intro i hi j hj hij
      obtain ⟨hi, hib⟩ := mem_filter.mp hi
      obtain ⟨hj, hjb⟩ := mem_filter.mp hj
      specialize hsep i hi j hj hij
      cases b
      · simp only [decide_eq_false_iff_not, not_le] at hib hjb
        simpa only [abs_of_neg hib, abs_of_neg hjb, neg_sub_neg, abs_sub_comm] using hsep
      · simp only [decide_eq_true_eq] at hib hjb
        simpa only [abs_of_nonneg hib, abs_of_nonneg hjb] using hsep
  have hs : ∑ i ∈ s, reciprocalCap A |t i| ≤ 2 * (A + (D : ℝ) * (harmonic D : ℝ)) := by
    have h := sum_filter_add_sum_filter_not s (fun i ↦ 0 ≤ t i) (fun i ↦ reciprocalCap A |t i|)
    have h1 := splitBound true
    have h0 := splitBound false
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h0
    linarith
  calc
    _ ≤ ∑ i ∈ s, A * reciprocalCap A |t i| := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (reciprocalCap_le _ _) (by
        exact reciprocalCap_nonneg hA (abs_nonneg _))
    _ = A * ∑ i ∈ s, reciprocalCap A |t i| := by rw [mul_sum]
    _ ≤ _ := by simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hs hA

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

private noncomputable def centeredRepresentative (x : ℝ) : ℝ := x - (round x : ℤ)

/-- A half block of a rationally approximable sequence has a harmonic bound. -/
theorem sum_reciprocalCap_sq_halfBlock (r : ℚ) (θ : ℝ)
    (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2) (b : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ range (r.den / 2 + 1), reciprocalCap A ‖((θ * (b + k : ℕ) : ℝ) : UnitAddCircle)‖ ^ 2) ≤
      2 * A * (A + ((2 * r.den : ℕ) : ℝ) * (harmonic (2 * r.den) : ℝ)) := by
  let t := fun k : ℕ ↦ centeredRepresentative (θ * (b + k : ℕ))
  have hnorm (k : ℕ) : ‖((θ * (b + k : ℕ) : ℝ) : UnitAddCircle)‖ = |t k| :=
    UnitAddCircle.norm_eq
  simp_rw [hnorm]
  refine sum_reciprocalCap_sq_of_separated _ _ (by have := r.den_pos; omega) hA ?_ ?_
  · intro k hk
    exact (abs_sub_round (θ * (b + k : ℕ))).trans (by norm_num)
  · intro i hi j hj hij
    have hforward {i j : ℕ} (hij : j < i) (hi : i ∈ range (r.den / 2 + 1)) :
        1 / ((2 * r.den : ℕ) : ℝ) ≤ |t i - t j| := by
      have hi' := mem_range.mp hi
      have hd : 0 < (i : ℤ) - (j : ℤ) := by omega
      have hd' : 2 * ((i : ℤ) - (j : ℤ)) ≤ (r.den : ℤ) := by omega
      have h := near_rational_mul_spacing hθ hd hd'
        (round (θ * (b + i : ℕ)) - round (θ * (b + j : ℕ)))
      push_cast at h ⊢
      convert h using 2
      unfold t centeredRepresentative
      push_cast
      ring
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      exact hforward h hj
    · exact hforward h hi

private theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (B J : ℕ)
    (hB : 0 < B) (f : ℕ → R) :
    (∑ a ∈ range (J * B), f a) =
      ∑ j ∈ range J, ∑ k ∈ range B, f (j * B + k) := by
  let g (x : ℕ × ℕ) := f (x.1 * B + x.2)
  change _ = ∑ j ∈ range J, ∑ k ∈ range B, g (j, k)
  rw [← sum_product (f := g)]
  symm
  refine sum_bij (fun x _ ↦ x.1 * B + x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hj, hk⟩ := mem_product.mp hx
    have hu : x.1 + 1 ≤ J := mem_range.mp hj
    have hv := (Nat.mul_le_mul_right B hu)
    rw [Nat.add_mul, one_mul] at hv
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp hk) _).trans_le hv)
  · intro x hx y hy h
    have mod_eq (x : ℕ × ℕ) (hx : x ∈ range J ×ˢ range B) :
        (x.1 * B + x.2) % B = x.2 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hx).2)]
    have hd : x.2 = y.2 := by
      simpa only [mod_eq x hx, mod_eq y hy] using congrArg (· % B) h
    refine Prod.ext (Nat.eq_of_mul_eq_mul_right hB ?_) hd
    rw [← hd] at h
    exact Nat.add_right_cancel h
  · intro a ha
    have hj : a / B < J := (Nat.div_lt_iff_lt_mul hB).mpr (mem_range.mp ha)
    have hk := Nat.mod_lt a hB
    exact ⟨(a / B, a % B), mem_product.mpr ⟨mem_range.mpr hj, mem_range.mpr hk⟩,
      by simpa [mul_comm] using Nat.div_add_mod a B⟩
  · simp [g]

/-- Partition a long interval into half blocks and sum the spacing estimate. -/
theorem sum_reciprocalCap_sq_range (r : ℚ) (θ : ℝ)
    (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2) (L : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ range (L + 1), reciprocalCap A ‖((θ * k : ℝ) : UnitAddCircle)‖ ^ 2) ≤
      (2 * (L : ℝ) / r.den + 1) * (2 * A * (A + ((2 * r.den : ℕ) : ℝ) * harmonic (2 * r.den))) := by
  let B := r.den / 2 + 1
  let J := L / B + 1
  let f := fun k : ℕ ↦ reciprocalCap A ‖((θ * k : ℝ) : UnitAddCircle)‖ ^ 2
  have hB : 0 < B := Nat.succ_pos _
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hsize : L + 1 ≤ J * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self (L / B))
  have hJ : (J : ℝ) ≤ 2 * (L : ℝ) / r.den + 1 := by
    have hle : (r.den : ℝ) ≤ 2 * B := by
      exact_mod_cast (show r.den ≤ 2 * B by dsimp [B]; omega)
    have h := Nat.cast_div_le (α := ℝ) (m := L) (n := B)
    rw [show (J : ℝ) = ((L / B : ℕ) : ℝ) + 1 by simp [J]]
    apply add_le_add_left
    refine h.trans ?_
    apply (div_le_div_iff₀ hBr hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  let T := 2 * A * (A + ((2 * r.den : ℕ) : ℝ) * (harmonic (2 * r.den) : ℝ))
  have hT : 0 ≤ T := by
    have hH : (0 : ℝ) ≤ (harmonic (2 * r.den) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity
    unfold T
    positivity
  change (∑ k ∈ range (L+1), f k) ≤ _ * T
  calc
    _ ≤ ∑ k ∈ range (J * B), f k :=
      sum_le_sum_of_subset_of_nonneg (range_mono hsize) fun k _ _ ↦ sq_nonneg _
    _ = ∑ j ∈ range J, ∑ k ∈ range B, f (j * B + k) := sum_range_blocks B J hB f
    _ ≤ ∑ _j ∈ range J, T := sum_le_sum fun j _ ↦ sum_reciprocalCap_sq_halfBlock r θ hθ (j * B) hA
    _ = (J : ℝ) * T := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ hT

end OMA.Mo485166

end

section

namespace WalkFourier
open Finset OMA.Mo485166
open scoped ComplexConjugate
noncomputable section

def e (θ : ℝ) (n : ℕ) := realPhase (θ*n)

@[simp] theorem norm_e (θ : ℝ) (n : ℕ) : ‖e θ n‖ = 1 := norm_realPhase _

theorem e_add (θ : ℝ) (n m : ℕ) : e θ (n+m) = e θ n * e θ m := by
  simp only [e, Nat.cast_add, mul_add, realPhase_add]

theorem e_mul (θ : ℝ) (n m : ℕ) : e θ (n*m) = e (θ*n) m := by
  simp only [e, Nat.cast_mul, mul_assoc]

theorem e_pow (θ : ℝ) (n : ℕ) : e θ n = realPhase θ ^ n := by
  induction n with
  | zero => simp [e]
  | succ n ih => rw [e_add, ih, pow_succ]; simp [e]

theorem geom (θ : ℝ) (N : ℕ) (A : ℝ) (hA : (N:ℝ) ≤ A) :
    ‖∑ n ∈ range N, e θ n‖ ≤ reciprocalCap A ‖(θ : UnitAddCircle)‖ := by
  have ht : ‖∑ n ∈ range N, e θ n‖ ≤ A :=
    (norm_sum_le _ _).trans (by simpa using hA)
  unfold reciprocalCap
  split
  · exact ht
  rename_i hne
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have h := norm_realPhase_sub_one_ge θ
  have hz : realPhase θ ≠ 1 := by
    intro he
    rw [he, sub_self, norm_zero] at h
    linarith
  apply le_min ht
  simp_rw [e_pow]
  rw [geom_sum_eq hz, norm_div]
  have hb : ‖realPhase θ ^ N - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp [norm_pow, one_add_one_eq_two])
  rw [div_le_div_iff₀ (by linarith) hp]
  linarith [mul_le_mul_of_nonneg_right hb hp.le]

theorem geom_window (θ : ℝ) (u v : ℕ) (A : ℝ) (hv : (v:ℝ) ≤ A) :
    ‖∑ n ∈ Ioc u v, e θ n‖ ≤ reciprocalCap A ‖(θ : UnitAddCircle)‖ := by
  have he : (∑ n ∈ Ioc u v, e θ n) =
      e θ (u+1) * ∑ n ∈ range (v-u), e θ n := by
    rw [mul_sum]
    symm
    refine sum_bij (fun n _ => u+1+n) ?_ ?_ ?_ ?_
    · simpa only [mem_range, mem_Ioc] using
        (show ∀ n < v-u, u < u+1+n ∧ u+1+n ≤ v by intros; omega)
    · intro i _ j _ hij; omega
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
      exact ⟨n-(u+1),mem_range.mpr (by omega),by omega⟩
    · intro n hn; exact (e_add θ (u+1) n).symm
  rw [he,norm_mul,norm_e,one_mul]
  exact geom θ _ A ((by exact_mod_cast Nat.sub_le v u : ((v-u:ℕ):ℝ) ≤ v).trans hv)

theorem small_multiple {r : ℚ} {θ : ℝ} (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    {d : ℕ} (hd : 0 < d) (hq : 2*d ≤ r.den) (v : ℕ) :
    ‖∑ n ∈ Ioc 0 v, e (θ*d) n‖ ≤ 2*(r.den:ℝ) := by
  refine (geom_window _ 0 v _ le_rfl).trans ?_
  have hp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hl : 1 / (2 * (r.den : ℝ)) ≤ ‖((θ*d:ℝ) : UnitAddCircle)‖ := by
    rw [UnitAddCircle.norm_eq]
    simpa using near_rational_mul_spacing hθ (d:=(d:ℤ)) (by omega) (by omega)
      (round (θ*d))
  have hn : 0 < ‖((θ*d:ℝ) : UnitAddCircle)‖ := lt_of_lt_of_le (by positivity) hl
  rw [reciprocalCap, if_neg hn.ne']
  apply le_trans (min_le_right _ _)
  exact (div_le_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl)

end
end WalkFourier

end

section

namespace WalkFourier
open Finset OMA.Mo485166 Local878.TrackB
open scoped ComplexConjugate
noncomputable section

def band (θ : ℝ) (Y m n : ℕ) : ℂ :=
  if 0 < m*n ∧ m*n ≤ Y then e θ (m*n) else 0

def kernel (θ : ℝ) (M d : ℕ) := reciprocalCap (2*(M:ℝ)) ‖((θ*d:ℝ) : UnitAddCircle)‖

theorem kernel_nonneg (θ : ℝ) (M d : ℕ) : 0 ≤ kernel θ M d := by
  unfold kernel reciprocalCap
  split
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem phase_sub (θ : ℝ) (a b m : ℕ) (h : b ≤ a) :
    e θ (m*a) * conj (e θ (m*b)) = e (θ*(a-b:ℕ)) m := by
  have hc : e θ (m*b) * conj (e θ (m*b)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_e]
    norm_num
  have hi : e θ (m*a) = e (θ*(a-b:ℕ)) m * e θ (m*b) := by
    rw [← e_mul, ← e_add, mul_comm (a-b), ← mul_add, Nat.sub_add_cancel h]
  rw [hi,mul_assoc,hc,mul_one]

theorem corr_le (θ : ℝ) (Y M B a b : ℕ) (hB : B ≤ 2*M)
    (ha : 0 < a) (hb : 0 < b) (h : b ≤ a) :
    ‖∑ m ∈ Ioc M B, band θ Y m a * conj (band θ Y m b)‖ ≤ kernel θ M (a-b) := by
  have he (m : ℕ) :
      band θ Y m a * conj (band θ Y m b) =
        if 0 < m*a ∧ m*a ≤ Y ∧ 0 < m*b ∧ m*b ≤ Y then e (θ*(a-b:ℕ)) m else 0 := by
    unfold band
    rw [← phase_sub θ a b m h]
    split_ifs <;> simp_all <;> omega
  simp_rw [he]
  rw [sum_correlation_product_filter_eq_Ioc M B 0 Y a b ha hb]
  unfold kernel
  exact geom_window _ _ _ _ (by
    exact_mod_cast (min_le_left B (min (Y/a) (Y/b))).trans hB)

theorem corr_symm (θ : ℝ) (Y M B a b : ℕ) (hB : B ≤ 2*M)
    (ha : 0 < a) (hb : 0 < b) :
    ‖∑ m ∈ Ioc M B, band θ Y m a * conj (band θ Y m b)‖ ≤
      kernel θ M (max a b - min a b) := by
  rcases le_total b a with h|h
  · rw [max_eq_left h,min_eq_right h]
    exact corr_le θ Y M B a b hB ha hb h
  · rw [max_eq_right h,min_eq_left h]
    have he : (∑ m ∈ Ioc M B, band θ Y m a * conj (band θ Y m b)) =
        conj (∑ m ∈ Ioc M B, band θ Y m b * conj (band θ Y m a)) := by
      simp [map_sum, mul_comm]
    rw [he,Complex.norm_conj]
    exact corr_le θ Y M B b a hB hb ha h

theorem box (A D : ArithmeticFunction ℝ) (θ : ℝ) (M B Y N : ℕ) (J : Finset ℕ)
    (hB : B ≤ 2*M) (hJ : J ⊆ Ioc N (2*N)) :
    ‖∑ m ∈ Ioc M B, ∑ n ∈ J, productBandTerm A D 0 Y (e θ) m n‖ ^ 2 ≤
      (∑ m ∈ Ioc M B, A m ^ 2) * (∑ n ∈ J, D n ^ 2) *
        ((M:ℝ) + 2 * ∑ d ∈ Ioc 0 N, kernel θ M d) := by
  let I := Ioc M B
  let K := fun a b => kernel θ M (max a b - min a b)
  have he :
      (∑ m ∈ I, ∑ n ∈ J, productBandTerm A D 0 Y (e θ) m n) =
        ∑ m ∈ I, (A m : ℂ) * ∑ n ∈ J, (D n : ℂ) * band θ Y m n := by
    simp_rw [Finset.mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    unfold productBandTerm band
    split <;> simp [mul_assoc]
  have hu (a) (ha : a ∈ J) (b) (hb : b ∈ J) :
      ‖∑ m ∈ I, band θ Y m a * conj (band θ Y m b)‖ ≤
        if a = b then (M:ℝ) else K a b := by
    split
    · subst b
      apply le_trans (norm_sum_le _ _)
      calc
        _ ≤ ∑ _m ∈ I, (1:ℝ) := by
          refine sum_le_sum fun m _ => ?_
          rw [norm_mul, Complex.norm_conj]
          unfold band
          split <;> simp
        _ ≤ _ := by
          simp only [I,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
          exact_mod_cast (by omega : B-M ≤ M)
    · exact corr_symm θ Y M B a b hB
        (Nat.zero_le N |>.trans_lt (mem_Ioc.mp (hJ ha)).1)
        (Nat.zero_le N |>.trans_lt (mem_Ioc.mp (hJ hb)).1)
  rw [he]
  apply le_trans (norm_sq_sum_mul_sum_le_sq_sum_mul_correlation I J A D (band θ Y))
  rw [mul_assoc (∑ m ∈ Ioc M B, A m ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_trans (sum_le_sum (s:=J) fun a ha => sum_le_sum (s:=J) fun b hb =>
    mul_le_mul_of_nonneg_left (hu a ha b hb)
      (show 0 ≤ |D a| * |D b| from mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [sum_abs_mul_ite_eq_diagonal_add_offDiagonal]
  have hd := sum_offDiagonal_distanceKernel_le N J D (kernel θ M) hJ
    (fun d _ => kernel_nonneg θ M d)
  exact (add_le_add le_rfl hd).trans_eq (by ring)

end
end WalkFourier

end

section

namespace WalkFourier
open Finset OMA.Mo485166 Local878.TrackB
noncomputable section

theorem kernel_sq {r : ℚ} {θ : ℝ} (hθ : |θ-r| ≤ 1/(r.den:ℝ)^2) (M N : ℕ) :
    (∑ d ∈ Ioc 0 N, kernel θ M d)^2 ≤
      (N:ℝ) * ((2*N/(r.den:ℝ)+1) *
        (2*(2*(M:ℝ)) * (2*M + (2*(r.den:ℝ))*(harmonic (2*r.den):ℝ)))) := by
  have hc := sum_reciprocalCap_sq_range r θ hθ N (by positivity : 0 ≤ 2*(M:ℝ))
  push_cast at hc
  have hsub : Ioc 0 N ⊆ range (N+1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hd).2)
  calc
    _ ≤ (↑(Ioc 0 N).card : ℝ) * ∑ d ∈ Ioc 0 N, (kernel θ M d)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (Ioc 0 N) (fun _ => (1:ℝ)) (kernel θ M)
    _ ≤ _ := by
      simp only [Nat.card_Ioc,Nat.sub_zero]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hc

theorem bound_kernel_aux (M N X q H L S : ℝ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hx : 0 ≤ X) (hq : 0 < q) (hl : 1000 ≤ L) (hh : 0 ≤ H) (hh' : H ≤ 4*L)
    (hmn : M*N ≤ X) (hm' : M*L^60 ≤ 2*X) (hn' : N*L^60 ≤ 2*X)
    (hq1 : L^60 ≤ q) (hq2 : q*L^60 ≤ X)
    (hs : S^2 ≤ N*((2*N/q+1)*(2*(2*M)*(2*M+2*q*H)))) :
    S ≤ X/L^28 := by
  have hlp : 0 < L := by linarith
  have hu : N*((2*N/q+1)*(2*(2*M)*(2*M+2*q*H))) =
      8*(M*N)*(2*(M*N/q) + M + 2*N*H + q*H) := by field_simp; ring
  have hm1 : M*N/q * L^60 ≤ X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    exact (mul_le_mul_of_nonneg_right hmn (by positivity : 0 ≤ L^60)).trans
      (mul_le_mul_of_nonneg_left hq1 hx)
  have hb : (2*(M*N/q) + M + 2*N*H + q*H)*L^60 ≤ 24*X*L := by
    have h1 := mul_le_mul_of_nonneg_right hn' hh
    have h2 := mul_le_mul_of_nonneg_right hq2 hh
    have h3 := mul_le_mul_of_nonneg_left hh' hx
    have h4 := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) hx
    linarith only [h1,h2,h3,h4,hm1,hm']
  have hk : S^2 * L^60 ≤ 192*X^2*L := by
    apply le_trans (mul_le_mul_of_nonneg_right (hs.trans_eq hu) (by positivity))
    rw [mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hmn (by norm_num : (0:ℝ) ≤ 8))
      hb (by positivity) (by positivity)).trans_eq (by ring)
  have hsm : 192*L ≤ L^4 := by
    have h3 : 192 ≤ L^3 := le_trans (by norm_num : (192:ℝ) ≤ 1000^3)
      (pow_le_pow_left₀ (by norm_num) hl 3)
    exact (mul_le_mul_of_nonneg_right h3 hlp.le).trans_eq (by ring)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hx
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^4)
  calc
    _ = S^2 * L^60 := by ring
    _ ≤ _ := hk
    _ ≤ X^2 * L^4 := by linarith only [mul_le_mul_of_nonneg_left hsm (sq_nonneg X)]

theorem log_twice {X d : ℕ} (hd : d ≤ X) (hX : 3 ≤ X) (hl : 1 ≤ Real.log X) :
    1 + Real.log (2*(d:ℝ)+1) ≤ 4*Real.log X := by
  have hx : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hd' : (d:ℝ) ≤ X := by exact_mod_cast hd
  have hb : 2*(d:ℝ)+1 ≤ (X:ℝ)^2 := by nlinarith
  have ht := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at ht
  norm_num at ht
  linarith

theorem box_aux {M N X L T Z : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N) (hx : 0 ≤ X)
    (hl : 1000 ≤ L) (hmn : M*N ≤ X) (hm' : M*L^60 ≤ 2*X)
    (ht : T ≤ X/L^28)
    (hz : Z^2 ≤ (M*(4*L)^2)*(2*N*(4*L)^3)*(M+2*T)) :
    Z ≤ X/L^9 := by
  have hlp : 0 < L := by linarith
  have hb : (M+2*T)*L^28 ≤ 4*X := by
    have hm0 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 28 ≤ 60)) hm).trans hm'
    linarith only [hm0, (le_div_iff₀ (by positivity)).mp ht]
  have hu : Z^2 * L^28 ≤ 8192*X^2*L^5 := by
    apply le_trans (mul_le_mul_of_nonneg_right hz (by positivity))
    calc
      _ = 2048*L^5*(M*N)*((M+2*T)*L^28) := by ring
      _ ≤ 2048*L^5*(M*N)*(4*X) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 2048*L^5*X*(4*X) := by gcongr
      _ = _ := by ring
  have hv : 8192 ≤ L^5 := le_trans (by norm_num : (8192:ℝ) ≤ 1000^5)
    (pow_le_pow_left₀ (by norm_num) hl 5)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hx
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^10)
  calc
    _ = Z^2 * L^28 := by ring
    _ ≤ _ := hu
    _ ≤ X^2 * L^10 := by
      linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ X^2*L^5)]

theorem typeII {r : ℚ} {θ L : ℝ} {X U : ℕ}
    (hθ : |θ-r| ≤ 1/(r.den:ℝ)^2) (hl : 1000 ≤ L) (hlx : Real.log X ≤ L)
    (hx : 3 ≤ X) (hx' : 1 ≤ Real.log X) (hu : 1 ≤ U) (hu' : L^60 < (U:ℝ)+1)
    (hq : L^60 ≤ (r.den:ℝ)) (hq' : (r.den:ℝ)*L^60 ≤ X) :
    ‖weightedArithmeticSum (Ioc 0 X) (e θ) (vaughanTypeII U U)‖ ≤
      9 * Real.log (X:ℝ)^2 * ((X:ℝ)/L^9) := by
  have hlp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hup : (r.den:ℝ) ≤ X := le_trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)) hq'
  refine norm_weightedArithmeticSum_typeII_le_of_box_bound U U 0 X hu (by omega)
    (e θ) _ (by positivity) ?_
  intro i hi j hj
  let M : ℕ := 2^i
  let N : ℕ := 2^j
  let B := min (2^(i+1)) X
  let C := min (2^(j+1)) X
  let J := Ioc N C
  have hB : B ≤ 2*M := by unfold B M; rw [pow_succ', min_def]; split <;> omega
  have hC : C ≤ 2*N := by unfold C N; rw [pow_succ', min_def]; split <;> omega
  have hJ : J ⊆ Ioc N (2*N) := Ioc_subset_Ioc le_rfl hC
  let F := productBandTerm (lambdaGT U) (typeIICoeff U) 0 X (e θ)
  by_cases hz : ∀ m ∈ Ioc M B, ∀ n ∈ J, F m n = 0
  · change ‖∑ m ∈ Ioc M B, ∑ n ∈ J, F m n‖ ≤ _
    rw [sum_eq_zero fun m hm => sum_eq_zero (hz m hm), norm_zero]
    positivity
  push Not at hz
  obtain ⟨m,hm,n,hn,ht⟩ := hz
  obtain ⟨⟨_,hmn⟩,hum,hun⟩ := productBandTerm_typeII_ne_zero_properties U U 0 X m n (e θ) ht
  obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
  obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
  have hmX : M ≤ X := hm1.le.trans (hm2.trans (min_le_right _ _))
  have hnX : N ≤ X := hn1.le.trans (hn2.trans (min_le_right _ _))
  have hmn' : (M:ℝ)*N ≤ X := by exact_mod_cast (Nat.mul_le_mul hm1.le hn1.le).trans hmn
  have hmL : (M:ℝ)*L^60 ≤ 2*X := by
    have hv : L^60 ≤ (2:ℝ)*N := hu'.le.trans (by exact_mod_cast (by omega : U+1 ≤ 2*N))
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) M),hmn']
  have hnL : (N:ℝ)*L^60 ≤ 2*X := by
    have hv : L^60 ≤ (2:ℝ)*M := hu'.le.trans (by exact_mod_cast (by omega : U+1 ≤ 2*M))
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) N),hmn']
  have hlog (d : ℕ) (hd : d ≤ X) : 1 + Real.log (2*(d:ℝ)) ≤ 4*L := by
    by_cases hd0 : d = 0
    · simp [hd0]; linarith
    have ht' := Real.log_le_log (by positivity : 0 < 2*(d:ℝ)) (le_add_of_nonneg_right zero_le_one)
    linarith [log_twice hd hx hx']
  have hH : (harmonic (2*r.den):ℝ) ≤ 4*L := by
    apply le_trans (harmonic_le_one_add_log _)
    push_cast
    exact hlog _ (by exact_mod_cast hup)
  have hk := bound_kernel_aux M N X r.den (harmonic (2*r.den)) L _
    (by positivity) (by positivity) (by positivity) (by positivity) hl
    (by exact_mod_cast (harmonic_pos (by positivity : 2*r.den ≠ 0)).le) hH hmn' hmL hnL hq hq' (kernel_sq hθ M N)
  refine box_aux (Nat.cast_nonneg M) (Nat.cast_nonneg N) (Nat.cast_nonneg X) hl hmn' hmL hk ?_
  apply (box (lambdaGT U) (typeIICoeff U) θ M B X N J hB hJ).trans
  have hk' : 0 ≤ ∑ d ∈ Ioc 0 N, kernel θ M d :=
    sum_nonneg fun _ _ => kernel_nonneg _ _ _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hml := log_twice hmX hx hx'
  have hm0 : 0 ≤ Real.log (2*(M:ℝ)+1) := Real.log_nonneg (by simp)
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · apply (sum_lambdaGT_sq_le_on_dyadic U M _ (Ioc_subset_Ioc le_rfl hB)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 (by linarith) _) (by positivity)
  · apply (sum_typeIICoeff_sq_le_on_dyadic U N J hJ).trans
    have hn0 : 0 ≤ Real.log (2*(N:ℝ)) := by
      rw [show 2*(N:ℝ) = ((2*N:ℕ):ℝ) by push_cast; rfl]
      exact Real.log_natCast_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hlog N hnX) _) (by positivity)

end
end WalkFourier

end

section

namespace WalkFourier
open Finset OMA.Mo485166 Local878.TrackB
noncomputable section

theorem weighted_exp (θ : ℝ) (v : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hs : ∀ t : ℕ, ‖∑ n ∈ range t, e θ n‖ ≤ E) :
    ‖∑ n ∈ Ioc 0 v, (Real.log (n:ℝ):ℂ) * e θ n‖ ≤ 2 * Real.log v * E := by
  by_cases hv : v = 0
  · simp [hv]
  let g := fun i : ℕ => (Real.log (i:ℝ):ℂ)
  let T := fun k => ∑ n ∈ range k, e θ n
  have hp : 0 < v := Nat.pos_of_ne_zero hv
  have hb := sum_Ioc_by_parts g (e θ) hp
  simp only [smul_eq_mul, Nat.zero_add, show g 1 = 0 by simp [g], zero_mul, sub_zero] at hb
  change ‖∑ i ∈ Ioc 0 v, g i * e θ i‖ ≤ _
  rw [hb]
  apply le_trans (norm_sub_le _ _)
  have hn : ‖g v * T (v+1)‖ ≤ Real.log v * E := by
    rw [norm_mul,show ‖g v‖ = Real.log v by
      simp only [g,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg v)]]
    exact mul_le_mul_of_nonneg_left (hs _) (Real.log_natCast_nonneg v)
  have ht : ‖∑ i ∈ Ioc 0 (v-1), (g (i+1)-g i)*T (i+1)‖ ≤ Real.log v * E := by
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ i ∈ Ioc 0 (v-1), (Real.log ((i+1:ℕ):ℝ) - Real.log (i:ℝ))*E := by
        refine sum_le_sum fun i hi => ?_
        have hi' := (mem_Ioc.mp hi).1
        have hle : Real.log (i:ℝ) ≤ Real.log ((i+1:ℕ):ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ i)
        unfold g
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact mul_le_mul_of_nonneg_left (hs _) (sub_nonneg.mpr hle)
      _ = _ := by
        rw [← sum_mul]
        congr 1
        have ht := sum_range_sub (fun i : ℕ => Real.log (i:ℝ)) v
        rw [show range v = insert 0 (Ioc 0 (v-1)) by ext i; simp; omega,
          sum_insert (by simp)] at ht
        simpa using ht
  exact (add_le_add hn ht).trans_eq (by ring)

theorem multiple_range {r : ℚ} {θ : ℝ} (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    {d : ℕ} (hd : 0 < d) (hq : 2*d ≤ r.den) (v : ℕ) :
    ‖∑ n ∈ range v, e (θ*d) n‖ ≤ 2*(r.den:ℝ) := by
  refine (geom _ v _ le_rfl).trans ?_
  have hp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hl : 1 / (2 * (r.den : ℝ)) ≤ ‖((θ*d:ℝ) : UnitAddCircle)‖ := by
    rw [UnitAddCircle.norm_eq]
    simpa using near_rational_mul_spacing hθ (d:=(d:ℤ)) (by omega) (by omega)
      (round (θ*d))
  have hn : 0 < ‖((θ*d:ℝ) : UnitAddCircle)‖ := lt_of_lt_of_le (by positivity) hl
  rw [reciprocalCap, if_neg hn.ne']
  apply le_trans (min_le_right _ _)
  exact (div_le_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl)

theorem typeI_gen (a b : ArithmeticFunction ℝ) (θ : ℝ) (X U : ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha0 : ∀ d, U < d → a d = 0) (ha : ∀ d ≤ X, |a d| ≤ A)
    (hb : ∀ d, 0 < d → d ≤ U → d ≤ X →
      ‖∑ n ∈ Ioc 0 (X/d), (b n:ℂ) * e (θ*d) n‖ ≤ B) :
    ‖weightedArithmeticSum (Ioc 0 X) (e θ) (a*b)‖ ≤ U * (A*B) := by
  rw [weightedArithmeticSum_convolution_Ioc]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, if d ≤ U then A*B else 0 := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hd
      simp_rw [mul_assoc,e_mul,← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      split
      · rename_i hu
        exact mul_le_mul (ha d hd2) (hb d hd1 hu hd2) (norm_nonneg _) hA
      · rename_i hu
        simp [ha0 d (lt_of_not_ge hu)]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hsub : (Ioc 0 X).filter (· ≤ U) ⊆ Ioc 0 U :=
        fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
      have hh := card_le_card hsub
      rw [Nat.card_Ioc,Nat.sub_zero] at hh
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem log_le_X {d X : ℕ} (hd : d ≤ X) : Real.log d ≤ Real.log X := by
  by_cases h : d = 0
  · simpa [h] using Real.log_natCast_nonneg X
  exact Real.log_le_log (by positivity) (by exact_mod_cast hd)

theorem typeILog {r : ℚ} {θ : ℝ} (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    (X U : ℕ) (hq : 2*U ≤ r.den) :
    ‖weightedArithmeticSum (Ioc 0 X) (e θ) (vaughanTypeILog U)‖ ≤
      U * (1 * (2 * Real.log X * (2*(r.den:ℝ)))) := by
  have hlog := Real.log_natCast_nonneg X
  refine typeI_gen (muLE U) ArithmeticFunction.log θ X U 1 _ (by norm_num) (by positivity)
    (fun d hd => by simp [muLE_apply,not_le.mpr hd]) (fun d _ => abs_muLE_le_one U d) ?_
  intro d hd hu _
  simp_rw [ArithmeticFunction.log_apply]
  apply (weighted_exp _ _ _ (by positivity : (0:ℝ) ≤ 2*r.den)
    (multiple_range hθ hd (by omega))).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_le_X (Nat.div_le_self X d))
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)

theorem typeILambda {r : ℚ} {θ : ℝ} (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    (X U : ℕ) (hq : 2*(U*U) ≤ r.den) :
    ‖weightedArithmeticSum (Ioc 0 X) (e θ) (vaughanTypeILambda U U)‖ ≤
      ((U*U:ℕ):ℝ) * (Real.log X * (2*(r.den:ℝ))) := by
  rw [vaughanTypeILambda_eq]
  refine typeI_gen (typeICoeff U U) _ θ X (U*U) (Real.log X) _ (Real.log_natCast_nonneg X)
    (by positivity) (typeICoeff_eq_zero_of_mul_lt U U)
    (fun d hd => (abs_typeICoeff_le_log U U d).trans (log_le_X hd)) ?_
  intro d hd hu _
  apply le_trans _ (small_multiple hθ hd (by omega) (X/d))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn0 := (mem_Ioc.mp hn).1.ne'
  simp [ArithmeticFunction.zeta_apply_ne hn0]

theorem shortLambda (X U : ℕ) (θ : ℝ) :
    ‖weightedArithmeticSum (Ioc 0 X) (e θ) (lambdaLE U)‖ ≤ U * Real.log X := by
  unfold weightedArithmeticSum
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, if d ≤ U then Real.log X else 0 := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (lambdaLE_nonneg U d),lambdaLE_apply]
      split
      · exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_X (mem_Ioc.mp hd).2)
      · exact le_rfl
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hsub : (Ioc 0 X).filter (· ≤ U) ⊆ Ioc 0 U :=
        fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
      have hh := card_le_card hsub
      rw [Nat.card_Ioc,Nat.sub_zero] at hh
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Real.log_natCast_nonneg _)

end
end WalkFourier

end

section

namespace WalkFourier
open Finset Local878.TrackB
noncomputable section

theorem minor {r : ℚ} {θ L : ℝ} {X : ℕ}
    (hθ : |θ-r| ≤ 1/(r.den:ℝ)^2) (hl : 1000 ≤ L) (hlx : Real.log X ≤ L)
    (hx : 3 ≤ X) (hx' : 1 ≤ Real.log X)
    (hq : L^180 ≤ (r.den:ℝ)) (hq' : (r.den:ℝ)*L^180 ≤ X) :
    ‖∑ n ∈ Ioc 0 X, (ArithmeticFunction.vonMangoldt n:ℂ)*e θ n‖ ≤ 16*X/L^7 := by
  let U := ⌊L^60⌋₊
  have hp : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  have hu : 1 ≤ U := Nat.le_floor (by simpa using one_le_pow₀ (n:=60) hl1)
  have hu1 : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hu2 : (U:ℝ) ≤ L^60 := Nat.floor_le (by positivity)
  have hu3 : (U:ℝ)*U ≤ L^120 := by
    simpa only [← pow_add] using mul_self_le_mul_self (Nat.cast_nonneg (α:=ℝ) U) hu2
  have hqu : 2*(U*U) ≤ r.den := by
    have hb : 2*((U:ℝ)*U) ≤ r.den := by
      calc
        _ ≤ L*(L^120) := mul_le_mul (by linarith) hu3 (by positivity) hp.le
        _ ≤ L^180 := by rw [← pow_succ']; exact pow_le_pow_right₀ hl1 (by decide)
        _ ≤ _ := hq
    exact_mod_cast hb
  have hqu' : 2*U ≤ r.den := (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left U hu)).trans hqu
  have hpow := pow_le_pow_right₀ hl1 (by decide : 60 ≤ 180)
  have hqv : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hh : (U:ℝ)*U*L*r.den ≤ (X:ℝ)/L^7 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hq'
    calc
      _ = (r.den:ℝ)*((U:ℝ)*U*L^8) := by ring
      _ ≤ (r.den:ℝ)*(L^120*L^8) := by gcongr
      _ ≤ _ := by rw [← pow_add]; gcongr; norm_num
  have hs : (U:ℝ) * Real.log X ≤ (X:ℝ)/L^7 := by
    apply le_trans _ hh
    calc
      _ ≤ (U:ℝ)*U*L := mul_le_mul (le_mul_of_one_le_right (by positivity) hu1) hlx
        (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hqv
  have hlog : (U:ℝ)*Real.log X*r.den ≤ (X:ℝ)/L^7 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (le_mul_of_one_le_right (Nat.cast_nonneg U) hu1) hlx
      (Real.log_natCast_nonneg X) (by positivity)) (by positivity)) hh
  have ha : (U:ℝ)*U*Real.log X*r.den ≤ (X:ℝ)/L^7 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlx (by positivity)) (by positivity)) hh
  have hb : Real.log X ^ 2 * ((X:ℝ)/L^9) ≤ X/L^7 := by
    calc
      _ ≤ L^2 * ((X:ℝ)/L^9) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlx 2) (by positivity)
      _ = _ := by field_simp
  have ha1 := typeILog hθ X U hqu'
  have ha2 := typeILambda hθ X U hqu
  push_cast at ha2
  have ha3 := typeII (U:=U) hθ hl hlx hx hx' hu (Nat.lt_floor_add_one _)
    (hpow.trans hq) ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg r.den)).trans hq')
  change ‖weightedArithmeticSum (Ioc 0 X) (e θ) ArithmeticFunction.vonMangoldt‖ ≤ _
  rw [vaughan_weighted_sum U U]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add (norm_sub_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
  rw [mul_div_assoc]
  linarith only [ha1,ha2,ha3,ha,hb,hs,hlog,shortLambda X U θ]

end
end WalkFourier

end

section

-- Reduced residue and prefix sum lemmas from the Council proof of MO 485166.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/172215
namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The additive character summed over the reduced residues modulo `q`. -/
noncomputable def reducedResidueSum (q : ℕ) [NeZero q] (n : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (Nat.Coprime · q), ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))

private theorem sum_moebius_divisors_indicator (n : ℕ) :
    (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
  rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]

private theorem sum_dvd_mul_range {α : Type*} [AddCommMonoid α]
    (d r : ℕ) (hd : 0 < d) (f : ℕ → α) :
    (∑ a ∈ (range (d * r)).filter (d ∣ ·), f a) =
      ∑ b ∈ range r, f (d * b) := by
  symm
  refine sum_bij (fun b _ ↦ d * b) ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hd),
      dvd_mul_right d b⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro a ha
    obtain ⟨k, rfl⟩ := (mem_filter.mp ha).2
    exact ⟨k, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp (mem_filter.mp ha).1)), rfl⟩
  · simp

private theorem sum_stdAddChar_multiples (d r : ℕ) [NeZero (d * r)] (n : ℕ) :
    (∑ a ∈ (range (d * r)).filter (d ∣ ·), ZMod.stdAddChar ((a : ZMod (d * r)) * (n : ZMod (d * r)))) =
      if r ∣ n then (r : ℂ) else 0 := by
  have hd : 0 < d := by
    have h := NeZero.ne (d * r)
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at h
  rw [sum_dvd_mul_range d r hd]
  let z := ZMod.stdAddChar ((d : ZMod (d * r)) * (n : ZMod (d * r)))
  have hzpow (b : ℕ) : ZMod.stdAddChar (((d * b : ℕ) : ZMod (d * r)) * (n : ZMod (d * r))) = z ^ b := by
    dsimp [z]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    ring
  simp_rw [hzpow]
  have hzr : z ^ r = 1 := by
    rw [← hzpow]
    simp
  have hzne : z = 1 ↔ r ∣ n := by
    have hcast : (d : ZMod (d * r)) * (n : ZMod (d * r)) = 0 ↔ r ∣ n := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact Nat.mul_dvd_mul_iff_left hd
    rw [← hcast]
    change ZMod.stdAddChar (N := d * r) _ = 1 ↔ _
    rw [← (ZMod.stdAddChar (N := d * r)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.eq_iff
  by_cases h : r ∣ n
  · simp [h, hzne.mpr h]
  · rw [if_neg h, geom_sum_eq (h ∘ hzne.mp), hzr, sub_self, zero_div]

/-- The divisor formula for the sum of the additive character over reduced residues. -/
theorem reducedResidueSum_eq (q : ℕ) [NeZero q] (n : ℕ) :
    reducedResidueSum q n =
      ∑ d ∈ q.divisors, if (q / d) ∣ n then (μ d : ℂ) * (q / d : ℕ) else 0 := by
  classical
  have hq := NeZero.ne q
  have hfilter (a : ℕ) :
      (if a.Coprime q then (1 : ℂ) else 0) =
        ∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) else 0 := by
    rw [← sum_filter]
    have heq : q.divisors.filter (· ∣ a) = (a.gcd q).divisors := by
      ext d
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, (Nat.gcd_ne_zero_right hq), hq,
        and_comm]
    rw [heq, ← Int.cast_sum, sum_moebius_divisors_indicator]
    simp only [Nat.coprime_iff_gcd_eq_one]
    split_ifs <;> simp
  have hexpand : reducedResidueSum q n =
      ∑ a ∈ range q, (if a.Coprime q then (1 : ℂ) else 0) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) := by
    unfold reducedResidueSum
    rw [sum_filter]
    exact sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  rw [hexpand]
  simp_rw [hfilter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have hweight (a : ℕ) :
      (if d ∣ a then (μ d : ℂ) else 0) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) =
        (μ d : ℂ) * (if d ∣ a then ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) else 0) := by
    split_ifs <;> simp
  simp_rw [hweight, ← mul_sum, ← sum_filter]
  have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hs : (∑ a ∈ (range q).filter (d ∣ ·), ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) =
      if (q / d) ∣ n then ((q / d : ℕ) : ℂ) else 0 := by
    generalize hr : q / d = r at heq ⊢
    subst q
    exact sum_stdAddChar_multiples d r n
  rw [hs, mul_ite, mul_zero]

/-- The standard additive character on reduced residues sums to the Möbius function. -/
theorem reducedResidueSum_one (q : ℕ) [NeZero q] :
    reducedResidueSum q 1 = (μ q : ℂ) := by
  rw [reducedResidueSum_eq, sum_eq_single_of_mem q (Nat.mem_divisors_self q (NeZero.ne q))]
  · simp [Nat.div_self (NeZero.pos q)]
  · intro d hd hne
    have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hnd : ¬ q / d ∣ 1 := by
      intro hdvd
      rw [Nat.dvd_one.mp hdvd, mul_one] at h
      exact hne h
    rw [if_neg hnd]

theorem reducedResidueSum_coprime (q a : ℕ) [NeZero q] (ha : a.Coprime q) :
    reducedResidueSum q a = (μ q : ℂ) := by
  rw [reducedResidueSum_eq, sum_eq_single_of_mem q (Nat.mem_divisors_self q (NeZero.ne q))]
  · simp [Nat.div_self (NeZero.pos q)]
  · intro d hd hne
    have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hnd : ¬ q / d ∣ a := by
      intro hdvd
      have hqDvd : q / d ∣ q := ⟨d, h.symm.trans (mul_comm _ _)⟩
      have hone : q / d ∣ 1 := by simpa [ha.gcd_eq_one] using Nat.dvd_gcd hdvd hqDvd
      rw [Nat.dvd_one.mp hone, mul_one] at h
      exact hne h
    rw [if_neg hnd]

open scoped ArithmeticFunction
open OAI.LargePrimeGaps
/-- The prime sum at a rational center is approximated by the Ramanujan coefficient. -/
theorem primeRationalPrefixError_bound (Y q a : ℕ) [NeZero q]
    (ha : a.Coprime q) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ c < q, c.Coprime q →
      |residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤ E) :
    ‖(∑ n ∈ Ioc 0 Y, (Λ n : ℂ) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) -
        ((Y : ℂ) / (q.totient : ℂ)) * (μ q : ℂ)‖ ≤
      (q : ℝ) * E + (Nat.log 2 Y : ℝ) * Real.log q := by
  classical
  let S := Ioc 0 Y
  let U := (range q).filter (Nat.Coprime · q)
  let f (n : ℕ) := ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))
  let w (n : ℕ) := (Λ n : ℂ) * f n
  have hf (n : ℕ) : ‖f n‖ = 1 := by simp [f, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hcop (n : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime n q, ZMod.natCast_mod]
  have hmaps : Set.MapsTo (· % q) (↑(S.filter (Nat.Coprime · q)) : Set ℕ) (↑U : Set ℕ) := by
    intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (NeZero.pos q)),
      (hcop n).mpr (mem_filter.mp hn).2⟩
  have hphase (n : ℕ) : f (n % q) = f n := by simp [f, ZMod.natCast_mod]
  have hsum :
      (∑ n ∈ S.filter (Nat.Coprime · q), w n) =
        ∑ c ∈ U, ((residuePrefix Λ Y q c : ℝ) : ℂ) * f c := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun c hc ↦ ?_
    have hc' := (mem_filter.mp hc).2
    have hset : (S.filter (Nat.Coprime · q)).filter (fun n ↦ n % q = c) =
        S.filter (fun n ↦ n % q = c) := by
      ext n
      simp only [mem_filter]
      exact ⟨fun ⟨⟨hn, _⟩, h⟩ ↦ ⟨hn, h⟩,
        fun ⟨hn, h⟩ ↦ ⟨⟨hn, (hcop n).mp (h ▸ hc')⟩, h⟩⟩
    rw [hset]
    simp only [residuePrefix, residueSlice, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun n hn ↦ ?_
    simp only [w, ← hphase n, (mem_filter.mp hn).2]
  have hμ : ∑ c ∈ U, f c = (μ q : ℂ) := by
    simpa [U, f, reducedResidueSum, mul_comm] using reducedResidueSum_coprime q a ha
  have hbad :
      ‖∑ n ∈ S.filter (fun n ↦ ¬ n.Coprime q), w n‖ ≤
        (Nat.log 2 Y : ℝ) * Real.log q := by
    refine (norm_sum_le _ _).trans ?_
    simp only [w, norm_mul, hf, mul_one, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_noncoprime_sum_le Y (NeZero.pos q)
  change ‖(∑ n ∈ S, w n) - ((Y : ℂ) / (q.totient : ℂ)) * (μ q : ℂ)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not S (Nat.Coprime · q) w, hsum, ← hμ, mul_sum]
  have he :
      (∑ c ∈ U, ((residuePrefix Λ Y q c : ℝ) : ℂ) * f c) +
          (∑ n ∈ S.filter (fun n ↦ ¬n.Coprime q), w n) -
          (∑ c ∈ U, ((Y : ℂ) / (q.totient : ℂ)) * f c) =
        (∑ c ∈ U, (((residuePrefix Λ Y q c : ℝ) : ℂ) - (Y : ℂ) / (q.totient : ℂ)) * f c) +
          (∑ n ∈ S.filter (fun n ↦ ¬n.Coprime q), w n) := by
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hbad)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ U.card • E := by
      refine sum_le_card_nsmul _ _ _ fun c hc ↦ ?_
      have hcn := mem_filter.mp hc
      rw [norm_mul, hf, mul_one]
      have hec : (((residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)) : ℝ) : ℂ) =
          ((residuePrefix Λ Y q c : ℝ) : ℂ) - (Y : ℂ) / (q.totient : ℂ) := by push_cast; rfl
      rw [← hec, Complex.norm_real, Real.norm_eq_abs]
      exact hb c (mem_range.mp hcn.1) hcn.2
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (show U.card ≤ q from (card_filter_le ..).trans_eq (card_range q))) hE


end OMA.Mo485166

end

section

namespace WalkFourier
open Finset ArithmeticFunction OMA.Mo485166
open scoped ArithmeticFunction.Moebius
noncomputable section

-- Generalized from rational_mul_int_spacing in the MO 485166 proof.
theorem gap (r : ℚ) {d : ℕ} (hd : 0 < d) (hq : ¬ r.den ∣ d)
    (z : ℤ) : 1 / (r.den : ℝ) ≤ |(r : ℝ) * d - z| := by
  let u := r * (d : ℚ) - (z : ℚ)
  have hu : u ≠ 0 := by
    intro h
    have he : r * (d : ℚ) = (z : ℚ) := sub_eq_zero.mp h
    have hv : r = (z : ℚ) / ((d:ℤ) : ℚ) := by
      push_cast
      exact (eq_div_iff (by positivity)).mpr he
    have hdvd := Rat.den_dvd z (d:ℤ)
    rw [← Rat.intCast_div_eq_divInt, ← hv] at hdvd
    exact hq (by exact_mod_cast hdvd)
  have hden : u.den ≤ r.den := by
    dsimp [u]
    rw [Rat.sub_intCast_den]
    exact Nat.le_of_dvd r.den_pos (by simpa using Rat.mul_den_dvd r (d : ℚ))
  have hle : (u.den : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hden
  have hpos : 0 < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have hu' : 1 / (u.den:ℝ) ≤ |(u:ℝ)| := by
    have hn : u.num ≠ 0 := fun h ↦ hu (Rat.zero_of_num_zero h)
    have ha : (1 : ℝ) ≤ |(u.num : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [Rat.cast_def, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right ha hpos.le
  simpa [u] using (one_div_le_one_div_of_le hpos hle).trans hu'

theorem multiple_sum (θ : ℝ) (d X : ℕ) (hd : 0 < d) :
    (∑ n ∈ range (X+1), if d ∣ n then e θ n else 0) =
      ∑ n ∈ range (X/d+1), e (θ*d) n := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun n _ => d*n) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hn)))), dvd_mul_right _ _⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hn,hnd⟩ := mem_filter.mp hn
    refine ⟨n/d,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hn)))), Nat.mul_div_cancel' hnd⟩
  · intro n _; exact (e_mul θ d n).symm

theorem multiple_major (r : ℚ) (d t : ℕ) (hd : 0 < d) :
    ‖(∑ n ∈ range t, if d ∣ n then e r n else 0) -
      (if r.den ∣ d then (t:ℂ)/d else 0)‖ ≤ (r.den:ℝ) := by
  have hp : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  cases t with
  | zero => split <;> simp
  | succ X =>
    rw [multiple_sum _ d X hd]
    split
    · rename_i hdv
      obtain ⟨k,hk⟩ := hdv
      have hir : (r:ℝ)*d = ((r.num * k : ℤ):ℝ) := by
        rw [Rat.cast_def,hk]
        push_cast
        have hp' : (0:ℝ) < r.den := by linarith
        field_simp
      simp_rw [e_pow, hir, realPhase_intCast, one_pow, sum_const, card_range,
        nsmul_eq_mul,mul_one]
      apply le_trans _ hp
      have hdp : (0:ℝ) < d := by exact_mod_cast hd
      have hi : ((X/d:ℕ):ℝ)*d ≤ X := by exact_mod_cast Nat.div_mul_le_self X d
      have hj : (X:ℝ)+1 ≤ (((X/d:ℕ):ℝ)+1)*d := by
        exact_mod_cast (show X+1 ≤ (X/d+1)*d from
          (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
      have he : ((↑(X/d+1:ℕ) : ℂ) - (↑(X+1:ℕ):ℂ)/d) =
          (((((X/d:ℕ):ℝ)+1 - ((X:ℝ)+1)/d):ℝ):ℂ) := by push_cast; rfl
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> field_simp <;> linarith
    · rename_i hn
      rw [sub_zero]
      apply le_trans (geom _ _ _ le_rfl)
      have hg : 1/(r.den:ℝ) ≤ ‖(((r:ℝ)*d:ℝ) : UnitAddCircle)‖ := by
        rw [UnitAddCircle.norm_eq]
        exact gap r hd hn _
      have hv : 0 < ‖(((r:ℝ)*d:ℝ) : UnitAddCircle)‖ :=
        lt_of_lt_of_le (by positivity) hg
      rw [reciprocalCap, if_neg hv.ne']
      apply le_trans (min_le_right _ _)
      rw [div_le_iff₀ hv,mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hg


theorem collapse (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    (∑ d ∈ k.divisors, if q ∣ d then (μ (k/d) : ℂ) else 0) =
        if k=q then 1 else 0 := by
  rw [← sum_filter]
  by_cases hv : q ∣ k
  · have h : (∑ d ∈ k.divisors.filter (q ∣ ·), (μ (k/d) : ℂ)) =
        ∑ f ∈ (k/q).divisors, (μ f : ℂ) := by
      have hpos := Nat.div_pos (Nat.le_of_dvd hk hv) hq
      refine sum_bij (fun d _ => k/d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        obtain ⟨hd,hqd⟩ := mem_filter.mp hd
        have hdk := Nat.dvd_of_mem_divisors hd
        apply Nat.mem_divisors.mpr
        refine ⟨?_,hpos.ne'⟩
        apply (Nat.dvd_div_iff_mul_dvd hv).mpr
        rw [mul_comm]
        exact (mul_dvd_mul_left (k/d) hqd).trans (dvd_of_eq (Nat.div_mul_cancel hdk))
      · intro i hi j hj he
        have hi' := Nat.dvd_of_mem_divisors (mem_filter.mp hi).1
        have hj' := Nat.dvd_of_mem_divisors (mem_filter.mp hj).1
        exact (Nat.div_div_self hi' hk.ne').symm.trans
          ((congrArg (k / ·) he).trans (Nat.div_div_self hj' hk.ne'))
      · intro f hf
        have hfd := Nat.dvd_of_mem_divisors hf
        have hfk := hfd.trans (Nat.div_dvd_of_dvd hv)
        refine ⟨k/f, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hfk,hk.ne'⟩,
          (Nat.dvd_div_iff_mul_dvd hfk).mpr ?_⟩, Nat.div_div_self hfk hk.ne'⟩
        rw [mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hv).mp hfd
    have he : k/q = 1 ↔ k=q := by
      constructor
      · intro h1
        have ht := Nat.div_mul_cancel hv
        rwa [h1,one_mul,eq_comm] at ht
      · rintro rfl; exact Nat.div_self hq
    rw [h,← Int.cast_sum,← ArithmeticFunction.coe_zeta_mul_apply,
      ArithmeticFunction.coe_zeta_mul_moebius,ArithmeticFunction.one_apply]
    simp [he]
  · have hne : k ≠ q := by rintro rfl; exact hv dvd_rfl
    rw [if_neg hne]
    exact sum_eq_zero fun d hd => False.elim (hv
      ((mem_filter.mp hd).2.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)))

end
end WalkFourier

end

section

namespace WalkFourier
open Finset ArithmeticFunction OMA.Mo485166
open scoped ArithmeticFunction.Moebius
noncomputable section

def coeff (k : ℕ) : ℂ := (μ k:ℂ) / (k.totient:ℂ)
def ram (n k : ℕ) : ℝ := ∑ d ∈ k.divisors, if d ∣ n then (d:ℝ)*(μ (k/d):ℝ) else 0
def approx (Q n : ℕ) := ∑ k ∈ Icc 1 Q, (μ k:ℝ)/(k.totient:ℝ) * ram n k

theorem coeff_le (k : ℕ) (hk : 0 < k) : ‖coeff k‖ ≤ 1 := by
  have ht : (1:ℝ) ≤ k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by linarith),one_mul,
    Complex.norm_intCast]
  exact le_trans (by exact_mod_cast abs_moebius_le_one (n:=k) : |(μ k:ℝ)| ≤ 1) ht

theorem ram_eq (θ : ℝ) (k T : ℕ) :
    (∑ n ∈ range T, (ram n k:ℂ)*e θ n) =
    ∑ d ∈ k.divisors, ((d:ℂ)*(μ (k/d):ℂ))*
      ∑ n ∈ range T, if d ∣ n then e θ n else 0 := by
  unfold ram
  simp only [Complex.ofReal_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun n _ => ?_
  split <;> simp

theorem ram_error (θ : ℝ) (k T q : ℕ) (hq : 0 < q) (hk : 0 < k)
    (G : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ d, 0 < d → d ≤ k →
      ‖(∑ n ∈ range T, if d ∣ n then e θ n else 0) -
        (if q ∣ d then G/d else 0)‖ ≤ E) :
    ‖(∑ n ∈ range T, (ram n k:ℂ)*e θ n) - (if k=q then G else 0)‖ ≤
      (k:ℝ)^2 * E := by
  have he : (if k=q then G else 0) =
      (∑ d ∈ k.divisors, (if q ∣ d then (μ (k/d):ℂ) else 0)*G) := by
    rw [← sum_mul, collapse q k hq hk]
    split <;> simp
  rw [ram_eq, he, ← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _d ∈ k.divisors, (k:ℝ)*E := by
      refine sum_le_sum fun d hd => ?_
      have hd1 := Nat.pos_of_mem_divisors hd
      have hd2 := Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)
      have hu : (if q ∣ d then (μ (k/d):ℂ) else 0)*G =
          (d:ℂ)*(μ (k/d):ℂ)*(if q ∣ d then G/d else 0) := by
        have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd1.ne'
        split
        · field_simp
        · simp
      rw [hu,← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_intCast]
      apply mul_le_mul _ (hb d hd1 hd2) (norm_nonneg _) (by positivity)
      have hm : |(μ (k/d):ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=k/d)
      exact (mul_le_of_le_one_right (Nat.cast_nonneg d) hm).trans (by exact_mod_cast hd2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
      have hsub : k.divisors ⊆ Icc 1 k := fun d hd => mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)⟩
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show k.divisors.card ≤ k by simpa [Nat.card_Icc] using card_le_card hsub)

theorem approx_error (θ : ℝ) (Q T q : ℕ) (hq : 0 < q)
    (G : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ d, 0 < d → d ≤ Q →
      ‖(∑ n ∈ range T, if d ∣ n then e θ n else 0) -
        (if q ∣ d then G/d else 0)‖ ≤ E) :
    ‖(∑ n ∈ range T, (approx Q n:ℂ)*e θ n) - (if q ≤ Q then coeff q * G else 0)‖ ≤
      (Q:ℝ)^3 * E := by
  have hf : (∑ n ∈ range T, (approx Q n:ℂ)*e θ n) =
      ∑ k ∈ Icc 1 Q, coeff k * ∑ n ∈ range T, (ram n k:ℂ)*e θ n := by
    unfold approx coeff
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have he : (if q ≤ Q then coeff q * G else 0) =
      ∑ k ∈ Icc 1 Q, coeff k * (if k=q then G else 0) := by
    simp [mul_ite,mem_Icc,show 1 ≤ q from hq]
  rw [hf,he,← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _k ∈ Icc 1 Q, (Q:ℝ)^2*E := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      rw [← mul_sub,norm_mul]
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (coeff_le k hk1))
      apply le_trans (ram_error θ k T q hq hk1 G E hE (fun d hd hd' => hb d hd (hd'.trans hk2)))
      gcongr
    _ = _ := by simp [Nat.card_Icc]; ring

end
end WalkFourier

end

section

namespace WalkFourier
open OMA.Mo485166 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction
noncomputable section

def tr (T : ℕ) (θ : ℝ) (f : ℕ → ℂ) := ∑ n ∈ range T, f n * e θ n

theorem modulate (θ r : ℝ) (T : ℕ) (f : ℕ → ℂ) (c : ℂ) (E : ℝ)
    (hE : 0 ≤ E)
    (hb : ∀ t ≤ T, ‖tr t r f - (t:ℂ)*c‖ ≤ E) :
    ‖tr T θ f - c * (∑ n ∈ range T, e (θ-r) n)‖ ≤
      E * (1 + 2*Real.pi*|θ-r| * T) := by
  let g := fun n => f n * e r n - c
  have hd : ∀ t ≤ T, ‖∑ n ∈ range t, g n‖ ≤ E := by
    intro t ht
    simpa only [g,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,tr] using hb t ht
  have hm := norm_sum_modulated_le g (fun n => (n:ℝ))
    (fun _ _ h => Nat.cast_le.mpr h) (θ-r) E hE T hd
  rw [Nat.cast_zero,sub_zero] at hm
  have he (n : ℕ) : g n * realPhase ((θ-r)*n) = f n*e θ n - c*e (θ-r) n := by
    unfold g e
    rw [sub_mul, mul_assoc, ← realPhase_add,
      show r*(n:ℝ)+(θ-r)*n = θ*n by ring]
  simp_rw [he] at hm
  rw [sum_sub_distrib,← mul_sum] at hm
  exact hm

theorem split_range (f : ℕ → ℂ) (θ : ℝ) (X : ℕ) :
    tr (X+1) θ f = f 0 + ∑ n ∈ Ioc 0 X, f n * e θ n := by
  unfold tr
  rw [show range (X+1) = insert 0 (Ioc 0 X) by ext n; simp, sum_insert (by simp)]
  simp [e]

theorem rat_prefix (r : ℚ) (hr : 0 ≤ r.num) (X : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ c < r.den, Nat.Coprime c r.den →
      |OAI.LargePrimeGaps.residuePrefix Λ X r.den c - (X:ℝ)/(r.den.totient:ℝ)| ≤ E) :
    ‖tr (X+1) r (fun n => (Λ n:ℂ)) - ((X+1:ℕ):ℂ)*coeff r.den‖ ≤
      r.den*E + (Nat.log 2 X:ℝ)*Real.log r.den + 1 := by
  let q := r.den
  let a := r.num.natAbs
  let : NeZero q := ⟨r.den_pos.ne'⟩
  have he (n : ℕ) : e (r:ℝ) n = ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) := by
    have ha : (a:ℝ) = r.num := by
      unfold a
      rw [← Int.cast_natCast, show (r.num.natAbs:ℤ) = r.num by omega]
    have h := stdAddChar_intCast_eq_realPhase (m:=q) ((a:ℤ)*n)
    push_cast at h
    rw [h,e,Rat.cast_def, ha]
    unfold q
    congr 1
    ring
  have h := primeRationalPrefixError_bound X q a r.reduced E hE hb
  rw [split_range]
  simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_add,he]
  let S := ∑ n ∈ Ioc 0 X, (Λ n:ℂ) * ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))
  have hu : S - ((X+1:ℕ):ℂ)*coeff q =
      (S - ((X:ℂ)/(q.totient:ℂ))*(μ q:ℂ)) - coeff q := by
    unfold coeff; push_cast; ring
  refine le_trans (le_of_eq (congrArg norm hu)) ?_
  exact (norm_sub_le _ _).trans (add_le_add h (coeff_le q r.den_pos))

theorem model_minor {r : ℚ} {θ : ℝ} (hθ : |θ-r| ≤ 1/(r.den:ℝ)^2)
    (Q X : ℕ) (hq : 2*Q ≤ r.den) :
    ‖tr (X+1) θ (fun n => (approx Q n:ℂ))‖ ≤ (Q:ℝ)^3 * (2*r.den) := by
  have hu := approx_error θ Q (X+1) r.den r.den_pos 0 (2*r.den) (by positivity) (by
    intro d hd hdq
    rw [multiple_sum θ d X hd]
    simpa using multiple_range hθ hd (by omega : 2*d ≤ r.den) (X/d+1))
  simpa [tr] using hu

theorem model_major (r : ℚ) (θ : ℝ) (Q T : ℕ) :
    ‖tr T θ (fun n => (approx Q n:ℂ)) -
      (if r.den ≤ Q then coeff r.den else 0) * (∑ n ∈ range T, e (θ-r) n)‖ ≤
        ((Q:ℝ)^3*r.den) * (1 + 2*Real.pi*|θ-r| * T) := by
  apply modulate _ _ _ _ _ _ (by positivity)
  intro t _
  have hu := approx_error r Q t r.den r.den_pos t r.den (by positivity)
    (fun d hd _ => multiple_major r d t hd)
  simpa [tr,mul_ite,mul_comm (t:ℂ)] using hu

end
end WalkFourier

end

section

namespace WalkFourier
open Finset ArithmeticFunction OMA.Mo485166
open scoped ArithmeticFunction.Moebius ArithmeticFunction
noncomputable section

theorem coeff_small (q : ℕ) (D : ℝ) (hd : 0 < D) (hq : 2*D^2 ≤ (q:ℝ)) :
    ‖coeff q‖ ≤ 1/D := by
  by_cases hsf : Squarefree q
  · have hp : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by
      let w := fun p : ℕ => if p=2 then (2:ℝ) else 1
      have hw : (∏ p ∈ q.primeFactors, w p) ≤ 2 := by
        unfold w
        rw [prod_ite_eq']
        split <;> norm_num
      have he : (q:ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
      apply le_trans _ (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
      rw [WalkSeries.phi hsf,he, ← prod_pow, ← prod_mul_distrib]
      refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hpr => ?_
      have hp' := (Nat.prime_of_mem_primeFactors hpr).two_le
      unfold w
      split
      · subst p; norm_num
      · have h3 : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
        nlinarith
    have hφ : D ≤ q.totient := by nlinarith [Nat.cast_nonneg (α:=ℝ) q.totient]
    rw [coeff,norm_div,Complex.norm_natCast, Complex.norm_intCast]
    have hm : |(μ q:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=q)
    exact (div_le_div_of_nonneg_right hm (by linarith : (0:ℝ) ≤ q.totient)).trans (one_div_le_one_div_of_le hd hφ)
  · simp [coeff,moebius_eq_zero_of_not_squarefree hsf,hd.le]


theorem dirichlet {θ L : ℝ} {V : ℕ} (hθ : 0 ≤ θ) (hl : 1000 ≤ L)
    (hv : L^500 ≤ (V:ℝ)) :
    ∃ r : ℚ, 0 ≤ r.num ∧ |θ-r| ≤ 1/(r.den:ℝ)^2 ∧
      (r.den:ℝ)*L^180 ≤ V ∧
      1 + 2*Real.pi*|θ-r| * ((V+1:ℕ):ℝ) ≤ L^182 := by
  let D := ⌊(V:ℝ)/L^180⌋₊
  have hl1 : 1 ≤ L := by linarith
  have hlp : 0 < L := by linarith
  have hd : 1 ≤ D := by
    apply Nat.le_floor
    rw [Nat.cast_one,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ hl1 (by decide : 180 ≤ 500)).trans hv
  obtain ⟨r,ha,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hd
  have hq0 : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hq1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hqd : (r.den:ℝ) ≤ D := by exact_mod_cast hq
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hf : (D:ℝ) ≤ (V:ℝ)/L^180 := Nat.floor_le (by positivity)
  have hd' : (V:ℝ) < ((D:ℝ)+1)*L^180 := (div_lt_iff₀ (by positivity)).mp
    (Nat.lt_floor_add_one _)
  have hu := (le_div_iff₀ (by positivity)).mp ha
  have hrn : 0 ≤ r.num := by
    by_contra! hn
    have hn' : (r.num:ℝ) ≤ -1 := by exact_mod_cast (by omega : r.num ≤ -1)
    have hh : (1:ℝ) ≤ |θ-r| * r.den := by
      have hb := mul_le_mul_of_nonneg_right (le_abs_self (θ-(r:ℝ))) hq0.le
      rw [sub_mul, Rat.cast_def, div_mul_cancel₀ _ hq0.ne'] at hb
      rw [Rat.cast_def]
      linarith [mul_nonneg hθ hq0.le]
    linarith only [hu,hd1,mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (D:ℝ)+1)]
  refine ⟨r,hrn,ha.trans (one_div_le_one_div_of_le (by positivity) ?_),
    (le_div_iff₀ (by positivity)).mp (hqd.trans hf),?_⟩
  · rw [sq]; gcongr; linarith
  have hu' : |θ-r| * ((D:ℝ)+1) ≤ 1 := by
    rw [← mul_assoc] at hu
    exact (le_mul_of_one_le_right (by positivity) hq1).trans hu
  have hv' : (1:ℝ) ≤ V := (one_le_pow₀ hl1).trans hv
  have hh : |θ-r| * ((V+1:ℕ):ℝ) ≤ 2*L^180 := by
    push_cast
    have hb : (V:ℝ)+1 ≤ 2*(((D:ℝ)+1)*L^180) := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ L^180)]
  rw [mul_assoc (2*Real.pi)]
  have hb := mul_le_mul (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8)
    hh (by positivity) (by norm_num)
  have hh' : 17 ≤ L^2 := by nlinarith
  have ht : L^182 = L^180 * L^2 := by rw [← pow_add]
  rw [ht]
  linarith only [hb,one_le_pow₀ (n:=180) hl1,mul_le_mul_of_nonneg_left hh'
    (by positivity : 0 ≤ L^180)]

end
end WalkFourier

end

section

namespace WalkFourier
open Finset ArithmeticFunction OMA.Mo485166 OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius ArithmeticFunction
noncomputable section

theorem ap_small {L E : ℝ} {V q Y : ℕ} (hl : 1000 ≤ L)
    (hl' : Real.log V ≤ L) (hv : L^500 ≤ (V:ℝ)) (he : E ≤ L)
    (hq : (q:ℝ) ≤ L^180) (hy : Y ≤ V) :
    q * (E*V/L^450) + (Nat.log 2 Y:ℝ)*Real.log q + 1 ≤ (V:ℝ)/L^200 := by
  have hl1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hV : (1:ℝ) ≤ V := (one_le_pow₀ hl1).trans hv
  have hV' : V ≠ 0 := by exact_mod_cast (ne_of_gt (by linarith : (0:ℝ) < V))
  have hh : (q:ℝ) ≤ V := hq.trans ((pow_le_pow_right₀ hl1 (by decide : 180 ≤ 500)).trans hv)
  have hqV : q ≤ V := by exact_mod_cast hh
  have hlog : (Nat.log 2 Y:ℝ) ≤ 2*L := by
    have h : (Nat.log 2 Y:ℝ) ≤ Nat.log 2 V := by exact_mod_cast Nat.log_mono_right hy
    apply le_trans h
    have hb : (Nat.log 2 V:ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]
      exact (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 hV')).trans hl'
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 V)]
  have h0 := mul_le_mul hlog ((log_le_X hqV).trans hl')
    (Real.log_natCast_nonneg _) (by positivity)
  have h1 : (q:ℝ)*(E*V/L^450) ≤ (V:ℝ)/L^201 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ L^180*(L*V)*L^201 := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
          (Nat.cast_nonneg (α:=ℝ) V)) (Nat.cast_nonneg (α:=ℝ) q)
        exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hq
          (by positivity))) (by positivity)
      _ = (V:ℝ)*L^382 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (by positivity)
  have h2 : 2*L*L+1 ≤ (V:ℝ)/L^201 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ L^3 * L^201 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg L)]
      _ ≤ _ := by rw [← pow_add]; exact (pow_le_pow_right₀ hl1 (by decide : 3+201 ≤ 500)).trans hv
  have h3 : 2*((V:ℝ)/L^201) ≤ V/L^200 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh' := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ L)
      (by positivity : 0 ≤ (V:ℝ)*L^200)
    exact le_trans (le_of_eq (by ring : 2*(V:ℝ)*L^200 = 2*(V*L^200))) (hh'.trans_eq (by ring))
  linarith only [h1,h0,h2,h3]

theorem main_err {θ L E : ℝ} {V Q : ℕ} (hl : 1000 ≤ L)
    (hl' : Real.log V ≤ L) (hv : L^500 ≤ (V:ℝ)) (he : E ≤ L) (he0 : 0 < E)
    (hQ : (Q:ℝ) ≤ L^40) (hQ' : L^30 ≤ (Q:ℝ)) (hθ : 0 ≤ θ)
    (hx : 3 ≤ V) (hx' : 1 ≤ Real.log V)
    (hAP : ∀ Y ≤ V, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ L^180 → ∀ c < q, c.Coprime q →
        |residuePrefix Λ Y q c - (Y:ℝ)/(q.totient:ℝ)| ≤ E * V / L^450) :
    ‖tr (V+1) θ (fun n => (approx Q n:ℂ)) - tr (V+1) θ (fun n => (Λ n:ℂ))‖ ≤
      20*((V:ℝ)/L^7) := by
  have hl1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hV : (1:ℝ) ≤ V := (one_le_pow₀ hl1).trans hv
  have hpos : 0 ≤ (V:ℝ)/L^7 := by positivity
  obtain ⟨r,hr,ha,hd,hb⟩ := dirichlet hθ hl hv
  by_cases hq : (r.den:ℝ) ≤ L^180
  · let G := ∑ n ∈ range (V+1), e (θ-r) n
    let c := if r.den ≤ Q then coeff r.den else 0
    have hu : ‖tr (V+1) θ (fun n => (Λ n:ℂ)) - coeff r.den * G‖ ≤ V/L^7 := by
      apply le_trans (modulate θ r (V+1) _ _ ((V:ℝ)/L^200) (by positivity) (by
        intro t ht
        cases t with
        | zero => simp [tr]; positivity
        | succ Y =>
          have hy : Y ≤ V := by omega
          exact (rat_prefix r hr Y (E*V/L^450) (by positivity) (hAP Y hy _ r.den_pos hq)).trans
            (ap_small hl hl' hv he hq hy)))
      apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (by positivity)
    have hw : ‖tr (V+1) θ (fun n => (approx Q n:ℂ)) - c * G‖ ≤ V/L^7 := by
      apply le_trans (model_major r θ Q (V+1))
      apply le_trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hQ 3)
        hq (by positivity) (by positivity)) hb (by positivity) (by positivity))
      rw [le_div_iff₀ (by positivity), ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact (pow_le_pow_right₀ hl1 (by decide : 40*3+180+182+7 ≤ 500)).trans hv
    have hc : ‖c*G - coeff r.den*G‖ ≤ V/L^7 := by
      unfold c
      split
      · simpa using hpos
      · rename_i hn
        have hq' : 2*(L^10)^2 ≤ (r.den:ℝ) := by
          calc
            _ ≤ L*(L^10)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
            _ ≤ L^30 := by rw [← pow_mul,← pow_succ']; exact pow_le_pow_right₀ hl1 (by decide)
            _ ≤ _ := hQ'.trans (by exact_mod_cast (lt_of_not_ge hn).le)
        have hg : ‖G‖ ≤ (V:ℝ)+1 := (norm_sum_le _ _).trans (by simp)
        rw [zero_mul,zero_sub,norm_neg,norm_mul]
        apply le_trans (mul_le_mul (coeff_small _ _ (by positivity) hq') hg
          (norm_nonneg _) (by positivity))
        rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
        have hv2 : (V:ℝ)+1 ≤ V*L^3 := by
          have h3 : 2 ≤ L^3 := le_trans (by norm_num : (2:ℝ) ≤ 1000^3)
            (pow_le_pow_left₀ (by norm_num) hl 3)
          linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) V)]
        exact (mul_le_mul_of_nonneg_right hv2 (by positivity : 0 ≤ L^7)).trans_eq (by ring)
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (c*G) _)
    rw [norm_sub_rev (c*G)]
    apply le_trans (add_le_add hw (norm_sub_le_norm_sub_add_norm_sub _ (coeff r.den*G) _))
    rw [norm_sub_rev (coeff r.den*G) (c*G)]
    linarith only [hpos,hu,hc]
  · have hq1 := lt_of_not_ge hq
    have hqu : 2*Q ≤ r.den := by
      have hu : 2*(Q:ℝ) ≤ (r.den:ℝ) := by
        apply le_trans _ hq1.le
        apply le_trans (mul_le_mul (by linarith : (2:ℝ) ≤ L) hQ (by positivity) hp.le)
        rw [← pow_succ']
        exact pow_le_pow_right₀ hl1 (by decide)
      exact_mod_cast hu
    have ha1 : ‖tr (V+1) θ (fun n => (approx Q n:ℂ))‖ ≤ 2*((V:ℝ)/L^7) := by
      apply le_trans (model_minor ha Q V hqu)
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc
        _ = 2*((r.den:ℝ)*((Q:ℝ)^3*L^7)) := by ring
        _ ≤ 2*((r.den:ℝ)*(L^180)) := by
          have hh : (Q:ℝ)^3*L^7 ≤ L^180 := by
            apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQ 3)
              (by positivity : 0 ≤ L^7))
            rw [← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ hl1 (by decide)
          gcongr
        _ ≤ _ := by gcongr
    have hmin := minor ha hl hl' hx hx' hq1.le hd
    apply le_trans (norm_sub_le _ _)
    rw [split_range (fun n => (Λ n:ℂ)), ArithmeticFunction.map_zero, Complex.ofReal_zero,zero_add]
    rw [mul_div_assoc] at hmin
    linarith only [hmin,ha1,hpos]

end
end WalkFourier

end

section

namespace WalkFourier
open Finset WalkDist ArithmeticFunction Filter OAI.LargePrimeGaps OMA.Mo485166
open scoped ArithmeticFunction
noncomputable section

theorem weight_err (V : ℕ) (θ : ℝ) :
    ‖tr (V+1) θ (fun n => (Λ n:ℂ)) - tr (V+1) θ (fun n => (wt n:ℂ))‖ ≤
      (V.sqrt:ℝ)*(Nat.log 2 V:ℝ)*Real.log V := by
  have hd := power_discard V (range (V+1)) (fun n hn =>
    Nat.le_of_lt_succ (mem_range.mp hn))
  unfold tr
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ hd
  rw [abs_sub_comm,← sum_sub_distrib]
  apply le_trans _ (le_abs_self _)
  refine sum_le_sum fun n hn => ?_
  have hle : wt n ≤ Λ n := by
    unfold wt
    split
    · rename_i hp; rw [vonMangoldt_apply_prime hp]
    · exact vonMangoldt_nonneg
  rw [← sub_mul,norm_mul,norm_e,mul_one,← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]

theorem largeX {X V Y Q : ℕ} {L : ℝ}
    (hV : V = 2*X) (hL : L = Real.log V)
    (hbig : 1000 ≤ Real.log X) (hg : L^500 ≤ (V:ℝ))
    (hQ : Q = ⌊(Real.log X)^40⌋₊)
    (hY : Y = ⌊(X:ℝ)/(Real.log X)^2⌋₊) :
    1000 ≤ L ∧ (Q:ℝ) ≤ L^40 ∧ L^30 ≤ (Q:ℝ) ∧
    20*((V:ℝ)/L^7) + (1/Real.log 2)*V/L^7 ≤ (Y:ℝ)/(100*L^2) := by
  have hxp : (0:ℝ) < X := by
    have hn : X ≠ 0 := by intro hz; norm_num [hz] at hbig
    positivity
  have hv : (V:ℝ) = 2*X := by rw [hV]; push_cast; rfl
  have he : L = Real.log 2 + Real.log X := by rw [hL,hv,Real.log_mul (by norm_num) hxp.ne']
  have hl : Real.log X ≤ L := by linarith [Real.log_two_gt_d9]
  have hl' := hbig.trans hl
  have hp : 0 < L := by linarith
  have ht : 1 ≤ L := by linarith
  have hx : 0 < Real.log X := by linarith
  have hq : (Q:ℝ) ≤ L^40 := by
    rw [hQ]
    exact (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ hx.le hl _)
  have hqr : L^30 ≤ (Q:ℝ) := by
    have h2 : L ≤ 2*Real.log X := by linarith [Real.log_two_lt_d9]
    have hv' : 2*L^30 ≤ (Real.log X)^40 := by
      calc
        _ ≤ 2*(2*Real.log X)^30 := by gcongr
        _ = 2^31*(Real.log X)^30 := by ring
        _ ≤ (Real.log X)^10*(Real.log X)^30 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans (by norm_num : (2:ℝ)^31 ≤ 1000^10) (pow_le_pow_left₀ (by norm_num) hbig 10)
        _ = _ := by rw [← pow_add]
    have ht' : (Real.log X)^40 < (Q:ℝ)+1 := by rw [hQ]; exact Nat.lt_floor_add_one _
    linarith only [ht',hv',one_le_pow₀ (n:=30) ht]
  refine ⟨hl',hq,hqr,?_⟩
  have hxy : (X:ℝ) ≤ 2*Y*L^2 := by
    have hu : (Real.log X)^2 ≤ (X:ℝ) := by
      have hh : 2*(Real.log X)^2 ≤ V := by
        calc
          _ ≤ L*L^2 := mul_le_mul (by linarith) (pow_le_pow_left₀ hx.le hl 2)
            (by positivity) hp.le
          _ ≤ _ := by rw [← pow_succ']; exact (pow_le_pow_right₀ ht (by decide : 3 ≤ 500)).trans hg
      linarith
    have hY1 : 1 ≤ Y := by
      rw [hY]
      apply Nat.le_floor
      rw [Nat.cast_one,le_div_iff₀ (by positivity),one_mul]
      exact hu
    have hy : (X:ℝ)/(Real.log X)^2 < (Y:ℝ)+1 := by rw [hY]; exact Nat.lt_floor_add_one _
    have hy' : (1:ℝ) ≤ Y := by exact_mod_cast hY1
    exact ((div_lt_iff₀ (by positivity)).mp hy).le.trans
      (mul_le_mul (by linarith) (pow_le_pow_left₀ hx.le hl _) (by positivity) (by positivity))
  have hc : 1/Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ 22*((V:ℝ)/L^7) := by
      rw [mul_div_assoc (1 / Real.log 2)]
      linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)/L^7)]
    _ ≤ 22*((4*Y*L^2)/L^7) := by
      gcongr
      linarith only [hxy,hv]
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 8800 ≤ L^3 := le_trans (by norm_num : (8800:ℝ) ≤ 1000^3)
        (pow_le_pow_left₀ (by norm_num) hl' 3)
      linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (Y:ℝ)*L^4)]

theorem finish : OMA.R_oeis_a128280_R2_H2_R1.H1 := by
  obtain ⟨E,hE,hu⟩ := eventually_uniform_residueError 450 180 (by decide) (by decide)
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hg : ∀ᶠ V : ℕ in atTop, (Real.log V)^500 ≤ (V:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        eventually_log_rpow_le_rpow ((500:ℕ):ℝ) (by norm_num : (0:ℝ) < 1))
  filter_upwards [hv.eventually hu, hv.eventually hg, hv.eventually (small_power 7),
    hv.eventually (hl.eventually (eventually_ge_atTop E)),
    hl.eventually (eventually_ge_atTop 1000),eventually_ge_atTop (3:ℕ)] with X hap hgX hs he hlX hx
  let V := 2*X
  let L := Real.log (V:ℝ)
  let Q := ⌊(Real.log (X:ℝ))^40⌋₊
  let Y := ⌊(X:ℝ)/(Real.log X)^2⌋₊
  obtain ⟨hL,hQ,hQ',hb⟩ := largeX (V:=V) (L:=L) (Q:=Q) (Y:=Y) rfl rfl hlX hgX rfl rfl
  dsimp only
  intro b
  let θ := (b.val:ℝ)/((V+1:ℕ):ℝ)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have ht := main_err hL le_rfl hgX he hE hQ hQ' hθ (by unfold V; omega)
    (le_trans (by norm_num : (1:ℝ) ≤ 1000) hL) hap
  have hf := weight_err V θ
  have hw := (norm_sub_le_norm_sub_add_norm_sub
    (tr (V+1) θ (fun n => (approx Q n:ℂ))) (tr (V+1) θ (fun n => (Λ n:ℂ)))
    (tr (V+1) θ (fun n => (wt n:ℂ)))).trans
    ((add_le_add ht (hf.trans hs)).trans hb)
  change ‖∑ n ∈ range (V+1), ((approx Q n - wt n:ℝ):ℂ) *
    ZMod.stdAddChar ((n:ZMod (V+1))*b)‖ ≤ (Y:ℝ)/(100*(Real.log (2*X))^2)
  have hph (n : ℕ) : ZMod.stdAddChar ((n:ZMod (V+1))*b) = e θ n := by
    have hz := stdAddChar_intCast_eq_realPhase (m:=V+1) ((n:ℤ)*b.val)
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    rw [hz,e]
    unfold θ
    congr 1
    push_cast
    ring
  simp only [hph,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  have heq : (2:ℝ)*X = (V:ℝ) := by unfold V; push_cast; rfl
  rw [heq]
  exact hw

end
end WalkFourier

end

theorem OMA.solution : type_of% @OMA.S_oeis_a128280.main :=
  OMA.R_oeis_a128280_R2.main PrimeWalk.supply
    (OMA.R_oeis_a128280_R2_H2_R1.main WalkFourier.finish PrimeWalk.positive)
