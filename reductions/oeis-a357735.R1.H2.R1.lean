import OMAReductions.R_oeis_a357735_R1
import Mathlib

/-!
# A357735 and gaps in the odd prime powers

H1 concerns only two adjacent values in the ordered set of odd prime
powers. Whenever the larger one is a term, the smaller one should also
occur, with no restriction on the relative times. H2, proved separately,
asserts that the prime terms are unbounded.

Unboundedness and the predecessor condition give all odd prime powers.
To cover an odd multiple of p, use an occurrence of a power of p large
enough that this multiple is already a strictly smaller candidate.
The elementary indexing and greediness lemmas are adapted from
@treybeathard-jpg, PR 261285.
-/

namespace OMA.R_oeis_a357735_R1_H2_R1
open OMA.S_oeis_a357735

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma terms_succ (k : ℕ) : terms (k + 1) = ((terms (k + 1)).headD 0) :: terms k := rfl

private lemma s_succ (k : ℕ) : (terms (k + 1)).sum = ((terms (k + 1)).headD 0) + (terms k).sum := rfl

private lemma gcd_gt_one_of_prime_dvd {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hy0 : 0 < y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hy0) (Nat.dvd_gcd hx hy))

private lemma lower (k : ℕ) : k + 3 ≤ (terms k).sum := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 < (terms k).sum := by omega
    let T := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ≠ (terms k).sum ∧ 1 < Nat.gcd m (terms k).sum}
    have hn : T.Nonempty := by
      refine ⟨(terms k).sum + (terms k).sum, by omega, fun hmem => ?_, by omega, ?_⟩
      · have hh : (terms k).sum + (terms k).sum ≤ (terms k).sum := List.le_sum_of_mem hmem
        omega
      · rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_self]
        omega
    have ht : ((terms (k+1)).headD 0) ∈ T := (isLeast_csInf hn).1
    have := ht.1
    rw [s_succ]
    omega

private lemma step (k : ℕ) :
    (0 < ((terms (k+1)).headD 0) ∧ ((terms (k+1)).headD 0) ∉ terms k ∧ ((terms (k+1)).headD 0) ≠ (terms k).sum ∧ 1 < Nat.gcd (((terms (k+1)).headD 0)) (terms k).sum) ∧
    ∀ y, 0 < y → y ∉ terms k → y ≠ (terms k).sum → 1 < Nat.gcd y (terms k).sum → ((terms (k+1)).headD 0) ≤ y := by
  let T := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ≠ (terms k).sum ∧ 1 < Nat.gcd m (terms k).sum}
  have := lower k
  have hn : T.Nonempty := by
    refine ⟨(terms k).sum + (terms k).sum, by omega, fun hmem => ?_, by omega, ?_⟩
    · have hh : (terms k).sum + (terms k).sum ≤ (terms k).sum := List.le_sum_of_mem hmem
      omega
    · rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_self]
      omega
  have ht : IsLeast T (((terms (k+1)).headD 0)) := isLeast_csInf hn
  exact ⟨ht.1,fun y hp hm hd hg => ht.2 ⟨hp,hm,hd,hg⟩⟩

private lemma mem_terms {k y : ℕ} :
    y ∈ terms k ↔ y = 1 ∨ ∃ i ≤ k, ((terms i).headD 0) = y := by
  induction k with
  | zero => simp [terms, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private lemma b_read (k d : ℕ) : (terms (k + d)).reverse.getD (k + 1) 0 = ((terms k).headD 0) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
    rw [show k + 2 - 1 - (k + 1) = 0 by omega]
    exact List.headD_eq_getD.symm
  | succ d ih =>
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp [terms_length]

private lemma a_add_two (k : ℕ) : a (k + 2) = ((terms k).headD 0) := by
  simpa [a, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using b_read k 2

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd (a n) → IsPrimePow (a n) →
    ∀ u : ℕ, IsGreatest {x : ℕ | Odd x ∧ IsPrimePow x ∧ x < a n} u →
      ∃ j : ℕ, 1 ≤ j ∧ a j = u

def H2 : Prop :=
  ∀ P : ℕ, ∃ n : ℕ, 1 ≤ n ∧ (a n).Prime ∧ P < a n

theorem main : H1 → H2 → OMA.R_oeis_a357735_R1.H2 := by
  intro h1 h2 m hm
  have all_powers {x : ℕ} (ho : Odd x) (hx : IsPrimePow x) :
      ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
    classical
    let T (v : ℕ) := x ≤ v ∧ Odd v ∧ IsPrimePow v ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = v
    obtain ⟨k,hk,hp,hgt⟩ := h2 (x+2)
    have he : ∃ v, T v := ⟨a k,by omega,hp.odd_of_ne_two (by omega),hp.isPrimePow,k,hk,rfl⟩
    let v := Nat.find he
    have hv : T v := Nat.find_spec he
    obtain ⟨hlo,hodd,hpow,n,hn,hv'⟩ := hv
    rcases Nat.eq_or_lt_of_le hlo with h|h
    · exact ⟨n,hn,hv'.trans h.symm⟩
    let U := (Finset.range v).filter (fun u => Odd u ∧ IsPrimePow u)
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,ho,hx⟩
    let u := U.max' ⟨x,hxU⟩
    have hu : u ∈ U := Finset.max'_mem U _
    obtain ⟨hl,huo,hup⟩ := Finset.mem_filter.mp hu
    have hu' := Finset.mem_range.mp hl
    have greatest : IsGreatest {w : ℕ | Odd w ∧ IsPrimePow w ∧ w < a n} u := by
      rw [hv']
      refine ⟨⟨huo,hup,hu'⟩,?_⟩
      rintro w ⟨hwo,hwp,hw⟩
      exact Finset.le_max' U w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw,hwo,hwp⟩)
    have hw := h1 n hn (hv' ▸ hodd) (hv' ▸ hpow) u greatest
    have huT : T u := ⟨Finset.le_max' U x hxU,huo,hup,hw⟩
    exact (hu'.not_ge (Nat.find_min' he huT)).elim
  by_cases he : m = 1
  · exact ⟨1,le_rfl,by simp [he,a,terms,List.reverse_cons]⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  have hpo : Odd p := hp.odd_of_ne_two (fun h => hm.not_two_dvd_nat (h ▸ hd))
  let e := (terms m).sum+1
  have hm0 := hm.pos
  have hlarge : (terms m).sum < p^e :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  have hbig := lower m
  obtain ⟨n,hn,han⟩ := all_powers (hpo.pow : Odd (p^e))
    (hp.isPrimePow.pow (by unfold e; omega))
  have hn2 : 2 ≤ n := by
    by_contra! h
    have hh : a 1 = 1 := by simp [a,terms,List.reverse_cons]
    rw [show n = 1 by omega,hh] at han
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn2
  rw [hj,add_comm 2,a_add_two] at han
  have hlt : m < j := by
    by_contra! hh
    exact hlarge.not_ge (List.le_sum_of_mem (mem_terms.mpr (Or.inr ⟨j,hh,han⟩)))
  cases j with
  | zero => omega
  | succ k =>
    have hg := (step k).1.2.2.2
    rw [han] at hg
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hg.ne'
    have hqp := hq.dvd_of_dvd_pow (dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    have hs : p ∣ (terms k).sum := heq ▸ dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hsum := lower k
    have hu : m ∈ terms k := by
      by_contra hh
      have hl := (step k).2 m hm0 hh (by omega)
        (gcd_gt_one_of_prime_dvd hp hd hs (by omega))
      omega
    obtain ⟨i,_,hi⟩ := (mem_terms.mp hu).resolve_left he
    exact ⟨i+2,by omega,(a_add_two i).trans hi⟩

end OMA.R_oeis_a357735_R1_H2_R1
