import OMAReductions.R_oeis_a325480_R1

/-!
# A325480 for lengths 21 through 39 via smooth numbers in short intervals

The spread of primes across a qualifying run, as observed by @tannerbahora,
gives a lower bound on the number of smooth entries. The earlier finite
search to four billion and @drobison00's first two all-start cases do not
impose a bound for this length range. Here a close smooth pair bounds the
start independently of the window and only fifteen exceptional cases require
prime-divisor certificates. Both remaining smooth-number assertions can be
verified using the complete set of primitive 37-smooth a+b=c triples of
Rafael von Känel and Benjamin Matschke. Their data are at
https://bmatschke.github.io/solving-classical-diophantine-equations/ .
The table's completeness is an external mathematical input, not a Lean axiom.
-/

namespace SmoothWindow
open Finset OMA.S_oeis_a325480

/-- Every full interval of length at least p contains a multiple of p. -/
theorem small_dvd_window {p n : ℕ} (m : ℕ) (hp : 0 < p) (hle : p ≤ n) :
    ∃ j < n, p ∣ m + j := by
  by_cases hz : m % p = 0
  · exact ⟨0, by omega, by simpa using Nat.dvd_of_mod_eq_zero hz⟩
  · refine ⟨p - m%p, by have := Nat.mod_lt m hp; omega, m / p + 1, ?_⟩
    have h := Nat.mod_add_div m p
    have hlt := Nat.mod_lt m hp
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A divisor at least as large as the window length cannot hit two different entries. -/
theorem large_dvd_unique {m n p i j : ℕ} (hnp : n ≤ p) (hi : i<n) (hj : j<n)
    (hpi : p ∣ m+i) (hpj : p ∣ m+j) : i=j := by
  have h {x y : ℕ} (hx : x < y) (hy : y < n) (hpx : p ∣ m+x) (hpy : p ∣ m+y) : False := by
    have hd := Nat.dvd_sub hpy hpx
    have he : (m+y) - (m+x) = y-x := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with hh | hh
  · exact h hh hj hpi hpj
  · exact h hh hi hpj hpi

theorem smooth_window_bound {m n : ℕ} (hm : m ∈ S n) :
    ((range (n+1)).filter Nat.Prime).card ≤ ((range n).filter (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ n))).card := by
  obtain ⟨hmpos, hcard⟩ := hm
  let P := (∏ j ∈ range n, (m+j)).primeFactors
  have hp0 : (∏ j ∈ range n, (m+j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros;omega)
  have inc {p j : ℕ} (hj : j < n) (hp : p ∈ (m+j).primeFactors) : p ∈ P := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans
      (Finset.dvd_prod_of_mem (fun j => m+j) (mem_range.mpr hj)), hp0⟩
  have hsmall : (range (n+1)).filter Nat.Prime ⊆ P.filter (· ≤ n) := by
    intro p hp
    obtain ⟨hpn, hprime⟩ := mem_filter.mp hp
    have hle : p ≤ n := by have := mem_range.mp hpn; omega
    obtain ⟨j,hj,hd⟩ := small_dvd_window m hprime.pos hle
    exact mem_filter.mpr ⟨inc hj (Nat.mem_primeFactors.mpr ⟨hprime,hd,by omega⟩), hle⟩
  let bad := (range n).filter (fun j => ¬(∀ p ∈ (m+j).primeFactors, p ≤ n))
  have he (j : bad) : ∃ p, p ∈ (m+j.val).primeFactors ∧ n < p := by
    have hn := (mem_filter.mp j.property).2
    change ¬ (∀ p ∈ (m+j.val).primeFactors, p ≤ n) at hn
    push Not at hn
    exact hn
  choose f hf using he
  let g (j : bad) : P.filter (fun p => ¬p ≤ n) :=
    ⟨f j, mem_filter.mpr ⟨inc (mem_range.mp (mem_filter.mp j.property).1) (hf j).1,
      Nat.not_le.mpr (hf j).2⟩⟩
  have hg : Function.Injective g := by
    intro i j e
    apply Subtype.ext
    have eq : f i = f j := congrArg Subtype.val e
    exact large_dvd_unique (hf i).2.le (mem_range.mp (mem_filter.mp i.property).1)
      (mem_range.mp (mem_filter.mp j.property).1)
      (Nat.dvd_of_mem_primeFactors (hf i).1) (eq ▸ Nat.dvd_of_mem_primeFactors (hf j).1)
  have hbad := Finset.card_le_card_of_injective hg
  have hs := Finset.card_le_card hsmall
  have ht := Finset.card_filter_add_card_filter_not (s := range n) (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ n))
  have hv := Finset.card_filter_add_card_filter_not (s := P) (fun p => p ≤ n)
  change P.card ≤ n at hcard
  change bad.card ≤ _ at hbad
  change _ + bad.card = _ at ht
  rw [Finset.card_range] at ht
  omega

theorem primeCounting_le_smooth {m n : ℕ} (hm : m ∈ S n) :
    n.primeCounting ≤ ((range n).filter (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ n))).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact smooth_window_bound hm

end SmoothWindow

namespace SmoothWindow
open Finset OMA.S_oeis_a325480

/-- Divide the interval into consecutive blocks of four. If it has more chosen
entries than blocks, two chosen entries are at distance one, two, or three. -/
theorem short_gap_four {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    (hc : (n+3)/4 < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i < j ∧ j ≤ i+3 := by
  have hcount : (range ((n+3)/4)).card < A.card := by simpa using hc
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i : ℕ => i/4) hcount (by
      intro i hi
      have hh := mem_range.mp (hA hi)
      exact mem_range.mpr (show i/4 < (n+3)/4 by omega))
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,hi,j,hj,h,by omega⟩
  · exact ⟨j,hj,i,hi,h,by omega⟩

/-- Every qualifying window in the complete 37-entry table contains two smooth
numbers differing by at most three. -/
theorem near_smooth_pair {m n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 39) (hm : m ∈ S n) :
    ∃ i < n, ∃ j < n, i < j ∧ j ≤ i+3 ∧ (∀ p ∈ (m+i).primeFactors, p ≤ n) ∧ (∀ p ∈ (m+j).primeFactors, p ≤ n) := by
  have hcard : (n+3)/4 < ((range (n+1)).filter Nat.Prime).card := by
    interval_cases n <;> decide
  obtain ⟨i,hi,j,hj,hij,hgap⟩ := short_gap_four (filter_subset _ _)
    (hcard.trans_le (smooth_window_bound hm))
  exact ⟨i, mem_range.mp (mem_filter.mp hi).1, j, mem_range.mp (mem_filter.mp hj).1,
    hij, hgap, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩

end SmoothWindow
namespace WindowPrimeCertificates
open Finset OMA.S_oeis_a325480

private theorem too_many {m n : ℕ}
    (hs : n < ((range n).biUnion (fun j => (m+j).primeFactors)).card) :
    m ∉ S n := by
  intro he
  apply (not_lt_of_ge ?_) hs
  apply (Finset.card_le_card ?_).trans he.2
  apply Finset.biUnion_subset.mpr
  intro j hj
  apply Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun i => m+i) hj)
  exact (Finset.prod_pos (fun i _ => Nat.add_pos_left (by have := he.1; omega : 0 < m) i)).ne'

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_27_874 : 874 ∉ S 27 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_29_1444 : 1444 ∉ S 29 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_30_1443 : 1443 ∉ S 30 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_30_1444 : 1444 ∉ S 30 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_34_2175 : 2175 ∉ S 34 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_35_2174 : 2174 ∉ S 35 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_35_2175 : 2175 ∉ S 35 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_35_2176 : 2176 ∉ S 35 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_36_2176 : 2176 ∉ S 36 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_37_2871 : 2871 ∉ S 37 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_38_2870 : 2870 ∉ S 38 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_38_2871 : 2871 ∉ S 38 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_39_2869 : 2869 ∉ S 39 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_39_2870 : 2870 ∉ S 39 := too_many (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem exclude_39_2871 : 2871 ∉ S 39 := too_many (by decide +kernel)

theorem excluded {n m : ℕ} (h : (n,m) ∈ ([(27,874), (29,1444), (30,1443), (30,1444), (34,2175), (35,2174), (35,2175), (35,2176), (36,2176), (37,2871), (38,2870), (38,2871), (39,2869), (39,2870), (39,2871)] : List (ℕ × ℕ))) : m ∉ S n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exclude_27_874
  · exact exclude_29_1444
  · exact exclude_30_1443
  · exact exclude_30_1444
  · exact exclude_34_2175
  · exact exclude_35_2174
  · exact exclude_35_2175
  · exact exclude_35_2176
  · exact exclude_36_2176
  · exact exclude_37_2871
  · exact exclude_38_2870
  · exact exclude_38_2871
  · exact exclude_39_2869
  · exact exclude_39_2870
  · exact exclude_39_2871
end WindowPrimeCertificates

namespace OMA.R_oeis_a325480_R1_H3_R1
open Finset OMA.S_oeis_a325480

/-- Uniform bound on the smaller member of a close pair of 37-smooth numbers. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → x < y → y ≤ x+3 →
  (∀ p ∈ x.primeFactors, p ≤ 37) → (∀ p ∈ y.primeFactors, p ≤ 37) → x ≤ 10389599997

/-- Finite classification of dense smooth windows above the proposed maxima.
The permitted exceptions are genuine dense windows but fail the prime count. -/
def H2 : Prop := ∀ i m : ℕ, 18 ≤ i → i < 37 → 0 < m → m ≤ 10389599997 →
  terms.getD i 0 < m →
  (i+3).primeCounting ≤ ((range (i+3)).filter (fun j => (∀ p ∈ (m+j).primeFactors, p ≤ (i+3)))).card →
  (i+3,m) ∈ ([(27,874), (29,1444), (30,1443), (30,1444), (34,2175), (35,2174), (35,2175), (35,2176), (36,2176), (37,2871), (38,2870), (38,2871), (39,2869), (39,2870), (39,2871)] : List (ℕ × ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a325480_R1.H3 := by
  intro pairBound finiteDense i hi hi' m hm
  have h37 : i < 37 := by simpa [terms] using hi'
  have hn : i+3 ≤ 39 := by omega
  obtain ⟨a,ha,b,hb,hab,hgap,sa,sb⟩ := SmoothWindow.near_smooth_pair (n := i+3) (by omega) hn hm
  have weaken {x : ℕ} (h : (∀ p ∈ x.primeFactors, p ≤ (i+3))) : (∀ p ∈ x.primeFactors, p ≤ 37) := by
    intro p hp
    have hh := h p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra! ng
    have cases : p = 38 ∨ p = 39 := by omega
    rcases cases with rfl|rfl <;> norm_num at hpp
  have hmpos := hm.1
  have hx := pairBound (m+a) (m+b) (by omega) (by omega) (by omega) (weaken sa) (weaken sb)
  by_contra! large
  exact WindowPrimeCertificates.excluded
    (finiteDense i m hi h37 hmpos (by omega) large (SmoothWindow.primeCounting_le_smooth hm)) hm

end OMA.R_oeis_a325480_R1_H3_R1
