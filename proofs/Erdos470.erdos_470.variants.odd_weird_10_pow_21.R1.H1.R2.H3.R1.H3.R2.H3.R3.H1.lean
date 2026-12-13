import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3
import Mathlib

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H1.

Bridge from the search certificate to the case. In this case n has exactly the prime
factors 3, 5, 7, 11 and four more. The exponents of 5, 7 and 11 are all 1: otherwise one of
5775, 8085, 12705 divides n, is abundant, and is a proper divisor, but every proper divisor is
deficient. So the sorted prime factorization of n is (3,1), (5,1), (7,1), (11,1) followed by four
odd primes above 11, which is exactly the shape the certificate covers. The coordinate lemmas
are adapted from the reduction file of the step R1.H1.R2.H3.R1.H1.R1.H2.R1 in this tree.
-/

namespace OMA.Scout21E470Bridge

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

theorem foldr_of_tailFits : ∀ {p : ℕ} {ys : Coordinates}, TailFits p ys →
    ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) p
  | _, [], _ => trivial
  | _, (_, _) :: _, ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, foldr_of_tailFits h6⟩

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem primeCoordinates_right' {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates ys :=
  ⟨fun x hx => h.1 x (List.mem_append_right _ hx), (List.pairwise_append.mp h.2).2.1⟩

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

theorem head_of_lower_bound {ls : Coordinates} {x : ℕ × ℕ}
    (hw : ls.Pairwise (fun a b => a.1 < b.1)) (hm : x ∈ ls) (hl : ∀ y ∈ ls, x.1 ≤ y.1) :
    ∃ rest, ls = x :: rest := by
  cases ls with
  | nil => simp at hm
  | cons y ys =>
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact ⟨ys, rfl⟩
    · exact ((List.pairwise_cons.mp hw).1 x hmem).not_ge (hl y (by simp)) |>.elim

theorem proper_nondef_forbidden {n d : ℕ} (ha : n.Abundant)
    (hprim : ∀ q ∈ n.properDivisors, q.Deficient) (hc : n.primeFactors.card = 8)
    (hd : d ∣ n) (hcard : d.primeFactors.card ≠ 8) (hab : d.Abundant) : False := by
  have hne : d ≠ n := fun h => hcard (h.symm ▸ hc)
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
  exact (Nat.deficient_iff_not_abundant_and_not_perfect hab.pos.ne').mp
    (hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)) |>.1 hab

theorem bridge : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3.H1 := by
  intro hcl n hn ho ha hprim hthree hc h3eq h1155
  simp only at hcl
  by_contra hnps
  have hn0 := ha.pos.ne'
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have h5 : 5 ∣ n := (by norm_num : 5 ∣ 1155).trans h1155
  have h7 : 7 ∣ n := (by norm_num : 7 ∣ 1155).trans h1155
  have h11 : 11 ∣ n := (by norm_num : 11 ∣ 1155).trans h1155
  have h5eq : n.factorization 5 = 1 := by
    by_contra h
    have hpos := hp5.factorization_pos_of_dvd hn0 h5
    have h25 : 25 ∣ n := (hp5.pow_dvd_iff_le_factorization (k := 2) hn0).mpr (by omega)
    have h231 : 231 ∣ n := (by norm_num : 231 ∣ 1155).trans h1155
    have hd : 5775 ∣ n := (by norm_num : Nat.Coprime 231 25).mul_dvd_of_dvd_of_dvd h231 h25
    exact proper_nondef_forbidden ha hprim hc hd (by decide +kernel) (by decide +kernel)
  have h7eq : n.factorization 7 = 1 := by
    by_contra h
    have hpos := hp7.factorization_pos_of_dvd hn0 h7
    have h49 : 49 ∣ n := (hp7.pow_dvd_iff_le_factorization (k := 2) hn0).mpr (by omega)
    have h165 : 165 ∣ n := (by norm_num : 165 ∣ 1155).trans h1155
    have hd : 8085 ∣ n := (by norm_num : Nat.Coprime 165 49).mul_dvd_of_dvd_of_dvd h165 h49
    exact proper_nondef_forbidden ha hprim hc hd (by decide +kernel) (by decide +kernel)
  have h11eq : n.factorization 11 = 1 := by
    by_contra h
    have hpos := hp11.factorization_pos_of_dvd hn0 h11
    have h121 : 121 ∣ n := (hp11.pow_dvd_iff_le_factorization (k := 2) hn0).mpr (by omega)
    have h105 : 105 ∣ n := (by norm_num : 105 ∣ 1155).trans h1155
    have hd : 12705 ∣ n := (by norm_num : Nat.Coprime 105 121).mul_dvd_of_dvd_of_dvd h105 h121
    exact proper_nondef_forbidden ha hprim hc hd (by decide +kernel) (by decide +kernel)
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : (p, n.factorization p) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩, rfl⟩
  have hsorted := primeCoordinates_pairwise n
  obtain ⟨y0, hy0, hy0min⟩ := primeCoordinates_three ho hthree
  -- peel 5
  have h5y0 : (5, n.factorization 5) ∈ y0 := by
    have hh := hmem hp5 h5
    rw [hy0] at hh
    exact (List.mem_cons.mp hh).resolve_left (by simp)
  have hs0 : y0.Pairwise (fun a b => a.1 < b.1) := by
    rw [hy0] at hsorted; exact (List.pairwise_cons.mp hsorted).2
  obtain ⟨y1, hy1⟩ := head_of_lower_bound hs0 h5y0 hy0min
  have hs1 : y1.Pairwise (fun a b => a.1 < b.1) := by
    rw [hy1] at hs0; exact (List.pairwise_cons.mp hs0).2
  have hin1 {z : ℕ × ℕ} (hz : z ∈ y1) : z ∈ primeCoordinates n := by
    rw [hy0, hy1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  have hgt1 {z : ℕ × ℕ} (hz : z ∈ y1) : 5 < z.1 := by
    rw [hy1] at hs0; exact (List.pairwise_cons.mp hs0).1 z hz
  -- peel 7
  have h7y1 : (7, n.factorization 7) ∈ y1 := by
    have hh := hmem hp7 h7
    rw [hy0, hy1] at hh
    simpa using hh
  obtain ⟨y2, hy2⟩ := head_of_lower_bound hs1 h7y1 (by
    intro v hv
    have hlt := hgt1 hv
    obtain ⟨k, hk⟩ := primeCoordinates_odd ho (hin1 hv)
    change 7 ≤ v.1
    omega)
  have hs2 : y2.Pairwise (fun a b => a.1 < b.1) := by
    rw [hy2] at hs1; exact (List.pairwise_cons.mp hs1).2
  have hin2 {z : ℕ × ℕ} (hz : z ∈ y2) : z ∈ primeCoordinates n := by
    apply hin1; rw [hy2]; exact List.mem_cons_of_mem _ hz
  have hgt2 {z : ℕ × ℕ} (hz : z ∈ y2) : 7 < z.1 := by
    rw [hy2] at hs1; exact (List.pairwise_cons.mp hs1).1 z hz
  -- peel 11
  have h11y2 : (11, n.factorization 11) ∈ y2 := by
    have hh := hmem hp11 h11
    rw [hy0, hy1, hy2] at hh
    simpa using hh
  obtain ⟨z, hz⟩ := head_of_lower_bound hs2 h11y2 (by
    intro v hv
    have hlt := hgt2 hv
    have hpv := (primeCoordinates_prime_pos (hin2 hv)).1
    obtain ⟨k, hk⟩ := primeCoordinates_odd ho (hin2 hv)
    have h9 : v.1 ≠ 9 := fun h => (by norm_num : ¬ Nat.Prime 9) (h ▸ hpv)
    change 11 ≤ v.1
    omega)
  have hinz {w : ℕ × ℕ} (hw : w ∈ z) : w ∈ primeCoordinates n := by
    apply hin2; rw [hz]; exact List.mem_cons_of_mem _ hw
  have hgtz {w : ℕ × ℕ} (hw : w ∈ z) : 11 < w.1 := by
    rw [hz] at hs2; exact (List.pairwise_cons.mp hs2).1 w hw
  have hszz : z.Pairwise (fun a b => a.1 < b.1) := by
    rw [hz] at hs2; exact (List.pairwise_cons.mp hs2).2
  have hcoords : primeCoordinates n = [(3, 1), (5, 1), (7, 1), (11, 1)] ++ z := by
    rw [hy0, hy1, hy2, hz, h3eq, h5eq, h7eq, h11eq]; rfl
  have hzlen : z.length = 4 := by
    have hlen := primeCoordinates_length n
    rw [hc, hcoords, List.length_append] at hlen
    simp at hlen
    omega
  have htail : TailFits 13 z := by
    apply tailFits_of_sorted (by norm_num) _ _ hszz
    · intro v hv
      have hlt := hgtz hv
      obtain ⟨k, hk⟩ := primeCoordinates_odd ho (hinz hv)
      omega
    · intro v hv
      exact ⟨(primeCoordinates_prime_pos (hinz hv)).1, primeCoordinates_odd ho (hinz hv),
        (primeCoordinates_prime_pos (hinz hv)).2⟩
  have hprimes : ∀ x ∈ [(3, 1), (5, 1), (7, 1), (11, 1)] ++ z, x.1.Prime := by
    rw [← hcoords]
    exact fun x hx => (primeCoordinates_prime_pos hx).1
  have hpair : ([(3, 1), (5, 1), (7, 1), (11, 1)] ++ z).Pairwise
      (fun (x y : ℕ × ℕ) => x.1 < y.1) := by
    rw [← hcoords]
    exact primeCoordinates_pairwise n
  have hnum : (([(3, 1), (5, 1), (7, 1), (11, 1)] ++ z).map
      fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = n := by
    rw [← hcoords]
    exact primeCoordinates_prod hn0
  have hfit : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] [(3, 1), (5, 1), (7, 1), (11, 1)] :=
    .cons ⟨Nat.prime_three, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp5, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
          (.cons ⟨hp11, rfl, le_rfl, fun _ => rfl⟩ .nil)))
  have hw : n.Weird := ⟨ha, hnps⟩
  rw [← hnum] at hw hprim hn
  exact hcl [(3, 1), (5, 1), (7, 1), (11, 1)] z (Or.inl trivial)
    ⟨hfit, foldr_of_tailFits htail, hzlen⟩ ⟨hprimes, hpair⟩ hn hw hprim

end OMA.Scout21E470Bridge

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3.H1 := OMA.Scout21E470Bridge.bridge
