import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Three primes after 3,5,13,19,23,43,67 in Fang's search (arXiv:2207.12906).
Use the maximal abundancy of a prime power to cut the next prime off at 499.
Deficiency controls the sizes of repeated factors and of the largest prime.
Use the scaled divisor intervals from @para1lel's 43,71 proof. Excess 30 is
the only missing case. The core exponent sieve and the congruences below
feed the kernel explicit arithmetic checks for this exception.
-/
namespace OMA.Branch4367
open Finset

/-- All sums in the interval from 31 to `n - 31` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 31 ≤ z → z + 31 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 61 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 62 ≤ m) (hp : 0 < p) (hw : 31 * p + 62 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-31) * p) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-31)/p) (m-31)
  have yl : 31 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 31 := min_le_right _ _
  have ylo : y * p ≤ z - 31 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 31 ≤ n := by
    unfold y
    rcases le_total ((z-31)/p) (m-31) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-31) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

private def possible : List ℕ → ℕ → Bool
  | [], z => z == 0
  | d :: L, z => possible L z || (decide (d ≤ z) && possible L (z-d))

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 61 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) :
    Covers (A ∪ L.toFinset) (n + L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) ok.1
    have hdis : ∀ a ∈ L, a ∉ insert d A := by
      intro a ha ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact hd ha
      · exact dis a (List.mem_cons_of_mem _ ha) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43]

private theorem seed_cover : Covers seed.toFinset 161 := by
  have cert : (List.range 100).all (fun i => possible seed (i+31)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-31) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

/-- Bounded merge for the closed kernel calculation. Only the resulting
    divisor certificate matters, so no sorting theorem is needed. -/
private def mergeDivs : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeDivs n xs (y :: ys)
      else y :: mergeDivs n (x :: xs) ys

private def withPrime (ds : List ℕ) (p : ℕ) : List ℕ :=
  mergeDivs (2 * ds.length) ds (ds.map (· * p))

/-- Start with 1 and merge each successive prime multiple into the list.
    Omit the eight seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop seed.length).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 161 (extra P) = true) (hs : n ≤ 161 + (extra P).sum) :
    Covers M.properDivisors n := by
  have hn : (seed ++ extra P).Nodup := (List.isChain_iff_pairwise.mp chain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra P, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have h := extend_list seed_cover hne hdis grow
  intro z hz hz'
  refine (h.mono ?_) z hz (hz'.trans hs)
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))

private abbrev B : ℕ := 3664245
private def base (r : ℕ) := B * 67 * r

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p M : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 47 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*43 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (rl : 69 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base r).Coprime p := by
  have sp : Nat.Prime 67 := by decide
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*67).properDivisors 237000000 := by
  apply cover_checked (P := [3,5,13,19,23,43,67])
  all_goals decide +kernel

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 69 ≤ r) (ru : r ≤ 499) :
    Covers (base r).properDivisors (236000000*r) := by
  have sp : Nat.Prime 67 := by decide
  have hc : (B*67).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*67).properDivisors, x ∣ B*67 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover).scale (first_cover) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 69 ≤ r)
    (ru : r ≤ 499) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((236000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (236000000*r-31) hlt.le
  have ph := hp.pos
  have mp' := Nat.mul_pos mp ph
  have h1 := hcov.scale hcov (by omega) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by omega) hq.pos (by omega) (scaled_disjoint left hq cq)
  have hltp : M < M*p := lt_mul_of_one_lt_right mp hp.one_lt
  have hltq : M*p < M*p*q := lt_mul_of_one_lt_right (Nat.mul_pos mp hp.pos) hq.one_lt
  have small : ∀ d ∈ M.properDivisors ∪ M.properDivisors.image (· * p), d < M*p := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (Nat.mem_properDivisors.mp h).2.trans hltp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp ha).2 hp.pos
  have h3 := h2.adjoin (d := M*p) (by
    intro hm
    rcases mem_union.mp hm with h | h
    · exact (lt_irrefl _ (small _ h))
    obtain ⟨d, _, e⟩ := mem_image.mp h
    exact hq.coprime_iff_not_dvd.mp cq.symm ⟨d, by rw [mul_comm q d, e]⟩)
    (by omega)
  intro z lo hi
  change z + 31 ≤ 2*M*p + 31 at hi
  rw [mul_assoc 2 M p] at hi
  refine (h3.mono ?_) z lo (by omega)
  intro d h
  rcases mem_insert.mp h with rfl | h
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hltq⟩
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled (M := M) left (dvd_mul_right _ _) d h, ?_⟩
  rcases mem_union.mp h with h | h
  · exact (small _ h).trans hltq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mem_properDivisors.mp ha).2.trans hltp) hq.pos

-- Stop extending as soon as the next coin might be divisible by k.
private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 101 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 101 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+101) := by
  induction L generalizing A n with
  | nil => exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (hi.trans (by simpa using hk))⟩
  | cons d L ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at hw
    by_cases he : d < k
    · have step := h.adjoin (hd d (by simp)) (by omega)
      have nd : ∀ x ∈ insert d A, x < k := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact he
        · exact low x hx
      have ds : ∀ x ∈ L, x ∉ insert d A := by
        intro x hx hm
        rcases mem_insert.mp hm with rfl|h
        · exact h1 hx
        · exact hd x (List.mem_cons_of_mem _ hx) h
      simpa [add_assoc] using ih step nd h2 ds hw.2 (by simpa [add_assoc] using hk)
    exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (by omega)⟩

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 2800000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 43 < k
  · let A := seed.toFinset
    let L : List ℕ := [57, 65, 69, 95, 115, 129, 195, 215, 247, 285, 299, 345, 437, 559, 645, 741, 817, 897, 989, 1235, 1311, 1495, 1677, 2185, 2451, 2795, 2967, 3705, 4085, 4485, 4945, 5681, 6555, 8385, 10621, 12255, 12857, 14835, 17043, 18791, 28405, 31863, 38571, 53105, 56373, 64285, 85215, 93955, 159315, 192855, 244283, 281865, 732849, 1221415]
    have init : Covers A 161 := seed_cover
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 43) d h).trans_lt hgt
    have sup : k + 101 ≤ 161 + L.sum := le_trans (by omega : k + 101 ≤ 3400101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B
  · have tab : ∀ i ∈ range 44, i.Coprime 15 → i ∣ B → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 43 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 23, 43, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 23, 39, 43]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43]
      have cert : (List.range 23).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬23 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57, 65]
      have cert : (List.range 43).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬43 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover : Covers B.properDivisors 2800000 := cover_checked (P := [3,5,13,19,23,43])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 69 ≤ r) (ru : r ≤ 499) (kp : 0 < k)
    (ku : k ≤ 2800000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base r*p*q*k := by
    have h : B < base r := by unfold base B; omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 15000000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by unfold base B; omega
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr rl ru).mono sub') z lo (by omega)
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base r)*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-70) k).trans (by omega)) kp
  have rlo : 70 ≤ z - y*k := by have := Nat.div_mul_le_self (z-70) k; unfold y; omega
  have rhi : z - y*k < 70+k := by have := Nat.lt_div_mul_add (a := z-70) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone ku rlo rhi
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (ht.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 43^a * 67^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 67 (b+1) * geom r (c+1)
private def coeff (d b r : ℕ) := 4 * geom 13 (d+1) * 4 * 24 * 44 * geom 67 (b+1) * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 244283 * 67 * r
private def mBase (d b r : ℕ) := base r * (13^d*67^b)
private def mNum (d b r : ℕ) := num r * (13^d*67^b)

private theorem reduce5 {s m y : ℕ} (he : s*y = 5*m) : ∃ z, m = reduced s * z := by
  unfold reduced
  split
  · rename_i h
    exact ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [← he, ← mul_assoc, Nat.mul_div_cancel' h])⟩
  · rename_i h
    exact (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
      (show s ∣ 5*m by rw [← he]; exact dvd_mul_right _ _))

/-- When a prefix exponent grows, either a common divisor excludes 30
    or a least residue for the tail product exceeds the size cap. -/
private def rulesOut (s n r : ℕ) : Prop :=
  Nat.gcd s n ≠ 1 ∨
    (r < s ∧ s ∣ n*r+1 ∧ 10^21 ≤ 15*n*r)

private instance (s n r : ℕ) : Decidable (rulesOut s n r) := by
  unfold rulesOut; infer_instance

private theorem ruled {s n r t y : ℕ} (h : rulesOut s n r) (he : n*t+1 = s*y)
    (hl : 15*n*t < 10^21) : False := by
  have g1 : Nat.gcd s n = 1 := by
    have hdiv : Nat.gcd s n ∣ n*t + 1 := by rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)).mpr hdiv)
  rcases h with h | ⟨rs, hd, hs⟩
  · exact h g1
  have lt : t < r := lt_of_not_ge (fun h => (not_le_of_gt hl) (hs.trans (Nat.mul_le_mul_left _ h)))
  have hmod : n*t+1 ≡ n*r+1 [MOD s] := by
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  exact lt.ne ((Nat.ModEq.cancel_left_of_coprime g1
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)).eq_of_lt_of_lt (lt.trans rs) rs)

-- Repeated factors are possible here only at 13 and 67. Each triple is
-- (next prime, additional exponent of 13, additional exponent of 67).
private def rows : List (ℕ × ℕ × ℕ) :=
  [(71,0,0), (73,0,0), (73,0,1), (79,0,0), (79,1,0), (83,0,0),
   (83,1,0), (89,0,0), (89,1,0), (97,0,0), (101,0,0), (107,0,0),
   (109,0,0), (127,0,0), (131,0,0), (139,0,0), (149,0,0), (157,0,0),
   (163,0,0), (167,0,0), (173,0,0), (179,0,0), (191,0,0), (193,0,0),
   (197,0,0), (199,0,0), (211,0,0), (223,0,0), (239,0,0), (241,0,0),
   (251,0,0), (263,0,0), (269,0,0), (271,0,0), (277,0,0), (281,0,0),
   (283,0,0), (293,0,0), (307,0,0), (313,0,0), (317,0,0), (331,0,0),
   (347,0,0), (349,0,0), (353,0,0), (359,0,0), (373,0,0), (383,0,0),
   (397,0,0), (409,0,0), (419,0,0), (421,0,0), (431,0,0), (433,0,0),
   (439,0,0), (443,0,0), (449,0,0), (457,0,0), (461,0,0), (463,0,0),
   (479,0,0), (487,0,0), (491,0,0), (499,0,0)]

-- For coprime x,y try to solve x*t+1=y*u via Euclidean division.
-- This is a generator only. `rulesOut` checks the result directly.
private def trial : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y => if x = 0 then 0 else ((x - trial n (y%x) x)*y - 1)/x

private def checkRow (r d e f a b c : ℕ) : Prop :=
  let s := reduced (six r d e f a b c)
  let n := num r * factor r d e f a b c
  (e = 0 ∧ f = 0 ∧ a = 0 ∧ c = 0 ∧ (r,d,b) ∈ rows) ∨ rulesOut s n (trial 128 n s)

private instance (r d e f a b c : ℕ) : Decidable (checkRow r d e f a b c) := by
  unfold checkRow; dsimp only; infer_instance

private def budget (r : ℕ) := min 2800000 (10^21 / (base r * (r+2)^2))

private def validPowers (r k : ℕ) : Prop :=
  ∀ d ∈ range 6, ∀ e ∈ range 6, 13^d * 19^e ≤ k →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ k →
      ∀ a ∈ range 4, 13^d * 19^e * 23^f * 43^a ≤ k →
      ∀ b ∈ range 4, 13^d * 19^e * 23^f * 43^a * 67^b ≤ k →
      ∀ c ∈ range 4, factor r d e f a b c ≤ k →
      checkRow r d e f a b c

private instance (r k : ℕ) : Decidable (validPowers r k) := by
  unfold validPowers; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem verify : ∀ r ∈ Finset.Ico 69 500, Nat.Prime r →
    validPowers r (budget r) := by decide +kernel

private theorem larger {r d e f a b c t y : ℕ} (hr : r.Prime) (rl : 69 ≤ r) (ru : r ≤ 499)
    (hm : factor r d e f a b c ≤ budget r)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    e = 0 ∧ f = 0 ∧ a = 0 ∧ c = 0 ∧ (r,d,b) ∈ rows := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ budget r := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have upperBound : budget r ≤ 2800000 := min_le_left _ _
  have hd' : d < 6 := by
    by_contra! h
    have hh := low (13^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd (hh.trans upperBound) (by decide)
  have he' : e < 6 := by
    by_contra! h
    have hh := low (19^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd (hh.trans upperBound) (by decide)
  have hf' : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _)) _)) _)
    exact absurd (hh.trans upperBound) (by decide)
  have ha' : a < 4 := by
    by_contra! h
    have hh := low (43^4) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 43 h) _) _)) _)
    exact absurd (hh.trans upperBound) (by decide)
  have hb' : b < 4 := by
    by_contra! h
    have hh := low (67^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 67 h) _) _)
    exact absurd (hh.trans upperBound) (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := hh.trans upperBound
    have t := Nat.pow_le_pow_left (by omega : 69 ≤ r) 4
    omega
  have tab := verify r (Finset.mem_Ico.mpr ⟨rl,by omega⟩) hr
  refine (tab d (mem_range.mpr hd') e (mem_range.mpr he') (low _ ?_)
    f (mem_range.mpr hf') (low _ ?_) a (mem_range.mpr ha') (low _ ?_)
    b (mem_range.mpr hb') (low _ ?_) c (mem_range.mpr hc') hm).resolve_right ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- Each position 8*w+2*i+j in this base 64 numeral supplies a modulus.
-- There are 553 product/sum pairs across the rows. For each pair only
-- six unordered exponent pairs are possible.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def codes : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 71 => 147061801173411221531456078040743638085558157919469804758243472201850123065185567902581600508658408767534564660811651880447470500425977602997459175276865819823265803556459258962835921542567295718606376005143706073481567795763865238120625967038830277080892339223609644804251169320982754639392126240175464326580047114003675867299715382221470226177310528152837383029236764541542607118575931882859263321465982244975708543470962079092052457124919009187966867547898200445210339463411745637902403262123516613120043368917375054121702379738729800431701003524519285051051617756433646930491624538699083507696891922116861107948842907805819495634116680436841841327631363338562571746084149126095222391692892869930100574023657831542787
  | 0, 0, 73 => 6594491618061503544238321500864929310105764137894165742026301936299812190455770529493157402150434353279169868232620753544101697621402410521596415641304472537044032980162967201724226527249903783917551581942685331271206540355649945937599893808868458289954816693403992490698363008940213276526344335269564509226831781395489687263698977341093225618371126906011158993941584325912069307290980086678214688191153558542994194335554016311316833983475893796636373439095843838480092241101134193379448358230095178658364253041737789015410146918302505222950381438332363307507314002416312322012050095115985835610680234700670097791087727258327718300470521229498774528372375852926975096405368834
  | 0, 1, 73 => 139621310466
  | 0, 0, 79 => 13260045538830378828556997948740654949510703005730679835654452337178992503171623431915442338824844103681881067187966805869689094761816204815327014476362692715756445956613890597982217221609511617789061806282995931437329405970341856295158036729424514355525696670716797558362671366632752698605447158447939309480455202156226649394397556487007327480695857851549473737647913396582846822069990353303321396467354690574003287592243710972036728509159528514523354278062354827317594110088793035083865077409430829008902277420666938235356055961429938907292221866607223938709280539384601464191576840085506
  | 1, 0, 79 => 346886270979
  | 0, 0, 83 => 3168636980843074428355573310830544892753673096260809569605839197328849855630687829052193381501186539237154114690907662971601573415317634359631551101646305769698621092756033390177982100724677462909842114761258615325948226329447406359945528865909913283257352202056663468295466620123059989039347545891527251822961625683406890351227343526852377740450313342075083535927622853528284961966927477785208222251876914552046877248370889537882938041113884752136818994227502894465702733688038420190244963580688103216118845792760716484192516976643
  | 1, 0, 83 => 554118467588
  | 0, 0, 89 => 1793384975988579205141631319006167077767988844290205637004641835155131395885755743967776440761307438420312915190430498502054362253022544580921985270851481395947317602635301338804757021055239305264739280291503095019069001744319463003746749106329409020293624401329459289810595905718803565906959617252443797508529423334787145509946222542596738102490840011315878655574060381025315601114877033130970519875802569576109980644966177879188774560294396213939232817553410
  | 1, 0, 89 => 139620786178
  | 0, 0, 97 => 1691535518136288959238895069043775221859871503770078995345451570522767370449530229543809319923227264646638674984213112926630738358060051175358198856364862676122286352733321834757879949628330366234611538944115452803138625002101988280161296109549434805494410578871329012838672186649554958814433763694303783303641413813376502453505417504424093530733780344324882724556921365853796734006214660
  | 0, 0, 101 => 17081792769944340226281732130835613670570487328892364596864362561696477323945465820955845359062603134389580470096401585973211692415713044456823994228867434234464215571468544885875522703700567199526530409057288373232376693687619411078174424961125369837949923689373636362250377873150554953670160284495588741226954072593189651194171413227901450500250128668442628
  | 0, 0, 107 => 1331479453456006973452150499671075139881504750026020437285538253322656291246237669618680575463318021553375132739127763928095793462397634569755311643423462047917105630467194988419992949672210008024788007314800693885510118476467163138333554221880727096935968725378220016669825531006486962286922551160626437903084167170
  | 0, 0, 109 => 577472291587869774459965184069164795300453411322209101591687708396053826967617700389043758458155551291298607413515600980996766244537046177284379205392271867389883190743210669709786436989659742194931641947633959671179607826822558406656765721343868582793455171357405908331013800023096161314060075112376336057533210626
  | 0, 0, 127 => 1546023453593513228792462081248574032379301751515245316131387732776872254376573098250481745750233233423939859698897454845381106658689110864355139156291315867283008565555479863650980050152042221064553999398533144789136709227651074
  | 0, 0, 131 => 9511651900652516739039736735120623690055990020257092036285399346188735489118575424187132279034194491463129666631876772399078279466946940226195144221880887989243426770021953083996245052709443288655338339664621219843
  | 0, 0, 139 => 9720116058426233158301878928915399890550279150617677631585211217326752598279300630068851593868889406020309009208802639214861656376121389412441510869577289941477121451833150366613148945348284457172995
  | 0, 0, 149 => 309539107730433914674399164046335058694423876927315717129422923869827837470288560999271472418270195726683434984302980254713853013184969142818953738582548325954979908820994
  | 0, 0, 157 => 1083048810729030136365645252995276474036558624216724035607658777607806489280419414893314371030039420111878931890200896520346394504272398206606348853734555652
  | 0, 0, 163 => 3085244495664390186629469482358406535830274443382412636968023506196273125683934262410726952692678320628062990515144440805411322496672127000578
  | 0, 0, 167 => 1548489290020260072816092145889915784289063050148457636311742637519917537166757147782725950425832419364185852146601745418905058030342808031236
  | 0, 0, 173 => 5501339082131063745855711431906778768272632072735352157784009061258363949391567069225812857540532976420840976613986440783339522
  | 0, 0, 179 => 19544682608806959309714229257623604010363884188822273011156794804723097870498974673722687098526538737506922807301
  | 0, 0, 191 => 69436661252122135182683666003437616774308674665421312742051239186664518166585553388733729069604866
  | 0, 0, 193 => 138864455286638792972597165947716740716115513072575773956044447949149308505309067356001198827646983
  | 0, 0, 197 => 69436661252122135182683666003437616774308674665421312742051239186664518147242729898606120812683266
  | 0, 0, 199 => 139398452046116343729605708016379441896849189141518038782713406438676670625534958561114164006760452
  | 0, 0, 211 => 491626376090265235351698365858755867646373117163844713610089963684716018425054633986
  | 0, 0, 223 => 246690428914079283431980663570979659603823365181590933512122361012122918974810243075
  | 0, 0, 239 => 876413879213984250844064601925057393913117454033781037911639098925058
  | 0, 0, 241 => 876413879213981185852891526295007516555862934642826079820415742517250
  | 0, 0, 251 => 1773778322527094911954259151242258971894592134348856608679922544160771
  | 0, 0, 263 => 4670456750444794193013341370389202989428796593919500290
  | 0, 0, 269 => 3113647576974126417143055761669735141103752246119116803
  | 0, 0, 271 => 3113659268987225148107440686272600951845308729855078404
  | 0, 0, 277 => 3113653422980681269013638606548685500706949014416277508
  | 0, 0, 281 => 3113647576974120886225040702852967047371453670040809475
  | 0, 0, 283 => 6298733262704004085813207579302856328547654377607798786
  | 0, 0, 293 => 16592795583551357882659762915939449319427
  | 0, 0, 307 => 11061939876054960198488898785994238337026
  | 0, 0, 313 => 11061919106867448390417993546983722196994
  | 0, 0, 317 => 27654633560780313369407588212027729391619
  | 0, 0, 331 => 11061939876054882600564004912013717544962
  | 0, 0, 347 => 16592795583551357882659762916215417778180
  | 0, 0, 349 => 11061919106867448390417993546983722196994
  | 0, 0, 353 => 11061898337680014553338934610130675441666
  | 0, 0, 359 => 79841202314612064096362498
  | 0, 0, 373 => 39299757537776244942733319
  | 0, 0, 383 => 79524803759133897960202242
  | 0, 0, 397 => 39299757537776246016462856
  | 0, 0, 409 => 98239540977261847381811202
  | 0, 0, 419 => 39299757537776240580636675
  | 0, 0, 421 => 39299831324752675005280261
  | 0, 0, 431 => 39299757537776240580636675
  | 0, 0, 433 => 39299831324752816739201033
  | 0, 0, 439 => 79803422229264652374384642
  | 0, 0, 443 => 78920340848763633419427842
  | 0, 0, 449 => 58949451839223449250439170
  | 0, 0, 457 => 138134093025670510053957634
  | 0, 0, 461 => 58949451839223449250439170
  | 0, 0, 463 => 59256412578420478808170498
  | 0, 0, 479 => 39299757537776311481155589
  | 0, 0, 487 => 39299757537776241671172100
  | 0, 0, 491 => 58949451839223449250439170
  | 0, 0, 499 => 39299905111728968769744900
  | _, _, _ => 0

private def modulus (d b r i j w : ℕ) := codes d b r / 64^(8*w+2*i+j) % 64
private def t₀ (d b r : ℕ) := trial 128 (mNum d b r) (coeff d b r)
private def y₀ (d b r : ℕ) := (mNum d b r * t₀ d b r + 1) / coeff d b r
private def count (d b r : ℕ) := 10^21/(mBase d b r * coeff d b r) + 1
private def tailProduct (d b r j : ℕ) := t₀ d b r + coeff d b r * j
private def tailSum (d b r j : ℕ) := y₀ d b r + mNum d b r * j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ row ∈ rows,
    let r := row.1
    let d := row.2.1
    let b := row.2.2
    ∀ w ∈ range (count d b r), ∀ i ∈ range 4, ∀ j ∈ range 2, j ≤ i → i+j ≤ 3 →
      let m := modulus d b r i j w
      0 < m ∧ impossible m (tailProduct d b r w) (tailSum d b r w) i j = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rowData : ∀ row ∈ rows,
    let r := row.1
    let d := row.2.1
    let b := row.2.2
    17000000000 ≤ mBase d b r ∧ six r d 0 0 0 b 0 = 5 * coeff d b r ∧
    t₀ d b r < coeff d b r ∧ Nat.gcd (coeff d b r) (mNum d b r) = 1 ∧
    mNum d b r * t₀ d b r + 1 = coeff d b r * y₀ d b r ∧
    10^21 ≤ mBase d b r * tailProduct d b r (count d b r) := by decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {d b r w i j : ℕ} (hr : (r,d,b) ∈ rows) (hw : w < count d b r) (p q : ℕ)
    (hij : i+j ≤ 3) (hji : j ≤ i)
    (ht : tailProduct d b r w = p^(i+1)*q^(j+1))
    (hy : tailSum d b r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table (r,d,b) hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := modulus d b r i j w
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {d b r t y : ℕ} (hr : (r,d,b) ∈ rows)
    (hs : mBase d b r * t < 10^21) (he : mNum d b r * t + 1 = coeff d b r * y) :
    ∃ j < count d b r, tailProduct d b r j = t ∧ tailSum d b r j = y := by
  have data := (rowData (r,d,b) hr).2.2
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : mNum d b r * t + 1 ≡ mNum d b r * t₀ d b r + 1 [MOD coeff d b r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff d b r
  have tr : tailProduct d b r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct d b r (count d b r) ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {d b r p q i j : ℕ} (hr : (r,d,b) ∈ rows)
    (hp : 112 ≤ p) (hcp : p ≤ q)
    (hs : mBase d b r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum d b r * (p^(i+1)*q^(j+1)) + 1 = coeff d b r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 3 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 6 ≤ i+1+(j+1))).trans low
    have lowM : 17000000000 ≤ mBase d b r := (rowData (r,d,b) hr).1
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 6).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private theorem lower {r d e f a b c p q i j : ℕ}
    (hr : r.Prime) (rl : 69 ≤ r) (ru : r ≤ 499)
    (hp : 112 ≤ p) (hpr : r+2 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 2800000)
    (hs : base r * factor r d e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six r d e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r d e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r d e f a b c * y) = 30 * (num r * factor r d e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six r d e f a b c * y = 5*(num r * factor r d e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  have cap : factor r d e f a b c ≤ budget r := by
    have pos : 0 < r := by omega
    refine le_min hfac ((Nat.le_div_iff_mul_le (by unfold base B; positivity)).mpr ?_)
    have low : (r+2)^2 ≤ p^(i+1) * q^(j+1) := by
      rw [sq]
      exact Nat.mul_le_mul (hpr.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
        ((hpr.trans hcp).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    rw [← mul_assoc, mul_comm _ (base r)]
    exact (Nat.mul_le_mul_left _ low).trans hs.le
  obtain ⟨rfl,rfl,rfl,rfl,h6⟩ := larger hr rl ru cap hw hs
  rw [show factor r d 0 0 0 b 0 = 13^d * 67^b by simp [factor]] at hs claim
  have key : six r d 0 0 0 b 0 = 5 * coeff d b r := (rowData (r,d,b) h6).2.1
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*67^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 69 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r d e f a b c : ℕ) : core r d e f a b c = base r * factor r d e f a b c := by
  unfold core base B factor; ring

private theorem core_dvd {r d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core r d e f a b c ∣ core r d' e' f' a' b' c' := by
  unfold core
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (dvd_refl _) (pow_dvd_pow _ (Nat.succ_le_succ hd))) (pow_dvd_pow _ (Nat.succ_le_succ he)))
    (pow_dvd_pow _ (Nat.succ_le_succ hf))) (pow_dvd_pow _ (Nat.succ_le_succ ha)))
    (pow_dvd_pow _ (Nat.succ_le_succ hb))) (pow_dvd_pow _ (Nat.succ_le_succ hc))

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 69 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 43 (a+1) * geom 67 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 67 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)*67^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*43^(a+1)) (67^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)) (43^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (23^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)) (19^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) (13^(d+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5)]
  rw [geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 19),
    geom_eq (by decide : Nat.Prime 23), geom_eq (by decide : Nat.Prime 43),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 69 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 69 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core r d e f a b c).Coprime p := by
  have hh := coprime_base rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- A geometric sum is at most h/(h-1) times its largest term for p ≥ h.
private theorem geometric {p h : ℕ} (lo : 1 ≤ h) (hp : h ≤ p) (e : ℕ) :
    (h-1) * geom p e ≤ h * p^e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, mul_add]
    have t : h * p^e ≤ p^(e+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hp
    have eq : h * p^(e+1) = p^(e+1) + (h-1)*p^(e+1) := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ lo)]
    rw [eq]; exact Nat.add_le_add_right (ih.trans t) _

private theorem ratio {a b m n c d u v : ℕ} (h : a*m ≤ b*n) (k : c*u ≤ d*v) :
    (a*c)*(m*u) ≤ (b*d)*(n*v) := by
  rw [mul_mul_mul_comm a c m u, mul_mul_mul_comm b d n v]
  exact Nat.mul_le_mul h k

private theorem cutoff {r d e f a b c p q i j z : ℕ} (hr : r.Prime) (rl : 69 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q)
    (he : ∑ x ∈ (core r d e f a b c * p^(i+1) * q^(j+1)).divisors, x =
      2*(core r d e f a b c * p^(i+1) * q^(j+1)) + (z+1)) : r ≤ 499 := by
  by_contra! hh
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
    core_sum hr rl] at he
  have h₀ : 15*24 ≤ 24*(3*5) := by decide
  have h₁ := ratio h₀ (geometric (by decide : 1 ≤ 13) le_rfl (d+1))
  have h₂ := ratio h₁ (geometric (by decide : 1 ≤ 19) le_rfl (e+1))
  have h₃ := ratio h₂ (geometric (by decide : 1 ≤ 23) le_rfl (f+1))
  have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 43) le_rfl (a+1))
  have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 67) le_rfl (b+1))
  have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 500) (by omega : 500 ≤ r) (c+1))
  have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 500) (by omega : 500 ≤ p) (i+1))
  have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 500) (by omega : 500 ≤ q) (j+1))
  rw [he] at h₈
  unfold core at h₈
  omega

private theorem prime_bound {r d e f a b c p q i j : ℕ}
    (rl : 69 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    112 ≤ p ∧ 3200000000000 ≤ base r * p := by
  by_cases large : 115 ≤ r
  · exact ⟨by omega, le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*67) large) (by omega : 117 ≤ p))⟩
  have dv := core_dvd (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  have tab : ∀ x ∈ Finset.Ico 69 115, Nat.Prime x →
      x = 71 ∨ x = 73 ∨ x = 79 ∨ x = 83 ∨ x = 89 ∨ x = 97 ∨ x = 101 ∨ x = 103 ∨ x = 107 ∨ x = 109 ∨ x = 113 := by decide +kernel
  unfold base B
  rcases tab r (Finset.mem_Ico.mpr ⟨rl,by omega⟩) hrp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem bounds {r p q k : ℕ} (bp : 3200000000000 ≤ base r * p) (hq : 112 ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 2800000 ∧ q ≤ 400000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  have ht := ql.trans_lt high
  omega

private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (rl : 69 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  let k := factor r d e f a b c * p^i * q^j
  let n := core r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  obtain ⟨pl,bp⟩ := prime_bound (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) rl hr hp hq hp₀ hd
  obtain ⟨ku, qu⟩ := bounds bp (pl.trans hlt.le) kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r d e f a b c ≤ 2800000 := by
    have dv : factor r d e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have ru := cutoff hr rl hp hq hp₀ hlt excess
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core r d e f a b c).divisors, x), mul_assoc (core r d e f a b c)] at excess
    rw [mul_assoc (core r d e f a b c), core_split] at hs
    rw [calc_sum hr rl, core_split] at excess
    exact lower hr rl ru pl hp₀ hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 67 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
        ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 43 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 67 := by decide
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (Odd.mul (by decide : Odd B) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr rl]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hr rl ru kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base r*p*q*k := nk ▸ hw.pos
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd pos dv)⟩
    have sub : ({1,3,5,15} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
    n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,true) :: L) xs) :
    ∃ ys, xs = (p,1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show 1 = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,false) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private abbrev slots : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(43,1,false),(67,1,false)]

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.Branch4367

open OMA.Branch4367

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  change closes slots 69 3
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨r,h⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨rl, _, hr, _, hh, hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨f, _, rfl, hx₅⟩ := free_slot hx₄
  obtain ⟨a, _, rfl, hx₆⟩ := free_slot hx₅
  obtain ⟨b, _, rfl, hx₇⟩ := free_slot hx₆
  obtain rfl := List.forall₂_nil_left_iff.mp hx₇
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hr rl hp hq hp₀ (by omega)
    (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd
