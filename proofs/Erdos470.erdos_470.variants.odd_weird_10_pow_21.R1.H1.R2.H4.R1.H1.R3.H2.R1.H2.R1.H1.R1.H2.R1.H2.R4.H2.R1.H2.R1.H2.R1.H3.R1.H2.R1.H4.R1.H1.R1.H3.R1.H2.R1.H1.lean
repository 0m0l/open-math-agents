import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic

-- Credit: @para1lel
/- The prefix 3,5,13,19,23,31 followed by a prime at least 99

This adapts the interval and congruence arguments of @para1lel for the 61
and 43-71 branches, based on Fang, arXiv:2207.12906. The unconstrained 103
case uses a separate three-prime sieve: working modulo the divisor sum of
the core leaves only twenty candidates for the whole remaining product.
-/
namespace OMA.Bridge99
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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31]

private theorem seed_cover : Covers seed.toFinset 110 := by
  have cert : (List.range 49).all (fun i => possible seed (i+31)) = true := by decide +kernel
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
    (grow : growth 110 (extra P) = true) (hs : n ≤ 110 + (extra P).sum) :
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

private abbrev B : ℕ := 2641665
private def base (s r : ℕ) := B * s * r

private abbrev Start (s : ℕ) := s = 101 ∨ s = 103 ∨ s = 109

private theorem start_bounds {s : ℕ} (hs : Start s) : 101 ≤ s ∧ s ≤ 109 ∧ s.Prime := by
  rcases hs with rfl|rfl|rfl <;> decide +kernel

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
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {s r p : ℕ} (hs : Start s) (rl : s+2 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base s r).Coprime p := by
  obtain ⟨sl, su, sp⟩ := start_bounds hs
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover {s : ℕ} (hs : Start s) : Covers (B*s).properDivisors 246000000 := by
  apply cover_checked (P := [3,5,13,19,23,31,s])
  all_goals rcases hs with rfl|rfl|rfl <;> decide +kernel

private theorem prefix_cover {s r : ℕ} (hs : Start s) (hr : r.Prime) (rl : s+2 ≤ r) (ru : r ≤ 19000) :
    Covers (base s r).properDivisors (245000000*r) := by
  obtain ⟨sl, su, sp⟩ := start_bounds hs
  have hc : (B*s).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*s).properDivisors, x ∣ B*s := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover hs).scale (first_cover hs) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {s r p q : ℕ} (hs : Start s) (hr : r.Prime) (rl : s+2 ≤ r)
    (ru : r ≤ 19000) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base s r*p*q).properDivisors (2*base s r*p + 31) := by
  let M := base s r
  have mp : 0 < M := by rcases hs with rfl|rfl|rfl <;> unfold M base B <;> omega
  have hcov := prefix_cover hs hr rl ru
  have cp := coprime_base hs rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hs rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((245000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by rcases hs with rfl|rfl|rfl <;> unfold M base B <;> omega)
  have bound' := Nat.mul_le_mul_left (245000000*r-31) hlt.le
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 2000000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 57 < k
  · let A := seed.toFinset ∪ ([39,57] : List ℕ).toFinset
    let L : List ℕ := [65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705, 4485, 5681, 6045, 6555, 7657, 8835, 9269, 10695, 13547, 17043, 22971, 27807, 28405, 38285, 40641, 46345, 67735, 85215, 114855, 139035, 176111, 203205, 528333, 880555]
    have init : Covers A 206 := extend_list (L := [39,57]) seed_cover (by decide) (by decide) (by decide)
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 57) d h).trans_lt hgt
    have sup : k + 101 ≤ 206 + L.sum := le_trans (by omega : k + 101 ≤ 2000101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B
  · have tab : ∀ i ∈ range 58, i.Coprime 15 → i ∣ B → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 31 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 23, 31, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 23, 31, 39]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 57]
      have cert : (List.range 23).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬23 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57]
      have cert : (List.range 31).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬31 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover : Covers B.properDivisors 2000000 := cover_checked (P := [3,5,13,19,23,31])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k s r p q : ℕ} (hs : Start s) (hr : r.Prime) (rl : s+2 ≤ r) (ru : r ≤ 19000) (kp : 0 < k)
    (ku : k ≤ 2000000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base s r*p*k) :
    ∃ T ⊆ (base s r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hs hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base s r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base s r*p*q*k := by
    have h : B < base s r := by rcases hs with rfl|rfl|rfl <;> unfold base B <;> omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base s r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 23000000000
  · have sub' : (base s r).properDivisors ⊆ (base s r*p*q*k).properDivisors := by
      have pos : 0 < base s r := by rcases hs with rfl|rfl|rfl <;> unfold base B <;> omega
      have dt : base s r ∣ base s r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hs hr rl ru).mono sub') z lo (by omega)
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base s r)*p := Nat.le_of_mul_le_mul_right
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

private def factor (s r d e f a b c : ℕ) := 13^d * 19^e * 23^f * 31^a * s^b * r^c
private def six (s r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom s (b+1) * geom r (c+1)
private def coeff (s r : ℕ) := 224 * 24 * 32 * (1+s) * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (s r : ℕ) := 176111 * s * r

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

private def pair101_103 : ℕ → ℕ
  | 103 => 84014328557
  | 1339 => 993894235745
  | 1957 => 10580986235135
  | 2369 => 1397185170331
  | 3193 => 4132101108083
  | 10403 => 455646151657
  | 17407 => 22349439717029
  | 25441 => 6421676189243
  | 30797 => 2963384109127
  | 37183 => 35749447493861
  | 41509 => 58234919506559
  | 45011 => 393666554557273
  | 54487 => 49349292506909
  | 60667 => 527216722790945
  | 73439 => 66798472900357
  | 135239 => 44688644194381
  | 197657 => 1542816104102803
  | 226291 => 336754934459129
  | 239269 => 182127759369215
  | 322493 => 104047889168887
  | 330733 => 277438325824871
  | 400361 => 292292177510563
  | 483379 => 677269024767545
  | 539617 => 469835378471099
  | 585143 => 535795665927805
  | 706477 => 422275251180071
  | 708331 => 1028029146113873
  | 788671 => 3218629906386341
  | 855209 => 1554626402074723
  | 954707 => 1278346899721561
  | 1035253 => 1070488999373327
  | 1050703 => 1397933047751477
  | 1092727 => 951212633750333
  | 1152673 => 2031819069312635
  | 1253201 => 1497645946167019
  | 1395341 => 12309164244495271
  | 1689097 => 1405872881688899
  | 1758107 => 2158703837974849
  | _ => 0

private def pair101_107 : ℕ → ℕ
  | 13 => 19648697779
  | 19 => 53540267629
  | 23 => 13196580353
  | 31 => 40076386057
  | 101 => 87823827659
  | 169 => 55813471423
  | 247 => 479193589729
  | 299 => 432160509125
  | 361 => 409916280703
  | 403 => 216986863597
  | 437 => 1762287709211
  | 529 => 782500065703
  | 589 => 1755500186611
  | 713 => 1063472823263
  | 1313 => 832403734583
  | 1919 => 4495533267305
  | 2197 => 1975295750395
  | 2323 => 3965118963565
  | 3131 => 5598322590677
  | 3211 => 2997402164773
  | 3887 => 1418330663321
  | 4693 => 4362553892539
  | 5239 => 325592031073
  | 5681 => 9185295080135
  | 6859 => 17422000265317
  | 6877 => 2731248408451
  | 7657 => 60273261527551
  | 8303 => 15797705417945
  | 9269 => 5241312197915
  | 10051 => 5729290535581
  | 10201 => 17575286426479
  | 11191 => 4430218843297
  | 11449 => 17393981846863
  | 12167 => 12799346173169
  | 13547 => 80180558739461
  | 16399 => 6587289660793
  | 17069 => 27571258567763
  | 24947 => 151821200903117
  | 28561 => 12798217726759
  | 29791 => 35455660909897
  | 30199 => 36317901657313
  | 36461 => 10933689935891
  | 40703 => 42533760808169
  | 41743 => 322108335986809
  | 44137 => 56909799667327
  | 50531 => 87076909224125
  | 53429 => 36392825183003
  | 59489 => 77672660300663
  | 61009 => 53427350478823
  | 68107 => 118788976649125
  | 72013 => 1319515872499
  | 73853 => 110857369816355
  | 89167 => 781269004864441
  | 89401 => 133608376910287
  | 99541 => 147503155708219
  | 107939 => 202540190316797
  | 120497 => 73418013630791
  | 130321 => 132988052538535
  | 130663 => 195144147900625
  | 132613 => 25784840347243
  | 145483 => 170647195692517
  | 148837 => 116509330888651
  | 157757 => 1120979476552931
  | 158171 => 225905917025141
  | 176111 => 745814275579193
  | 190969 => 254130643036303
  | 193819 => 148472865262261
  | 212629 => 738686979946747
  | 213187 => 288039660250141
  | 217531 => 321431755928917
  | 221897 => 324823042041311
  | 231173 => 547204209393515
  | 234623 => 414375570853481
  | 257393 => 356347439974919
  | 263327 => 423020906905481
  | 311581 => 98689798945219
  | 316231 => 368611844999857
  | 324311 => 481532774918849
  | 354919 => 174787013694673
  | 371293 => 153511236048643
  | 377177 => 105952759385327
  | 387283 => 533107023871789
  | 392587 => 483611845795621
  | 473993 => 606605884154015
  | 529139 => 541147353052493
  | 542659 => 4172412360889117
  | 566029 => 380819841401011
  | 573781 => 798454686224827
  | 656903 => 1056872177919857
  | 685193 => 381180737158559
  | 692759 => 3175385038944257
  | 694577 => 682881018418631
  | 773357 => 30845035452563
  | 793117 => 706647530139331
  | 838603 => 525840997488997
  | 885391 => 195702024602617
  | 936169 => 1659844321396927
  | 960089 => 8433601768844783
  | 1015151 => 742535390816729
  | 1130291 => 896514436858253
  | 1156349 => 97488897184163
  | 1159171 => 965359385879389
  | 1162213 => 1748621845640779
  | 1225043 => 337295526479789
  | 1228867 => 1886189666458525
  | 1294033 => 8647459908857191
  | 1368247 => 3718985004607681
  | 1403207 => 1293012214083761
  | 1566461 => 2666932954072355
  | 1656299 => 2443043523769733
  | 1694173 => 1356019441235587
  | 1698619 => 33093696571093
  | 1723969 => 2382172365308503
  | 1891279 => 335726348674873
  | 1934881 => 554774222268727
  | _ => 0

private def pair109_113 : ℕ → ℕ
  | 1442897 => 2581024081741141
  | _ => 0

private def pair109_127 : ℕ → ℕ
  | 13 => 9602424151
  | 23 => 21317258701
  | 31 => 20994156853
  | 109 => 8071183927
  | 127 => 26042944789
  | 169 => 35075479027
  | 299 => 166928487617
  | 361 => 466293987763
  | 403 => 744584354761
  | 529 => 261805935547
  | 713 => 80298189971
  | 1417 => 1297623147091
  | 1651 => 662921484073
  | 2197 => 2259373207039
  | 2507 => 4641193141985
  | 2921 => 6931384529843
  | 3379 => 1678743199465
  | 3887 => 9258274735749
  | 3937 => 956631875659
  | 4693 => 1418578350271
  | 5239 => 4228890009517
  | 6859 => 14217714037729
  | 6877 => 4605037478119
  | 8303 => 12200728049861
  | 9269 => 16839950999327
  | 11191 => 5702128428013
  | 12167 => 5384394396669
  | 13843 => 19831938688585
  | 16129 => 29863433431147
  | 16399 => 25949172830437
  | 18421 => 21646884238303
  | 21463 => 18862652354701
  | 28561 => 21340111902523
  | 29791 => 40879495000693
  | 32591 => 61731772397861
  | 37973 => 35703200663231
  | 39349 => 27469999828639
  | 43927 => 75312015181645
  | 45847 => 98540209818829
  | 50531 => 27892506151513
  | 51181 => 21631764068023
  | 57661 => 52037444285383
  | 61009 => 105228774266107
  | 67183 => 140305835185861
  | 68107 => 48532822529569
  | 77717 => 60738161936639
  | 89167 => 206232413452837
  | 89401 => 146154007860163
  | 90551 => 165374923057133
  | 107939 => 143808671331737
  | 120497 => 281112865756379
  | 145483 => 232615949409121
  | 157757 => 216535282020039
  | 158171 => 285786299676593
  | 179959 => 6869105640493
  | 190969 => 257501836925827
  | 209677 => 476507056632919
  | 212629 => 389165969853439
  | 213187 => 331855514977849
  | 239473 => 327045878586523
  | 257393 => 334795970566811
  | 279019 => 203817020789377
  | 318389 => 690892037353631
  | 370967 => 591882139933389
  | 371293 => 129701290695271
  | 377177 => 99856565934179
  | 387283 => 866395372452361
  | 423683 => 329138928582521
  | 429133 => 906064978579351
  | 493649 => 85900316776187
  | 499999 => 482488491728437
  | 511537 => 865516183097947
  | 571051 => 809574764254273
  | 596011 => 1323162164432833
  | 656903 => 1046959053198461
  | 665353 => 280976129122771
  | 685193 => 1504976989924691
  | 747631 => 704522736607429
  | 749593 => 1381900969703971
  | 793117 => 1014663736549159
  | 871093 => 243688834313119
  | 873379 => 1298163333401497
  | 885391 => 342126748865893
  | 905027 => 1580400917795513
  | 1010321 => 1845930562143803
  | 1054481 => 1892656872334523
  | 1159171 => 1611479128507513
  | 1162213 => 1290513958510351
  | 1177163 => 249607572172001
  | 1219819 => 1162631017415041
  | 1326203 => 848312142727121
  | 1403207 => 649704004050109
  | 1421257 => 3277685383013779
  | 1545209 => 3623275042626947
  | 1566461 => 3634443202324103
  | 1758061 => 1547909068485943
  | 1787491 => 3033301841295193
  | 1891279 => 2742874917183397
  | _ => 0

private def pair109_131 : ℕ → ℕ
  | 13 => 13501079267
  | 19 => 1566383933
  | 23 => 47973109777
  | 31 => 32169245081
  | 109 => 205101115715
  | 131 => 21736756141
  | 169 => 94709968559
  | 247 => 151765262321
  | 299 => 348393073429
  | 361 => 692810558831
  | 403 => 959037360317
  | 437 => 607467555787
  | 529 => 537393086999
  | 589 => 986721476387
  | 713 => 738053989327
  | 1417 => 83102526095
  | 1703 => 4049074338337
  | 2071 => 1461836863505
  | 2197 => 3984594632363
  | 2489 => 1286009017663
  | 2507 => 4081493266357
  | 3013 => 3101467496667
  | 3211 => 5254922945141
  | 3379 => 6920476226141
  | 3887 => 526460456233
  | 4061 => 8893040794291
  | 4693 => 256995870827
  | 5239 => 762020319089
  | 5681 => 5619292326199
  | 6859 => 8728330461365
  | 6877 => 13331151347123
  | 7657 => 16059146154479
  | 8303 => 4844552830057
  | 9269 => 2657313157579
  | 10051 => 5410939674221
  | 11191 => 21761517123761
  | 12167 => 20631422111233
  | 13547 => 8094785178709
  | 14279 => 3295378896961
  | 16399 => 11367818981129
  | 17161 => 22815687443471
  | 18421 => 32057827054091
  | 22139 => 47479616530789
  | 26923 => 52269527159573
  | 28561 => 64084230050711
  | 29791 => 54209274782681
  | 32357 => 1811562896251
  | 32591 => 60814353908809
  | 39169 => 16976287998599
  | 39349 => 61791011918795
  | 41743 => 96833827596809
  | 43927 => 83078758341521
  | 47291 => 71934006490021
  | 47633 => 324404932414999
  | 50531 => 21185327787661
  | 52793 => 52629806990527
  | 57247 => 26335864401689
  | 57661 => 108668982026771
  | 61009 => 24568434578519
  | 64201 => 321005569439183
  | 68107 => 79347281449973
  | 69299 => 172264231640029
  | 73853 => 161446220213587
  | 77159 => 156023614490977
  | 77717 => 187463321149483
  | 89167 => 223831880110409
  | 89401 => 89369635169471
  | 93403 => 171914534860997
  | 99541 => 125466506661611
  | 107939 => 253257409288909
  | 120497 => 98838466313143
  | 130321 => 175483041416471
  | 130663 => 78847947644897
  | 145483 => 169261551281717
  | 157757 => 11117438259475
  | 158171 => 298051995260101
  | 176111 => 280291592406121
  | 185627 => 105311310632965
  | 190969 => 86564055922559
  | 212629 => 359154093586091
  | 213187 => 476251237220333
  | 223093 => 448817892667787
  | 231173 => 191155233301531
  | 239473 => 488562205326455
  | 257393 => 294810965762167
  | 271301 => 1059556319322331
  | 287807 => 718622025187513
  | 311581 => 185791388918771
  | 326059 => 677629142582165
  | 328417 => 531678209922407
  | 349999 => 624775466489129
  | 371293 => 395295848535347
  | 377177 => 715585630733023
  | 387283 => 694658953687037
  | 394703 => 60325222145737
  | 420641 => 272311960842151
  | 423683 => 30912100721197
  | 442649 => 356940363122335
  | 509197 => 123607181366243
  | 511537 => 590218844525879
  | 531991 => 662786074689041
  | 542659 => 450407577548525
  | 566029 => 461766682190819
  | 571051 => 1193889086380181
  | 614783 => 699385078006777
  | 619229 => 2310317784623539
  | 656903 => 1156523597559937
  | 685193 => 951597649090447
  | 686309 => 750426523098619
  | 744211 => 878872805674301
  | 747631 => 7675345092936809
  | 749593 => 1773454678573727
  | 793117 => 1428395402455283
  | 834613 => 7865128024564427
  | 885391 => 126647160163721
  | 898529 => 192209038070887
  | 900887 => 82817507100433
  | 905027 => 1541601290454637
  | 960089 => 752949446484703
  | 1003067 => 1372749925669
  | 1010321 => 1299184234387927
  | 1087693 => 1516957933634467
  | 1095559 => 672231409980929
  | 1159171 => 1939947301604141
  | 1162213 => 1379027818838267
  | 1214239 => 854022417901529
  | 1219819 => 2537998666012373
  | 1294033 => 159707161658327
  | 1316681 => 1755328941199951
  | 1326203 => 3072885273206629
  | 1403207 => 515978019452353
  | 1466021 => 3630831118120891
  | 1476623 => 3227434826930569
  | 1566461 => 402551350402771
  | 1593877 => 3028385062553643
  | 1694173 => 1679745296329907
  | 1698619 => 769319506089509
  | 1774657 => 2691239123028359
  | 1787491 => 370551049537421
  | 1870549 => 1660267283882219
  | 1891279 => 3565044452123849
  | _ => 0

private def pair109_137 : ℕ → ℕ
  | 137 => 302216499589
  | 1781 => 3430087303513
  | 2603 => 6288477039367
  | 3151 => 3931944480963
  | 4247 => 9139448661979
  | 14933 => 6002284574329
  | 23153 => 21449954076541
  | 33839 => 75046046803555
  | 40963 => 70648311059471
  | 49457 => 61231967891389
  | 55211 => 85009420580743
  | 59869 => 155346169858193
  | 72473 => 187261143016501
  | 80693 => 141659063185945
  | 97681 => 234798525900893
  | 194129 => 373124013807901
  | 283727 => 2360965384861891
  | 300989 => 199921000405297
  | 343459 => 402292813189103
  | 439907 => 293723381353519
  | 462923 => 1124450865328999
  | 532519 => 1047939202153867
  | 642941 => 200411772899953
  | 717743 => 1044813202755811
  | 778297 => 112046465005973
  | 939683 => 369198342200047
  | 942149 => 955246883570377
  | 1049009 => 1669228476278653
  | 1137511 => 1932306031837003
  | 1269853 => 883920138328721
  | 1376987 => 1276365310894999
  | 1533167 => 454246837257379
  | 1666879 => 923756944718227
  | 1855939 => 4700630605956623
  | _ => 0

private def pair109_139 : ℕ → ℕ
  | 13 => 14966271643
  | 19 => 37307686021
  | 23 => 60018247033
  | 31 => 11695706689
  | 109 => 94636793851
  | 169 => 330973648711
  | 247 => 592414619737
  | 299 => 84779123741
  | 361 => 792505562119
  | 403 => 701950581253
  | 437 => 586130216387
  | 529 => 1159894495471
  | 589 => 368833710811
  | 713 => 300756893543
  | 1417 => 2249423492647
  | 2071 => 976250793337
  | 2197 => 552697891747
  | 2507 => 5366216907197
  | 3211 => 3760312646269
  | 3379 => 4475621656741
  | 3887 => 1345131851857
  | 4693 => 5372590238563
  | 5239 => 11752331576281
  | 5681 => 8785934338319
  | 6859 => 6225871340221
  | 6877 => 3452951116267
  | 7657 => 8263393737607
  | 8303 => 4225062039953
  | 9269 => 12637760326211
  | 10051 => 24563031539509
  | 11191 => 4286156308249
  | 12167 => 15620381574377
  | 13547 => 29043107323037
  | 16399 => 960288552241
  | 18421 => 30828358053379
  | 19321 => 43627966547479
  | 26923 => 1737662458909
  | 28561 => 42246797598319
  | 29791 => 36327213944449
  | 32591 => 23629935737969
  | 39349 => 82281007334851
  | 41743 => 43526514653233
  | 43927 => 73072179747577
  | 47633 => 69400262735087
  | 50531 => 19466868296789
  | 57661 => 81523914175819
  | 61009 => 32504363650351
  | 64201 => 108648931475047
  | 68107 => 169491863357437
  | 73853 => 25249890149003
  | 77717 => 202353080602787
  | 89167 => 129334260748657
  | 89401 => 103214218521559
  | 99541 => 62480057891299
  | 107939 => 74632471122581
  | 120497 => 98974867010447
  | 130321 => 6116117277679
  | 130663 => 4094017653193
  | 145483 => 363340370906173
  | 157757 => 47674216399947
  | 158171 => 349880988702029
  | 176111 => 242344420437809
  | 190969 => 375274143759511
  | 212629 => 332439485184931
  | 213187 => 86977982309557
  | 231173 => 570403758050963
  | 239473 => 83390078145103
  | 251173 => 9825017295283
  | 257393 => 75719376054863
  | 311581 => 638147494826539
  | 349999 => 99555127736401
  | 367099 => 26005092567661
  | 371293 => 116266706713963
  | 377177 => 359232200427767
  | 387283 => 69212619637573
  | 423683 => 34248572233973
  | 444383 => 884825345321473
  | 511537 => 28731704088847
  | 542659 => 351760017918901
  | 566029 => 870784264092571
  | 571051 => 611916567889309
  | 598951 => 174430385785609
  | 619229 => 981851803263467
  | 656903 => 1483632959714153
  | 685193 => 1530341931457063
  | 747631 => 1158153632233873
  | 749593 => 1331690619182263
  | 793117 => 377681507645227
  | 834613 => 1875970227235267
  | 885391 => 266467288444849
  | 905027 => 1137468747826997
  | 960089 => 1471918975681271
  | 1010321 => 2130419455117679
  | 1095559 => 843314415684841
  | 1159171 => 1533485560035829
  | 1162213 => 837206630973043
  | 1219819 => 1481031686493661
  | 1294033 => 691221480173743
  | 1326203 => 955983420195053
  | 1403207 => 2942585724154537
  | 1476623 => 2730383482533713
  | 1566461 => 1299290702779019
  | 1694173 => 605400002715883
  | 1698619 => 3957194855007661
  | 1787491 => 3654988980190549
  | 1891279 => 2595513892884721
  | _ => 0

private def pair109_149 : ℕ → ℕ
  | 13 => 21780975173
  | 19 => 48497711771
  | 23 => 46567258663
  | 31 => 45946934879
  | 109 => 30138284261
  | 169 => 356475863321
  | 247 => 554869015367
  | 299 => 577128514051
  | 361 => 841382354009
  | 403 => 305049510683
  | 437 => 125342363677
  | 529 => 6405869681
  | 589 => 375612327941
  | 713 => 1792541444473
  | 1417 => 1117609725497
  | 2071 => 4901092467239
  | 2197 => 2873373062717
  | 2507 => 1892616798307
  | 3211 => 414960637859
  | 3379 => 3483567070331
  | 3887 => 2409015694927
  | 4693 => 10210338221693
  | 5239 => 2655794075591
  | 5681 => 11380684584529
  | 6859 => 12071283283811
  | 6877 => 18293246088437
  | 7657 => 17610830996057
  | 8303 => 20721552448783
  | 9269 => 13475132955421
  | 10051 => 5103487608299
  | 11191 => 14184917832839
  | 12167 => 11599532376247
  | 13547 => 37871251879267
  | 16399 => 39621650935151
  | 18421 => 34666803810269
  | 22201 => 17603766621449
  | 26923 => 62399364723203
  | 28561 => 14197285524209
  | 29791 => 68658414673439
  | 32591 => 70580516245039
  | 39349 => 52401824796701
  | 41743 => 39161559583343
  | 43927 => 20210282181287
  | 47633 => 10475166118513
  | 50531 => 117307009074379
  | 57661 => 79868064380309
  | 61009 => 102540806413361
  | 64201 => 108886458279929
  | 68107 => 71799858281507
  | 73853 => 57388356507733
  | 77717 => 105719687075197
  | 89167 => 70870024300847
  | 89401 => 104526060160649
  | 99541 => 68114412488189
  | 107939 => 28912887025291
  | 120497 => 138490464862417
  | 130321 => 354744694093169
  | 130663 => 40861882968023
  | 145483 => 233403958277603
  | 157757 => 400332932638357
  | 158171 => 445391991480019
  | 176111 => 34778706684559
  | 190969 => 291607424626121
  | 212629 => 99778372472381
  | 213187 => 70765310699627
  | 231173 => 308566295572813
  | 239473 => 553277198666513
  | 257393 => 41051971870993
  | 288613 => 253091861294573
  | 311581 => 157616875445429
  | 349999 => 952818974428751
  | 371293 => 414427020575093
  | 377177 => 15163646636137
  | 387283 => 1067600822691803
  | 421819 => 204583846531571
  | 423683 => 1046597000463403
  | 510623 => 907605584644063
  | 511537 => 1257087995165777
  | 542659 => 32724879362411
  | 566029 => 660101828698181
  | 571051 => 1469899940103299
  | 619229 => 172446853907701
  | 656903 => 274236007408183
  | 685193 => 78434659323193
  | 688231 => 513312299077079
  | 747631 => 2088841046975759
  | 749593 => 708080219578793
  | 793117 => 303561619791797
  | 834613 => 239532641435933
  | 885391 => 119500141325039
  | 905027 => 1408718607543787
  | 960089 => 323419820321641
  | 1010321 => 577042228110769
  | 1095559 => 2230657451645111
  | 1159171 => 2407704831583019
  | 1162213 => 3234136556356973
  | 1219819 => 1210561600098371
  | 1294033 => 996595331826353
  | 1326203 => 3178595418533683
  | 1403207 => 2910778572188407
  | 1476623 => 4178319019363423
  | 1566461 => 427375114425109
  | 1694173 => 1315412933185013
  | 1698619 => 1110616514054771
  | 1787491 => 1055321304712139
  | 1891279 => 3752829338880431
  | _ => 0

private def witness : ℕ → ℕ → ℕ → ℕ
  | 101, 103 => pair101_103
  | 101, 107 => pair101_107
  | 109, 113 => pair109_113
  | 109, 127 => pair109_127
  | 109, 131 => pair109_131
  | 109, 137 => pair109_137
  | 109, 139 => pair109_139
  | 109, 149 => pair109_149
  | _, _ => fun _ => 0

private def checkLast (s r d e f a : ℕ) : Prop :=
  ∀ b ∈ range 4, 13^d * 19^e * 23^f * 31^a * s^b ≤ 2000000 →
      ∀ c ∈ range 4, factor s r d e f a b c ≤ 2000000 →
      (((s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)) ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six s r d e f a b c)) (num s r * factor s r d e f a b c) (witness s r (factor s r d e f a b c))

private instance (s r d e f a : ℕ) : Decidable (checkLast s r d e f a) := by
  unfold checkLast; infer_instance

-- At each exponent stop if the partial cofactor already exceeds the bound.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {s r d e f a b c t y : ℕ} (hr : (s = 101 ∧ r = 103) ∨ (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 113) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 137) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149))
    (hm : factor s r d e f a b c ≤ 2000000)
    (he : num s r * factor s r d e f a b c * t + 1 = reduced (six s r d e f a b c) * y)
    (hl : base s r * factor s r d e f a b c * t < 10^21) :
    ((s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)) ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have sp : 0 < s := by omega
  have pos : 0 < r := by omega
  have fp : 0 < factor s r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor s r d e f a b c → n ≤ 2000000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd' : d < 6 := by
    by_contra! h
    have hh := low (13^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd hh (by decide)
  have he' : e < 5 := by
    by_contra! h
    have hh := low (19^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd hh (by decide)
  have hf' : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _)) _)) _)
    exact absurd hh (by decide)
  have ha' : a < 5 := by
    by_contra! h
    have hh := low (31^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _)) _)
    exact absurd hh (by decide)
  have hb' : b < 4 := by
    by_contra! h
    have hh := low (s^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s h) _) _)
    have := Nat.pow_le_pow_left (by omega : 101 ≤ s) 4
    omega
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 97 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 5, 13^d * 19^e ≤ 2000000 →
      ∀ f ∈ range 5, 13^d * 19^e * 23^f ≤ 2000000 →
      ∀ a ∈ range 5, 13^d * 19^e * 23^f * 31^a ≤ 2000000 →
      checkLast s r d e f a := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  unfold checkLast at tab
  refine (tab d (mem_range.mpr hd') e (mem_range.mpr he') (low _ ?_)
    f (mem_range.mpr hf') (low _ ?_) a (mem_range.mpr ha') (low _ ?_)
    b (mem_range.mpr hb') (low _ ?_) c (mem_range.mpr hc') hm).resolve_right ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..
  intro bad
  have hbase : 15*num s r = base s r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- The remaining three-prime product for 103 squared has just twenty
-- candidates. The least prime r divides it, and either r² also divides it
-- or (r+1) divides the corresponding divisor sum.
private def T (j : ℕ) := 372715393 + 1842978816 * j
private def U (j : ℕ) := 377848688 + 1868361599 * j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem sieve_table : ∀ j ∈ range 20, ∀ i ∈ range 16, ∀ a ∈ range 100,
    let r := 107 + 2*(100*i + a)
    r ∣ T j → ¬r*r ∣ T j ∧ ¬r+1 ∣ U j := by decide +kernel

private theorem sieve {r c t y : ℕ} (hr : 107 ≤ r) (odd : Odd r) (rs : r*r ≤ t)
    (hs : 28025423985 * (r^(c+1)*t) < 10^21)
    (he : 1842978816*(geom r (c+1)*y) = 1868361599*(r^(c+1)*t)+1) : False := by
  have ru : r < 3293 := by
    by_contra! hh
    have rn := hh.trans (Nat.le_self_pow (show c+1 ≠ 0 by omega) _)
    have v := Nat.mul_le_mul_left 28025423985 (Nat.mul_le_mul rn ((Nat.mul_le_mul hh hh).trans rs))
    exact absurd (v.trans_lt hs) (by decide)
  let z := r^(c+1)*t
  let u := geom r (c+1)*y
  change 1842978816*u = 1868361599*z+1 at he
  change 28025423985*z < 10^21 at hs
  have rem : z % 1842978816 = 372715393 := by
    have hm : 1868361599*z+1 ≡ 1868361599*372715393+1 [MOD 1842978816] := by
      rw [← he]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1842978816 1868361599 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hm)
  let j := z / 1842978816
  have tr : T j = z := by unfold T j; rw [← rem, Nat.mod_add_div]
  have ub : j < 20 := by
    by_contra! hh
    have low : T 20 ≤ z := (Nat.add_le_add_left (Nat.mul_le_mul_left 1842978816 hh) 372715393).trans tr.le
    exact absurd ((Nat.mul_le_mul_left _ low).trans_lt hs) (by decide)
  have ur : U j = u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1842978816)
    rw [he, ← tr]
    unfold T U
    ring
  obtain ⟨k, hk⟩ := odd
  have h := sieve_table j (mem_range.mpr ub) ((k-53)/100) (mem_range.mpr (by omega))
    ((k-53)%100) (mem_range.mpr (by omega))
  dsimp only at h
  rw [show 107 + 2*(100*((k-53)/100) + (k-53)%100) = r by omega, tr, ur] at h
  have dv : r ∣ z := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : c+1 ≠ 0)) _
  rcases c with _ | c
  · apply (h dv).2
    unfold u
    simp only [geom, Nat.zero_add, pow_one]
    rw [add_comm r]
    exact dvd_mul_right (1+r) y
  · apply (h dv).1
    rw [← pow_two]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

-- Keep r free in this branch. Reducing the excess equation modulo the
-- divisor sum of the core removes every core except the one with 103².
private def F (d e f a b : ℕ) := 13^d * 19^e * 23^f * 31^a * 103^b
private def G (d e f a b : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 103 (b+1)

private def w103 : ℕ → ℕ
  | 1339 => 22853254213
  | 1957 => 144911701147
  | 2369 => 3498500135
  | 3193 => 27246122335
  | 17407 => 234115041049
  | 25441 => 1510020459847
  | 30797 => 112498846211
  | 37183 => 33307386457
  | 41509 => 718226982043
  | 45011 => 3784624933661
  | 54487 => 753246004849
  | 60667 => 1126420255045
  | 73439 => 1076086045145
  | 226291 => 1739594093629
  | 330733 => 5193420290467
  | 400361 => 2603470465103
  | 483379 => 7623563046013
  | 539617 => 8602001414599
  | 585143 => 27738118960337
  | 706477 => 58102872680803
  | 708331 => 2430119019253
  | 788671 => 32920348592761
  | 855209 => 3165615740687
  | 954707 => 12456606780941
  | 1035253 => 9026009233387
  | 1092727 => 12614930497297
  | 1152673 => 7998903944839
  | 1253201 => 21205591597751
  | 1395341 => 116851027856483
  | 1689097 => 18000178571119
  | _ => 0

set_option maxRecDepth 4096 in
private theorem only103 {d e f a b t y : ℕ} (hm : F d e f a b ≤ 2000000)
    (he : 18139433 * F d e f a b * t + 1 = reduced (G d e f a b) * y)
    (hl : 15 * (18139433 * F d e f a b) * t < 10^21) :
    d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 1 := by
  have fp : 0 < F d e f a b := by unfold F; positivity
  have low : ∀ n : ℕ, n ∣ F d e f a b → n ≤ 2000000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd : d < 6 := by
    by_contra! h
    have hh := low (13^6) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _) _) _) _)
    exact absurd hh (by decide)
  have he' : e < 5 := by
    by_contra! h
    have hh := low (19^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 5 := by
    by_contra! h
    have hh := low (31^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _)
    exact absurd hh (by decide)
  have hb : b < 4 := by
    by_contra! h
    have hh := low (103^4) (dvd_mul_of_dvd_right (pow_dvd_pow 103 h) _)
    exact absurd hh (by decide)
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 4,
    F d e f a b ≤ 2000000 → (d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 1) ∨
    rulesOut (reduced (G d e f a b)) (18139433 * F d e f a b) (w103 (F d e f a b)) := by decide +kernel
  refine (tab d (mem_range.mpr hd) e (mem_range.mpr he') f (mem_range.mpr hf)
    a (mem_range.mpr ha) b (mem_range.mpr hb) hm).resolve_right ?_
  exact fun bad => ruled bad he hl

private theorem special {r d e f a b c t y : ℕ} (hr : r.Prime) (rl : 107 ≤ r) (rt : r*r ≤ t)
    (hm : factor 103 r d e f a b c ≤ 2000000)
    (hs : base 103 r * factor 103 r d e f a b c * t < 10^21)
    (he : 6 * six 103 r d e f a b c * y = 2*(base 103 r * factor 103 r d e f a b c * t) + 30) : False := by
  let z := r^(c+1)*t
  let u := geom r (c+1)*y
  have rep : base 103 r * factor 103 r d e f a b c * t = 15*(18139433 * F d e f a b)*z := by
    unfold base factor F B z
    ring
  rw [rep] at hs he
  have eq : G d e f a b * u = 5 * (18139433 * F d e f a b * z + 1) := by
    have m : 6 * six 103 r d e f a b c * y = 6 * (G d e f a b * u) := by
      unfold six G u
      ring
    rw [m, mul_assoc 15] at he
    omega
  have h : F d e f a b ≤ 2000000 := (Nat.le_mul_of_pos_right _ (pow_pos hr.pos c)).trans hm
  obtain ⟨w, hw⟩ := reduce5 eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := only103 h hw hs
  refine sieve (y:=y) rl (hr.odd_of_ne_two (by omega)) rt hs ?_
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
  rw [← mul_assoc]
  exact eq

-- For the squarefree prefix, solve for the product and divisor sum of
-- the last two prime powers. At most nineteen pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 101, 107, 0, 0 => [2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2]
  | 101, 107, 1, 0 => [2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2]
  | 101, 107, 1, 1 => [4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4]
  | 101, 107, 2, 0 => [2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2]
  | 109, 127, 0, 0 => [2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2]
  | 109, 127, 1, 0 => [2, 3, 2, 4, 2, 8, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2]
  | 109, 127, 1, 1 => [3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3]
  | 109, 127, 2, 0 => [2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 8, 2]
  | 109, 131, 0, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2]
  | 109, 131, 1, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2]
  | 109, 131, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 109, 131, 2, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2]
  | 109, 139, 0, 0 => [2, 4, 2, 8, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2]
  | 109, 139, 1, 0 => [2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2]
  | 109, 139, 1, 1 => [4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4]
  | 109, 139, 2, 0 => [2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2]
  | 109, 149, 0, 0 => [2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2]
  | 109, 149, 1, 0 => [2, 4, 2, 3, 2, 3, 2, 16, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 109, 149, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 109, 149, 2, 0 => [2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 101, 107 => 541514263
  | 109, 127 => 606715243
  | 109, 131 => 1909657991
  | 109, 139 => 27745759
  | 109, 149 => 2341157249
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 101, 107 => 543836521
  | 109, 127 => 610646279
  | 109, 131 => 1922489677
  | 109, 139 => 27944377
  | 109, 149 => 2359047317
  | _, _ => 0

private def tailProduct (s r j : ℕ) := t₀ s r + coeff s r * j
private def tailSum (s r j : ℕ) := y₀ s r + num s r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {s r : ℕ} (hr : (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)) :
    ∀ w ∈ range 19, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli s r i j).getD w 0
      0 < m ∧ impossible m (tailProduct s r w) (tailSum s r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {s r w i j : ℕ} (hr : (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)) (hw : w < 19) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct s r w = p^(i+1)*q^(j+1))
    (hy : tailSum s r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli s r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {s r t y : ℕ} (hr : (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149))
    (hs : base s r * t < 10^21) (he : num s r * t + 1 = coeff s r * y) :
    ∃ j < 19, tailProduct s r j = t ∧ tailSum s r j = y := by
  have data : t₀ s r < coeff s r ∧ Nat.gcd (coeff s r) (num s r) = 1 ∧
      num s r * t₀ s r + 1 = coeff s r * y₀ s r ∧ 10^21 ≤ base s r * tailProduct s r 19 := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num s r * t + 1 ≡ num s r * t₀ s r + 1 [MOD coeff s r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff s r
  have tr : tailProduct s r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct s r 19 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {s r p q i j : ℕ} (hr : (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149))
    (hp : 140 ≤ p) (hcp : p ≤ q)
    (hs : base s r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num s r * (p^(i+1)*q^(j+1)) + 1 = coeff s r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 27000000000 ≤ base s r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private theorem lower {s r d e f a b c p q i j : ℕ}
    (hsml : (s = 101 ∧ r = 103) ∨ (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 113) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 137) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149))
    (hp : 140 ≤ p) (hcp : p ≤ q) (hfac : factor s r d e f a b c ≤ 2000000)
    (hs : base s r * factor s r d e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six s r d e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base s r * factor s r d e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base s r = 30*num s r := by unfold base B num; ring
  have he' : 6 * (six s r d e f a b c * y) = 30 * (num s r * factor s r d e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six s r d e f a b c * y = 5*(num s r * factor s r d e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor s r 0 0 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  have key : six s r 0 0 0 0 0 0 = 5 * coeff s r := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private def core (s r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*s^(b+1)*r^(c+1)

private theorem core_pos {s r : ℕ} (rl : s+2 ≤ r) (hss : Start s) (d e f a b c : ℕ) : 0 < core s r d e f a b c := by
  have : 0 < r := by omega
  have hs := (start_bounds hss).1
  unfold core; positivity

private theorem core0 (s r : ℕ) : core s r 0 0 0 0 0 0 = base s r := by
  unfold core base B; ring

private theorem core_split (s r d e f a b c : ℕ) : core s r d e f a b c = base s r * factor s r d e f a b c := by
  unfold core base B factor; ring

private theorem core_dvd {s r d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core s r d e f a b c ∣ core s r d' e' f' a' b' c' := by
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

private theorem core_sum {s r : ℕ} (hr : r.Prime) (rl : s+2 ≤ r) (hss : Start s) (d e f a b c : ℕ) :
    ∑ x ∈ (core s r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom s (b+1) * geom r (c+1) := by
  obtain ⟨sl,su,sp⟩ := start_bounds hss
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*s^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (s^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    rcases hss with rfl|rfl|rfl <;> decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)) (31^(a+1)) from by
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
    geom_eq (by decide : Nat.Prime 23), geom_eq (by decide : Nat.Prime 31),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {s r : ℕ} (hr : r.Prime) (rl : s+2 ≤ r) (hss : Start s) (d e f a b c : ℕ) :
    ∑ x ∈ (core s r d e f a b c).divisors, x = 6 * six s r d e f a b c := by
  rw [core_sum hr rl hss]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {s r p : ℕ} (rl : s+2 ≤ r) (hss : Start s) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core s r d e f a b c).Coprime p := by
  have hh := coprime_base hss rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem prime_bound {s r d e f a b c p q i j : ℕ} (hr : (s = 103 ∧ 107 ≤ r) ∨ ((s = 101 ∧ r = 103) ∨ (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 113) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 137) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)))
    (hss : Start s) (rl : s+2 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core s r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    140 ≤ p := by
  have dv := core_dvd (s := s) (r := r) (Nat.zero_le d) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos rl hss ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos rl hss ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hss hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp rl hss, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with ⟨rfl,hmin⟩ | pairs
  · by_contra! small
    have pr := Nat.mul_le_mul_left r (show p ≤ 139 by omega)
    have rp := Nat.mul_le_mul_left p (show r ≤ 137 by omega)
    ring_nf at pr rp t
    omega
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem bounds {s r p q k : ℕ} (ss : Start s) (rl : s+2 ≤ r) (rp : r ≤ p) (pq : p ≤ q) (hk : 0 < k)
    (pl : 140 ≤ p) (hs : base s r*p*q*k < 10^21) : k ≤ 2000000 ∧ q ≤ 400000000 ∧ r ≤ 19000 := by
  have high := (Nat.le_mul_of_pos_right (base s r*p*q) hk).trans_lt hs
  have sl := (start_bounds ss).1
  have bp : 3800000000000 ≤ base s r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B sl) (show 103 ≤ r by omega)) pl)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp (pl.trans pq))
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  refine ⟨by have ht := ql.trans_lt high; omega, ?_⟩
  by_contra! hh
  have rr : 19000 ≤ r := by omega
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B (start_bounds ss).1) rr)
    (rr.trans rp)) (rr.trans (rp.trans pq))
  exact absurd (hlow.trans_lt high) (by decide)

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

set_option maxHeartbeats 400000 in
private theorem not_weird {s r d e f a b c p q i j : ℕ} (hr : r.Prime) (hss : Start s) (rl : s+2 ≤ r)
    (path : (s = 103 ∧ 107 ≤ r) ∨ ((s = 101 ∧ r = 103) ∨ (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 113) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 137) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)))
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core s r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core s r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core s r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have sl := (start_bounds hss).1
  let k := factor s r d e f a b c * p^i * q^j
  let n := core s r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base s r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  have pl := prime_bound (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) path hss rl hr hp hq hp₀ hd
  obtain ⟨ku, qu, ru⟩ := bounds hss rl ((Nat.le_add_right r 2).trans hp₀) hlt.le kp pl (nk ▸ (show n < 10^21 from hs))
  have hfac : factor s r d e f a b c ≤ 2000000 := by
    have dv : factor s r d e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hss hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hss hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base s r*p*k := by
    have u := upper (Nat.mul_pos (core_pos rl hss ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core s r d e f a b c).divisors, x), mul_assoc (core s r d e f a b c)] at excess
    rw [mul_assoc (core s r d e f a b c), core_split] at hs
    rw [calc_sum hr rl hss, core_split] at excess
    rcases path with ⟨rfl,rlo⟩ | pair
    · have pr : r ≤ p^(i+1) := (show r ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
      have qr : r ≤ q^(j+1) := (show r ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
      exact special (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (t:=p^(i+1)*q^(j+1)) hr rlo (Nat.mul_le_mul pr qr) hfac hs excess
    exact lower (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) pair pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 s := by rcases hss with rfl|rfl|rfl <;> decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
        ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 31 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd s := by rcases hss with rfl|rfl|rfl <;> decide
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base s r) := Odd.mul (Odd.mul (by decide : Odd B) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base s r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr rl hss]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base s r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hss hr rl ru kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base s r*p*q*k).properDivisors := by
      have dv : B ∣ base s r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base s r*p*q*k := nk ▸ hw.pos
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
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos rl hss ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false)]

private abbrev more (s : ℕ) := slots ++ [(s,1,false)]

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

private theorem push {ss : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)} {r h n : ℕ}
    (hr : r.Prime) (hh : 0 < h) (hx : List.Forall₂ Fits ss xs) (hy : after ys (r+2))
    (hl : ys.length = n) (H : closes (ss ++ [(r,1,false)]) (r+2) n) :
    excludes (xs ++ (r,h) :: ys) := by
  have hk : Fits (r,1,false) (r,h) := ⟨hr, rfl, hh, by simp⟩
  have ht : List.Forall₂ Fits [(r,1,false)] [(r,h)] := .cons hk .nil
  have hxt : List.Forall₂ Fits (ss ++ [(r,1,false)]) (xs ++ [(r,h)]) := by
    clear H
    induction hx with
    | nil => exact ht
    | cons h _ ih => exact .cons h ih
  have hd := H (xs ++ [(r,h)]) ys ⟨hxt, hy, hl⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd

private theorem remaining (h109 : closes (more 109) 151 3) (h101 : closes (more 101) 109 3)
    {s : ℕ} (hss : Start s) : closes (more s) (s+2) 3 := by
  intro xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  have hy₀ := hy
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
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
  intro hpw
  dsimp only
  intro hs hw hd
  have clearCase : excludes ([(3,1),(5,1),(13,d+1),(19,e+1),(23,f+1),(31,a+1),(s,b+1)] ++
      [(r,c+1),(p,i+1),(q,j+1)]) → False := fun exc => exc hpw hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  have high : ∀ cut : ℕ, cut ≤ r → closes (more s) cut 3 → False := by
    intro cut hu h
    exact clearCase (h _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy₀⟩, hl⟩)
  have path : (s = 103 ∧ 107 ≤ r) ∨ ((s = 101 ∧ r = 103) ∨ (s = 101 ∧ r = 107) ∨ (s = 109 ∧ r = 113) ∨ (s = 109 ∧ r = 127) ∨ (s = 109 ∧ r = 131) ∨ (s = 109 ∧ r = 137) ∨ (s = 109 ∧ r = 139) ∨ (s = 109 ∧ r = 149)) := by
    rcases hss with rfl | rfl | rfl
    · by_cases hu : 109 ≤ r
      · exact (high _ hu h101).elim
      have tab : ∀ v ∈ Ico 103 109, Nat.Prime v → v = 103 ∨ v = 107 := by decide +kernel
      have := tab r (mem_Ico.mpr ⟨lo,by omega⟩) hr
      omega
    · have tab : ∀ v ∈ Ico 105 107, ¬Nat.Prime v := by decide +kernel
      refine Or.inl ⟨rfl,?_⟩
      by_contra! hu
      exact tab r (mem_Ico.mpr ⟨lo,hu⟩) hr
    · by_cases hu : 151 ≤ r
      · exact (high _ hu h109).elim
      have tab : ∀ v ∈ Ico 111 151, Nat.Prime v →
        v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 := by decide +kernel
      have := tab r (mem_Ico.mpr ⟨lo,by omega⟩) hr
      omega
  exact not_weird hr hss (by omega) path hp hq hp₀ (by omega)
    (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd

end OMA.Bridge99

open OMA.Bridge99

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  change (closes (more 107) 109 3 ∧ closes slots 111 4 ∧ closes (more 109) 151 3 ∧
    closes (more 101) 109 3) → closes slots 99 4
  rintro ⟨h107,h111,h109,h101⟩ xs ys ⟨hx,hy,hl⟩
  obtain ⟨⟨s,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo,h₂,hs,ho,hh,hy⟩ := hy
  change after ys (s+2) at hy
  by_cases hu : 111 ≤ s
  · exact h111 _ _ ⟨hx, ⟨hu,h₂,hs,ho,hh,hy⟩, hl⟩
  apply push hs hh hx hy hlen
  have tab : ∀ s ∈ Finset.Ico 99 111, Nat.Prime s → s = 107 ∨ Start s := by
    unfold Start
    decide +kernel
  rcases tab s (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hs with rfl|h
  · exact h107
  · exact remaining h109 h101 h

