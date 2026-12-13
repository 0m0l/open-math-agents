import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Tactic

-- Credit: @para1lel
/- The three primes after 53. This uses the interval proof for the 47
branch by @para1lel and the abundance-excess idea of Fang, arXiv:2207.12906.
Deficiency forces 13 to occur once and r ≥ 211. The seven supplied cases
leave seventeen possible primes r. The second prime p is at least 535,
so the extra cofactor is bounded by 120000. For excess 30 the congruence
for the product of the last two prime powers leaves only ten squarefree
cores and at most sixteen product/sum pairs per core. Each is excluded
by a small modulus. Other excesses are represented by divisor sums.
-/
namespace OMA.Bridge53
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
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop 8).dropLast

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
private def base (r : ℕ) := B * 53 * r

private theorem small_cover : Covers B.properDivisors 2400000 := by
  exact cover_checked (P := [3,5,13,19,23,31]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 53 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (_hr : r.Prime) (rl : 211 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 53) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*53).properDivisors 110000000 := by
  exact cover_checked (P := [3,5,13,19,23,31,53]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 211 ≤ r) (ru : r ≤ 20500) :
    Covers (base r).properDivisors (100000000*r) := by
  have hc : (B*53).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 53) d; omega)).symm
  have hd : ∀ x ∈ (B*53).properDivisors, x ∣ B*53 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 211 ≤ r)
    (ru : r ≤ 20500) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 70000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base hr rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((100000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (100000000*r-31) hlt.le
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

-- Only factors of 19*23*31 can divide B and be coprime to 195.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem residue {k z : ℕ} (hk : k.Coprime 195) (hne : k ≠ 1) (hu : k ≤ 120000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hd : k ∣ B
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 195 * 13547 from hd)
    have cases : k = 19 ∨ k = 23 ∨ k = 31 ∨ k = 437 ∨ k = 589 ∨ k = 713 ∨ k = 13547 := by
      have div_copy := div
      obtain ⟨a, ha⟩ := div_copy
      by_cases hs : k ≤ 713
      · have tab : ∀ i ∈ range 714, i ∣ 13547 → i ≠ 1 →
            i = 19 ∨ i = 23 ∨ i = 31 ∨ i = 437 ∨ i = 589 ∨ i = 713 := by decide +kernel
        rcases tab k (mem_range.mpr (by omega)) div hne with h|h|h|h|h|h <;> omega
      have ha' : a < 19 := by
        by_contra! he
        have aux := Nat.mul_le_mul (by omega : 714 ≤ k) he
        omega
      have ad : a ∣ 13547 := ⟨k,by rw [mul_comm, ← ha]⟩
      have tab : ∀ i ∈ range 19, i ∣ 13547 → i = 1 := by decide +kernel
      have := tab a (mem_range.mpr ha') ad
      subst a
      omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬437 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 537) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬589 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 689) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬713 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 813) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [39, 57, 65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015]
      have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬13547 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 13647) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 211 ≤ r) (ru : r ≤ 20500) (kp : 0 < k)
    (ku : k ≤ 120000) (ck : k.Coprime 195) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 70000000)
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
  by_cases hsmall : z + 31 ≤ 19000000000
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

private def factor (r e f a b c : ℕ) := 19^e * 23^f * 31^a * 53^b * r^c
private def six (r e f a b c : ℕ) := 56 * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 53 (b+1) * geom r (c+1)
private def coeff (r : ℕ) := 224 * 24 * 32 * 54 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 176111 * 53 * r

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

private def residue223 : ℕ → ℕ
  | 19 => 57251692481
  | 23 => 10573793317
  | 31 => 62728785485
  | 53 => 78571605607
  | 223 => 104482410509
  | 361 => 66836611931
  | 437 => 4242007231975
  | 589 => 2220870820895
  | 713 => 795967973179
  | 1007 => 5638029134557
  | 1219 => 1315938010673
  | 1643 => 600208885945
  | 2809 => 4398508744619
  | 4237 => 860327621471
  | 5129 => 7000597590907
  | 6859 => 57568688236697
  | 6913 => 11633618081363
  | 8303 => 8290410691933
  | 11191 => 3503566579013
  | 11819 => 18455165541241
  | 12167 => 8780819108053
  | 13547 => 136612442272057
  | 19133 => 379483014991
  | 23161 => 120484485255467
  | 29791 => 56759414324621
  | 31217 => 17734996090243
  | 37789 => 61191210862511
  | 49729 => 31751702638739
  | 53371 => 105698803336457
  | 64607 => 40762362848653
  | 80503 => 12330387808517
  | 87079 => 148340960116469
  | 97451 => 644871778370041
  | _ => 0

private def residue227 : ℕ → ℕ
  | 227 => 332276049893
  | 4313 => 32946540754727
  | 5221 => 6547170318691
  | 7037 => 4262383644539
  | 12031 => 17488074923761
  | 81947 => 31373338961693
  | 99199 => 18274472836465
  | _ => 0

private def residue229 : ℕ → ℕ
  | 229 => 83133082517
  | 4351 => 26568174914231
  | 5267 => 8058437683507
  | 7099 => 8568378294731
  | 12137 => 13194013575649
  | 82669 => 168030476805965
  | 100073 => 448131344853601
  | _ => 0

private def residue233 : ℕ → ℕ
  | 233 => 336774484349
  | 4427 => 18738373470767
  | 5359 => 1691059968907
  | 7223 => 5042203246307
  | 12349 => 17198814758185
  | 84113 => 54762276010229
  | 101821 => 510528244444585
  | _ => 0

private def residue271 : ℕ → ℕ
  | 19 => 96897668849
  | 23 => 20226514453
  | 31 => 56179442621
  | 53 => 23013562039
  | 271 => 125449648109
  | 361 => 363341124971
  | 437 => 3521952628279
  | 589 => 520875161327
  | 713 => 887537499979
  | 1007 => 7231931403085
  | 1219 => 544151478881
  | 1643 => 2897789810281
  | 2809 => 1884041851067
  | 5149 => 6719187105791
  | 6233 => 5921551924891
  | 6859 => 30773411197001
  | 8303 => 16410868413901
  | 8401 => 20569347839603
  | 11191 => 5901970411829
  | 12167 => 12634425563077
  | 13547 => 116935183572457
  | 14363 => 9783720730585
  | 19133 => 14196908962591
  | 23161 => 248356371565115
  | 29791 => 64910893166333
  | 31217 => 218896728306451
  | 37789 => 59501356692863
  | 53371 => 59966110085561
  | 64607 => 74416656938749
  | 73441 => 69485862551363
  | 87079 => 13502721280997
  | 97831 => 175052031667685
  | 118427 => 484041973437529
  | _ => 0

private def residue277 : ℕ → ℕ
  | 19 => 218153444963
  | 23 => 30585210895
  | 31 => 18265654151
  | 53 => 18891350293
  | 361 => 366105881201
  | 437 => 5158285424533
  | 589 => 3763303757117
  | 713 => 507328572049
  | 1007 => 1476516290359
  | 1219 => 2398952601523
  | 1643 => 2006830279243
  | 2809 => 6120729459041
  | 6859 => 76542743315435
  | 8303 => 4444747339447
  | 11191 => 22497961337711
  | 12167 => 662062639135
  | 13547 => 78529351904683
  | 19133 => 45512619245773
  | 23161 => 277676784843233
  | 29791 => 10497503378759
  | 31217 => 359974732239721
  | 37789 => 4536263810669
  | 53371 => 87405540284219
  | 64607 => 60701259720007
  | 76729 => 128069356055201
  | 87079 => 8624868365951
  | _ => 0

private def residue281 : ℕ → ℕ
  | 19 => 52444113655
  | 23 => 54086961779
  | 31 => 31026095371
  | 53 => 33566528417
  | 281 => 537199608989
  | 361 => 920449175053
  | 437 => 5213863101473
  | 589 => 2799812152873
  | 713 => 376149395117
  | 1007 => 6376214600699
  | 1219 => 313968186631
  | 1643 => 2147200382015
  | 5339 => 13831009586831
  | 6463 => 7648868003179
  | 6859 => 19937094237535
  | 8303 => 4592703174011
  | 8711 => 5340287340995
  | 11191 => 74622989395
  | 12167 => 17317372321859
  | 13547 => 96756512250143
  | 14893 => 16516060270537
  | 19133 => 48787242713465
  | 23161 => 280086749358013
  | 29791 => 70714873261003
  | 31217 => 314233841582117
  | 37789 => 21854256671833
  | 101441 => 141651460116245
  | _ => 0

private def residue283 : ℕ → ℕ
  | 19 => 80920108109
  | 23 => 49115109217
  | 31 => 22676136809
  | 53 => 117396637627
  | 283 => 354355179413
  | 361 => 885757820447
  | 437 => 2033465350459
  | 589 => 6598128377363
  | 713 => 254305870975
  | 1007 => 12519724220089
  | 1219 => 1251081291773
  | 1643 => 3772733423845
  | 2809 => 1204219233839
  | 5377 => 51615632594615
  | 6509 => 10686184031539
  | 6859 => 84707411346245
  | 8303 => 3164943183673
  | 8773 => 22797599686091
  | 11191 => 28488734192129
  | 12167 => 6109259739217
  | 13547 => 85373124118309
  | 14999 => 23231936536033
  | 19133 => 44468305164163
  | 23161 => 61006343396783
  | 29791 => 58908424145321
  | 31217 => 270685503212071
  | 37789 => 40393070564963
  | 53371 => 23650252618997
  | 64607 => 1905750991273
  | 80089 => 50858692431119
  | 87079 => 200093257754609
  | 102163 => 55767584164685
  | _ => 0

private def residue293 : ℕ → ℕ
  | 19 => 191213336563
  | 23 => 30998554079
  | 31 => 1544113111
  | 53 => 32383421957
  | 293 => 139926856469
  | 361 => 636079072417
  | 437 => 760942975109
  | 589 => 6182511558061
  | 713 => 1503032074433
  | 1007 => 1531663662215
  | 1219 => 3129365207107
  | 1643 => 873074700635
  | 2809 => 6914938712209
  | 5567 => 69523387573559
  | 6739 => 10104828237235
  | 6859 => 74467333482235
  | 8303 => 8990319754247
  | 9083 => 10179403566155
  | 11191 => 18203592024895
  | 12167 => 30707358480623
  | 13547 => 174985485064379
  | 15529 => 41454885778273
  | 19133 => 23239586412605
  | 23161 => 274592256353041
  | 29791 => 65345209954711
  | 31217 => 316359195706265
  | 37789 => 31141881252253
  | 53371 => 12703918639435
  | 64607 => 86779111167383
  | 85849 => 187896809230129
  | 87079 => 186170031202639
  | 105773 => 272478281560781
  | _ => 0

private def residue307 : ℕ → ℕ
  | 19 => 84762636389
  | 23 => 59571576025
  | 31 => 5969611937
  | 53 => 92785448803
  | 307 => 94012696709
  | 361 => 938014805159
  | 437 => 1223664364771
  | 589 => 5299540152059
  | 713 => 1171871637511
  | 1007 => 11176679978353
  | 1219 => 2517777323669
  | 1643 => 2808497903677
  | 2809 => 3592607128631
  | 5833 => 50571244693511
  | 6859 => 2451715840925
  | 7061 => 17847562131907
  | 8303 => 22919611671025
  | 9517 => 18132611282651
  | 11191 => 20971138826873
  | 12167 => 32198940255817
  | 13547 => 90346830890557
  | 16271 => 41136903393553
  | 19133 => 40311298452715
  | 23161 => 233035629646775
  | 29791 => 52270987618529
  | 31217 => 282281774040943
  | 37789 => 30123219097547
  | 53371 => 120409345826765
  | 64607 => 99608417401057
  | 87079 => 25597737320681
  | 110827 => 257065017192125
  | _ => 0

private def residue313 : ℕ → ℕ
  | 19 => 129963988247
  | 23 => 26468354323
  | 31 => 37550348459
  | 53 => 18235465345
  | 313 => 306858841949
  | 361 => 1026399592301
  | 437 => 469223661313
  | 589 => 1582457216777
  | 713 => 143475962893
  | 1007 => 11608124785051
  | 1219 => 1085049564455
  | 1643 => 3825304491871
  | 2809 => 6055256622749
  | 5947 => 15705718520015
  | 6859 => 7057024545407
  | 7199 => 4126904283307
  | 8303 => 1833228225307
  | 9703 => 17067401668355
  | 11191 => 32268166567667
  | 12167 => 4101849113827
  | 13547 => 120070850018047
  | 16589 => 20124182753161
  | 19133 => 38142958090585
  | 23161 => 222586952987933
  | 29791 => 67993973816171
  | 31217 => 44150954604805
  | 37789 => 44262365905913
  | 53371 => 108838673175695
  | 64607 => 97925747960683
  | 87079 => 8549022681539
  | 97969 => 234940286524229
  | 112993 => 119591601288149
  | _ => 0

private def residue317 : ℕ → ℕ
  | 317 => 607580751269
  | 6023 => 21077900233319
  | 7291 => 3694255862179
  | 9827 => 1007046165947
  | 16801 => 17841360903601
  | 114437 => 117724473614045
  | _ => 0

private def residue331 : ℕ → ℕ
  | 19 => 130937603837
  | 23 => 28652977873
  | 53 => 29680502923
  | 331 => 765640710389
  | 361 => 366361878191
  | 437 => 2684206928395
  | 1007 => 2624323531945
  | 1219 => 1536356274093
  | 2809 => 1707508137407
  | 6289 => 58028744688599
  | 6859 => 33318142071413
  | 7613 => 14713930603219
  | 8303 => 10745835904297
  | 12167 => 32612192686273
  | 17543 => 45592888970689
  | 19133 => 17512033945555
  | 23161 => 19018783154495
  | 29791 => 167430318233
  | 53371 => 80597771090213
  | 64607 => 39026717249689
  | 109561 => 1318056470207
  | 119491 => 113966957419949
  | _ => 0

private def residue337 : ℕ → ℕ
  | 337 => 617720967725
  | 6403 => 94863592381631
  | 7751 => 9097938962011
  | 10447 => 3164554062899
  | 17861 => 16966328269081
  | _ => 0

private def residue347 : ℕ → ℕ
  | 19 => 155795816077
  | 23 => 73690151585
  | 31 => 74526535849
  | 53 => 71041204091
  | 361 => 1008206240479
  | 437 => 2512024498427
  | 589 => 4326862613971
  | 713 => 665125035839
  | 1007 => 6850702393337
  | 1219 => 3495976822333
  | 1643 => 2058568630565
  | 2809 => 5787382748911
  | 6859 => 4886945581957
  | 8303 => 5337668546681
  | 11191 => 26890040569153
  | 12167 => 6253925089169
  | 13547 => 101315554722341
  | 19133 => 25258611947843
  | 23161 => 345594714347119
  | 29791 => 30683451332329
  | 31217 => 61623820927463
  | 37789 => 1920230140195
  | 53371 => 123204793336117
  | 64607 => 150569453244137
  | 87079 => 151413631725361
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 223 => residue223
  | 227 => residue227
  | 229 => residue229
  | 233 => residue233
  | 271 => residue271
  | 277 => residue277
  | 281 => residue281
  | 283 => residue283
  | 293 => residue293
  | 307 => residue307
  | 313 => residue313
  | 317 => residue317
  | 331 => residue331
  | 337 => residue337
  | 347 => residue347
  | _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem larger {r e f a b c t y : ℕ} (hr : r = 211 ∨ r = 223 ∨ r = 227 ∨ r = 229 ∨ r = 233 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 311 ∨ r = 313 ∨ r = 317 ∨ r = 331 ∨ r = 337 ∨ r = 347)
    (hm : factor r e f a b c ≤ 120000)
    (he : num r * factor r e f a b c * t + 1 = reduced (six r e f a b c) * y)
    (hl : base r * factor r e f a b c * t < 10^21) :
    (r = 223 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 313 ∨ r = 331 ∨ r = 347) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r e f a b c → n ≤ 120000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have he' : e < 4 := by
    by_contra! h
    have hh := low (19^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 4 := by
    by_contra! h
    have hh := low (23^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 4 := by
    by_contra! h
    have hh := low (31^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)
    exact absurd hh (by decide)
  have hb : b < 3 := by
    by_contra! h
    have hh := low (53^3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 53 h) _) _)
    exact absurd hh (by decide)
  have hc : c < 3 := by
    by_contra! h
    have hh := low (r^3) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 211 ≤ r) 3
    omega
  have tab : ∀ e ∈ range 4, ∀ f ∈ range 4, ∀ a ∈ range 4, ∀ b ∈ range 3, ∀ c ∈ range 3,
      factor r e f a b c ≤ 120000 →
      ((r = 223 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 313 ∨ r = 331 ∨ r = 347) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r e f a b c)) (num r * factor r e f a b c) (witness r (factor r e f a b c)) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine (tab e (mem_range.mpr he') f (mem_range.mpr hf) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the squarefree prefix, solve for the product and divisor sum of
-- the last two prime powers. At most sixteen pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → List ℕ
  | 223, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2]
  | 223, 1 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2]
  | 271, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 271, 1 => [2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 277, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3]
  | 277, 1 => [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 281, 0 => [2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5]
  | 281, 1 => [2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3]
  | 283, 0 => [2, 11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3]
  | 283, 1 => [2, 11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3]
  | 293, 0 => [2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5]
  | 293, 1 => [2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 11, 2, 3]
  | 307, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2]
  | 307, 1 => [3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2]
  | 313, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4]
  | 313, 1 => [2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 16]
  | 331, 0 => [3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 331, 1 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 347, 0 => [2, 4, 2, 7, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5]
  | 347, 1 => [2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3]
  | _, _ => []

private def t₀ : ℕ → ℕ
  | 223 => 2073066323
  | 271 => 2172629987
  | 277 => 2514262361
  | 281 => 1605832789
  | 283 => 1341921719
  | 293 => 583952137
  | 307 => 1760024447
  | 313 => 1555271861
  | 331 => 415483079
  | 347 => 1277109367
  | _ => 0

private def y₀ : ℕ → ℕ
  | 223 => 2073621064
  | 271 => 2174931137
  | 277 => 2517125803
  | 281 => 1607743963
  | 283 => 1343552471
  | 293 => 584732047
  | 307 => 1762648492
  | 313 => 1557687585
  | 331 => 416200508
  | 347 => 1279492297
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 223 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 313 ∨ r = 331 ∨ r = 347) :
    ∀ w ∈ range 16, ∀ i ∈ range 2, ∀ j ∈ range 1, j ≤ i → i+j ≤ 1 →
      let m := (moduli r i).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 223 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 313 ∨ r = 331 ∨ r = 347) (hw : w < 16) (p q : ℕ)
    (hij : i+j ≤ 1) (hji : j ≤ i)
    (ht : tailProduct r w = p^(i+1)*q^(j+1))
    (hy : tailSum r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli r i).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {r t y : ℕ} (hr : r = 223 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 313 ∨ r = 331 ∨ r = 347)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r * y) :
    ∃ j < 16, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r ∧ Nat.gcd (coeff r) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r * y₀ r ∧ 10^21 ≤ base r * tailProduct r 16 := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num r * t + 1 ≡ num r * t₀ r + 1 [MOD coeff r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff r
  have tr : tailProduct r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct r 16 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 223 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 313 ∨ r = 331 ∨ r = 347)
    (hp : 535 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 1 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 4 ≤ i+1+(j+1))).trans low
    have lowM : 29500000000 ≤ base r := by unfold base B; omega
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 4).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*53^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 55 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r e f a b c : ℕ) : core r 0 e f a b c = base r * factor r e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 55 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 53 (b+1) * geom r (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*53^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (53^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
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
    geom_eq (by decide : Nat.Prime 53), geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 211 ≤ r) (e f a b c : ℕ) :
    ∑ x ∈ (core r 0 e f a b c).divisors, x = 6 * six r e f a b c := by
  rw [core_sum hr (by omega)]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (hr : r.Prime) (rl : 211 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (e f a b c : ℕ) : (core r 0 e f a b c).Coprime p := by
  have hh := coprime_base hr rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem freeze {r d e f a b c p q i j : ℕ} (hr : r.Prime) (rl : 55 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    211 ≤ r ∧ d = 0 := by
  let X := core r d e f a b c
  have low : X < X*p^(i+1)*q^(j+1) := by
    have h₁ := one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)
    have h₂ := pow_pos hq.pos (j+1)
    exact (lt_mul_of_one_lt_right (core_pos rl ..) h₁).trans_le (Nat.le_mul_of_pos_right _ h₂)
  have sub : ∀ n : ℕ, n ∣ X → ∑ x ∈ n.divisors, x < 2*n := by
    intro n hn
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      ((Nat.le_of_dvd (core_pos rl ..) hn).trans_lt low)
  refine ⟨?_, ?_⟩
  · have t := sub (core r 0 0 0 0 0 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
  · by_contra h
    have t := sub (core r 1 0 0 0 0 0) (core_dvd (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr rl] at t
    simp only [geom, Nat.zero_add, pow_one, core] at t
    omega
private theorem prime_bound {r e f a b c p q i j : ℕ} (hr : r = 211 ∨ r = 223 ∨ r = 227 ∨ r = 229 ∨ r = 233 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 311 ∨ r = 313 ∨ r = 317 ∨ r = 331 ∨ r = 337 ∨ r = 347)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    535 ≤ p := by
  have dv := core_dvd (r := r) (d' := 0) (Nat.zero_le _) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos (by omega) ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos (by omega) ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime hrp (by omega) hp hp₀ 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp (by omega), geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 535 ≤ p) (hq : 535 ≤ q) (rl : 211 ≤ r) (rp : r ≤ p) (pq : p ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 120000 ∧ q ≤ 70000000 ∧ r ≤ 20500 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 15800000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*53) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  refine ⟨by have ht := ql.trans_lt high; omega, ?_⟩
  by_contra! hh
  have rr : 20500 ≤ r := by omega
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (B*53) rr) (rr.trans rp)) (rr.trans (rp.trans pq))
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

private theorem lower {r e f a b c p q i j z : ℕ} (hsml : r = 211 ∨ r = 223 ∨ r = 227 ∨ r = 229 ∨ r = 233 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 311 ∨ r = 313 ∨ r = 317 ∨ r = 331 ∨ r = 337 ∨ r = 347)
    (hp : 535 ≤ p) (hcp : p ≤ q) (hfac : factor r e f a b c ≤ 120000)
    (hs : base r * factor r e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (hz : 0 < z)
    (he : 6 * six r e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r e f a b c * (p^(i+1)*q^(j+1))) + z) :
    z = 6 ∨ z = 12 ∨ z = 18 ∨ z = 24 ∨ 31 ≤ z := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r e f a b c * y) = 30 * (num r * factor r e f a b c * t) + z := by
    simpa only [← mul_assoc, t, y, hbase] using he
  by_contra! hz'
  have z30 : z = 30 := by omega
  have claim : six r e f a b c * y = 5*(num r * factor r e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r 0 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  have key : six r 0 0 0 0 0 = 5 * coeff r := by
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r e f a b c p q i j : ℕ} (hr : r.Prime) (rl : 211 ≤ r)
    (path : r = 211 ∨ r = 223 ∨ r = 227 ∨ r = 229 ∨ r = 233 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 311 ∨ r = 313 ∨ r = 317 ∨ r = 331 ∨ r = 337 ∨ r = 347)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r 0 e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r 0 e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ d ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, d.Deficient) : False := by
  have hl := prime_bound path hr hp hq hp₀ hd
  have ql : 535 ≤ q := hl.trans hlt.le
  let k := factor r e f a b c * p^i * q^j
  let n := core r 0 e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  obtain ⟨ku, qu, ru⟩ := bounds hl ql rl (by omega) hlt.le kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r e f a b c ≤ 120000 := by
    have d : factor r e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp d).trans ku
  have cp := (core_coprime hr rl hp hp₀ e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime hr rl hq (hp₀.trans hlt.le) e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos (r := r) (by omega) ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have lo : z+1 = 6 ∨ z+1 = 12 ∨ z+1 = 18 ∨ z+1 = 24 ∨ 31 ≤ z+1 := by
    unfold n at excess
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, calc_sum hr rl,
      geom_eq hp, geom_eq hq, mul_assoc (6 * _), core_split, mul_assoc (base r * _)] at excess
    rw [core_split, mul_assoc (base r * _)] at hs
    exact lower path hl hlt.le hfac hs (Nat.succ_pos _) excess
  have ck : k.Coprime 195 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    have cr : Nat.Coprime 195 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 195 ∣ B)
    apply Nat.Coprime.symm
    unfold k factor
    exact (((((((show Nat.Coprime 195 19 by decide).pow_right e).mul_right
      ((show Nat.Coprime 195 23 by decide).pow_right f)).mul_right
      ((show Nat.Coprime 195 31 by decide).pow_right a)).mul_right
      ((show Nat.Coprime 195 53 by decide).pow_right b)).mul_right (cr.pow_right c)).mul_right
      (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (by decide : Odd (B*53)) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have four : 4 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr (by omega)]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ 24) _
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
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos (r := r) (by omega) ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(53,1,false)]

private abbrev frozen : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,false),(23,1,false),(31,1,false),(53,1,false)]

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

private theorem push {ss : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)} {r h : ℕ}
    (hr : r.Prime) (hh : 0 < h) (hx : List.Forall₂ Fits ss xs) (hy : after ys (r+2))
    (hl : ys.length = 2) (H : closes (ss ++ [(r,1,false)]) (r+2) 2) :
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

private theorem cases53 {r : ℕ} (hr : r.Prime) (hl : 211 ≤ r) (hu : r < 349) :
    r = 239 ∨ r = 241 ∨ r = 251 ∨ r = 257 ∨ r = 263 ∨ r = 269 ∨ (r = 211 ∨ r = 223 ∨ r = 227 ∨ r = 229 ∨ r = 233 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 311 ∨ r = 313 ∨ r = 317 ∨ r = 331 ∨ r = 337 ∨ r = 347) := by
  have h : ∀ r ∈ Finset.Ico 211 349, Nat.Prime r → r = 239 ∨ r = 241 ∨ r = 251 ∨ r = 257 ∨ r = 263 ∨ r = 269 ∨
      (r = 211 ∨ r = 223 ∨ r = 227 ∨ r = 229 ∨ r = 233 ∨ r = 271 ∨ r = 277 ∨ r = 281 ∨ r = 283 ∨ r = 293 ∨ r = 307 ∨ r = 311 ∨ r = 313 ∨ r = 317 ∨ r = 331 ∨ r = 337 ∨ r = 347) := by decide +kernel
  exact h r (Finset.mem_Ico.mpr ⟨hl,hu⟩) hr

private def primePrefix (e f a b : ℕ) : List (ℕ × ℕ) :=
  [(3,1),(5,1),(13,1),(19,e+1),(23,f+1),(31,a+1),(53,b+1)]

private theorem fits_frozen (e f a b : ℕ) : List.Forall₂ Fits frozen (primePrefix e f a b) := by
  repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals
    simp [Fits]
    decide

end OMA.Bridge53

open OMA.Bridge53

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  change (
    closes (frozen ++ [(239,1,false)]) 241 2 ∧
    closes (frozen ++ [(241,1,false)]) 243 2 ∧
    closes (frozen ++ [(251,1,false)]) 253 2 ∧
    closes (frozen ++ [(257,1,false)]) 259 2 ∧
    closes (frozen ++ [(263,1,false)]) 265 2 ∧
    closes (frozen ++ [(269,1,false)]) 271 2 ∧
    closes frozen 349 3) → closes slots 55 3
  intro h xs ys ht
  obtain ⟨h239,h241,h251,h257,h263,h269,h349⟩ := h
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
  have clearCase : excludes ([(3,1),(5,1),(13,d+1),(19,e+1),(23,f+1),(31,a+1),(53,b+1)] ++
      [(r,c+1),(p,i+1),(q,j+1)]) → False := fun exc => exc hpw hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  obtain ⟨rl,rfl⟩ := freeze hr lo hp hq (d := d) (e := e) (f := f) (a := a) (b := b)
    (c := c) (i := i) (j := j) hd
  by_cases hu : 349 ≤ r
  · exact clearCase (h349 (primePrefix e f a b) _ ⟨fits_frozen e f a b, ⟨hu,h₂,hr,ho,hh,hy₀⟩, hl⟩)
  rcases cases53 hr rl (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|hrem
  · exact clearCase (push hr hh (fits_frozen e f a b) hy₀ hlen h239)
  · exact clearCase (push hr hh (fits_frozen e f a b) hy₀ hlen h241)
  · exact clearCase (push hr hh (fits_frozen e f a b) hy₀ hlen h251)
  · exact clearCase (push hr hh (fits_frozen e f a b) hy₀ hlen h257)
  · exact clearCase (push hr hh (fits_frozen e f a b) hy₀ hlen h263)
  · exact clearCase (push hr hh (fits_frozen e f a b) hy₀ hlen h269)
  exact not_weird hr rl hrem hp hq hp₀ (by omega)
    (e := e) (f := f) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd
