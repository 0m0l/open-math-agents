import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Tactic

-- Credit: @para1lel
/- For prefix 3,5,13,19,23,31,73 this lowers the cutoff to 169 using the
interval method of @para1lel for 53 and Fang's excess argument (arXiv:2207.12906).
Primality puts r at least at 173, so the supplied case handles 13². If 13 occurs
once there are seven new primes. Deficiency forces the next prime p ≥ 208 and
hence k ≤ 700000 for the repeated part. Excess 30 leaves six squarefree cores,
with at most fourteen possible pairs of products and divisor sums per core.
Small moduli rule out those pairs. Other excesses are subset sums.
-/
namespace OMA.Upper3173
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
private def base (r : ℕ) := B * 73 * r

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 73 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (_hr : r.Prime) (rl : 173 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 73) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*73).properDivisors 180000000 := by
  exact cover_checked (P := [3,5,13,19,23,31,73]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 173 ≤ r) (ru : r ≤ 20500) :
    Covers (base r).properDivisors (170000000*r) := by
  have hc : (B*73).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 73) d; omega)).symm
  have hd : ∀ x ∈ (B*73).properDivisors, x ∣ B*73 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 173 ≤ r)
    (ru : r ≤ 20500) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 145000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base hr rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((170000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (170000000*r-31) hlt.le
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
private theorem residue {k z : ℕ} (hk : k.Coprime 195) (hne : k ≠ 1) (hu : k ≤ 700000)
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

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 173 ≤ r) (ru : r ≤ 20500) (kp : 0 < k)
    (ku : k ≤ 700000) (ck : k.Coprime 195) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 145000000)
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
  by_cases hsmall : z + 31 ≤ 24000000000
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

private def factor (r e f a b c : ℕ) := 19^e * 23^f * 31^a * 73^b * r^c
private def six (r e f a b c : ℕ) := 56 * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 73 (b+1) * geom r (c+1)
private def coeff (r : ℕ) := 224 * 24 * 32 * 74 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 176111 * 73 * r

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

private def w173 : ℕ → ℕ
  | 19 => 61201498559
  | 23 => 48053751643
  | 31 => 23804763443
  | 73 => 14386553285
  | 173 => 273394578049
  | 361 => 298818266405
  | 437 => 4346236066969
  | 529 => 710868029789
  | 589 => 2711835364193
  | 713 => 867467667013
  | 1387 => 13586166890951
  | 1679 => 157375722115
  | 2263 => 2801574442907
  | 3287 => 36486055816603
  | 3979 => 6730078544167
  | 5363 => 2247887995231
  | 6859 => 58155912240359
  | 8303 => 8166692343331
  | 10051 => 21228015498959
  | 11191 => 16105047237179
  | 12167 => 5345632259755
  | 12629 => 5313664929913
  | 13547 => 118477210737895
  | 16399 => 34423811469059
  | 26353 => 41037170292221
  | 29791 => 29011693008371
  | 31901 => 21828233505745
  | 38617 => 64546621239413
  | 42997 => 103427368420697
  | 52049 => 45553926883165
  | 62453 => 115863392251225
  | 75601 => 611604867263261
  | 91517 => 187208579037553
  | 101897 => 1084938138634117
  | 123349 => 28211656599737
  | 130321 => 190775160902237
  | 157757 => 270115062038449
  | 190969 => 232576465853909
  | 212629 => 564297870714425
  | 231173 => 296947693129225
  | 239951 => 536325305628355
  | 257393 => 226447896211837
  | 290467 => 560954274674159
  | 311581 => 62593222698833
  | 377177 => 649988921324917
  | 389017 => 262160748235445
  | 391499 => 119539423392871
  | 500707 => 1634462574494639
  | 566029 => 1120519854171041
  | 606119 => 1050320724980491
  | 685193 => 324971007721477
  | _ => 0

private def w179 : ℕ → ℕ
  | 19 => 33300008225
  | 23 => 2315857669
  | 31 => 16412552237
  | 73 => 128589751259
  | 179 => 326369444929
  | 361 => 345647443067
  | 437 => 64870381447
  | 529 => 287189860163
  | 589 => 886708108991
  | 713 => 1148989582939
  | 1387 => 233514251801
  | 1679 => 2177260839133
  | 2263 => 2702832863429
  | 3401 => 4896222199003
  | 4117 => 3568385176935
  | 5549 => 12367770307999
  | 6859 => 8601246613241
  | 8303 => 16146908967229
  | 10051 => 17772048960017
  | 11191 => 2594172897317
  | 12167 => 11210811460021
  | 13067 => 16019613094969
  | 13547 => 6251995789465
  | 16399 => 31768085396573
  | 26353 => 19461845372579
  | 29791 => 27708369849197
  | 31901 => 41952086436175
  | 32041 => 39406913534267
  | 38617 => 13257741753131
  | 42997 => 80806064762567
  | 52049 => 29970228856963
  | 64619 => 32597559621913
  | 78223 => 809148784468445
  | 94691 => 138981283508017
  | 105431 => 157580670428485
  | 127627 => 183349353236921
  | 130321 => 263733430443587
  | 157757 => 78806885387119
  | 190969 => 327936528103883
  | 212629 => 423341066663399
  | 231173 => 184433741201431
  | 248273 => 1468741228315651
  | 257393 => 7900301560099
  | 300541 => 456388840731695
  | 311581 => 704628932100047
  | 377177 => 426594365486251
  | 389017 => 517694636640491
  | 405077 => 297622322566567
  | 500707 => 1083588088228145
  | 566029 => 166364322251903
  | 606119 => 36944080843093
  | 608779 => 1159261713340217
  | 685193 => 639256632877339
  | _ => 0

private def w181 : ℕ → ℕ
  | 181 => 217067635441
  | 3439 => 3394027276651
  | 4163 => 590638869047
  | 5611 => 4105646631151
  | 13213 => 5466746133865
  | 79097 => 210585686354381
  | 95749 => 125799887114977
  | 106609 => 438746138928565
  | 129053 => 48909444648233
  | 251047 => 1290766001126419
  | 303899 => 627895343692415
  | 409603 => 680456130294391
  | _ => 0

private def w191 : ℕ → ℕ
  | 19 => 34331333549
  | 23 => 20120244289
  | 31 => 52213117769
  | 73 => 109298550047
  | 361 => 100701771071
  | 437 => 162605990107
  | 529 => 1077102317927
  | 589 => 2414899192499
  | 713 => 1302120965023
  | 1387 => 8156293922885
  | 1679 => 846949875769
  | 2263 => 4905110493953
  | 6859 => 35209071817637
  | 8303 => 20329396069657
  | 10051 => 4348694305757
  | 11191 => 27417241765601
  | 12167 => 4295868709681
  | 13547 => 17407095656389
  | 16399 => 22418994800057
  | 26353 => 5978033813831
  | 29791 => 18835761213833
  | 31901 => 118266268991491
  | 36481 => 83424217696343
  | 38617 => 54177046520879
  | 42997 => 276642836566811
  | 52049 => 25665510628519
  | 130321 => 25681559938151
  | 157757 => 1936533068440483
  | 190969 => 356744812384847
  | 212629 => 2598874698490811
  | 231173 => 2216837632469035
  | 257393 => 392252588250055
  | 311581 => 687422473712771
  | 377177 => 519903907662511
  | 389017 => 521890862741231
  | 500707 => 5481956416376957
  | 566029 => 485339002139507
  | 606119 => 1361959530651217
  | 685193 => 362769600048991
  | 693139 => 1101421607651117
  | _ => 0

private def w193 : ℕ → ℕ
  | 19 => 53062512595
  | 23 => 29839331647
  | 31 => 66057208375
  | 73 => 170648766817
  | 193 => 160881311209
  | 361 => 746982271297
  | 437 => 5099132676005
  | 529 => 716210383129
  | 589 => 4788285435085
  | 713 => 1261839184097
  | 1387 => 99141936955
  | 1679 => 1748561012039
  | 2263 => 3712806866047
  | 3667 => 15625458106771
  | 4439 => 3683863994879
  | 5983 => 8637021542647
  | 6859 => 39553402250203
  | 8303 => 16789029347431
  | 10051 => 10667636985763
  | 11191 => 11567154932383
  | 12167 => 10484430532175
  | 13547 => 21512296784411
  | 14089 => 30397025251489
  | 16399 => 30696023351239
  | 26353 => 12708347056441
  | 29791 => 24482784071671
  | 31901 => 137968867663997
  | 37249 => 62456494300969
  | 38617 => 55560617984593
  | 42997 => 475967069018725
  | 52049 => 118236300234713
  | 69673 => 11823276722305
  | 84341 => 590825286485477
  | 102097 => 72600880408153
  | 113677 => 456264911438605
  | 130321 => 202175309698585
  | 137609 => 279778585140065
  | 157757 => 977529525577949
  | 190969 => 111359479465009
  | 212629 => 981947356247749
  | 231173 => 1613184238425173
  | 257393 => 466552059652025
  | 267691 => 2301335717444347
  | 311581 => 424042092052477
  | 324047 => 215939201646599
  | 377177 => 100579066440017
  | 389017 => 7349231128465
  | 436759 => 907503645740095
  | 500707 => 5500672941132547
  | 566029 => 700199823413005
  | 606119 => 988800279030575
  | 685193 => 251772133477537
  | _ => 0

private def w197 : ℕ → ℕ
  | 19 => 190353215735
  | 23 => 13253732467
  | 31 => 40973485835
  | 73 => 164654852525
  | 361 => 461440454669
  | 437 => 2336089604641
  | 529 => 777564297221
  | 589 => 4412197757225
  | 713 => 535844440237
  | 1387 => 2776512755519
  | 1679 => 1802204027611
  | 2263 => 4356010974899
  | 6859 => 45817321550687
  | 8303 => 1486283039611
  | 10051 => 18849339636359
  | 11191 => 1311831968339
  | 12167 => 19317892849219
  | 13547 => 41883499107103
  | 16399 => 11762906018651
  | 26353 => 7292165183909
  | 29791 => 52996749563339
  | 31901 => 60299655637273
  | 38617 => 34912367514077
  | 38809 => 56672093824541
  | 42997 => 152997284738657
  | 52049 => 59233621489285
  | 130321 => 94620365103365
  | 157757 => 532463548605433
  | 190969 => 279673018708541
  | 212629 => 2179600972237505
  | 231173 => 1103527611589393
  | 257393 => 590051959327525
  | 311581 => 129676359048857
  | 377177 => 777455321149789
  | 389017 => 740584069983773
  | 500707 => 759686726202983
  | 566029 => 1272565402483049
  | 606119 => 540776330513827
  | 685193 => 271526463567853
  | _ => 0

private def w199 : ℕ → ℕ
  | 19 => 33828615253
  | 23 => 22601390729
  | 31 => 28182472657
  | 73 => 123886763479
  | 199 => 398757091897
  | 361 => 29773862647
  | 437 => 567159932531
  | 529 => 155255357023
  | 589 => 588844251403
  | 713 => 1465303695959
  | 1387 => 2852713196461
  | 1679 => 1340684740673
  | 2263 => 445503572809
  | 3781 => 17121483681283
  | 4577 => 7484462264879
  | 6169 => 15296048772775
  | 6859 => 1145591616013
  | 8303 => 18291272518689
  | 10051 => 19422049536517
  | 11191 => 4618644778537
  | 12167 => 9943729559801
  | 13547 => 8690830416941
  | 14527 => 1658601867889
  | 16399 => 38991246916033
  | 26353 => 19805408517439
  | 29791 => 5578861905937
  | 31901 => 62912470888667
  | 38617 => 92304546151
  | 39601 => 81228150541567
  | 42997 => 34802277281971
  | 52049 => 53274789626783
  | 71839 => 25575180396625
  | 86963 => 1052353348706549
  | 105271 => 130365370330537
  | 117211 => 1003971054366493
  | 130321 => 8999190194527
  | 141887 => 154932314180081
  | 157757 => 24858505490811
  | 190969 => 96145599889543
  | 212629 => 36173152210003
  | 231173 => 115686006848579
  | 257393 => 537295577949119
  | 276013 => 1473056004379627
  | 311581 => 741241265193307
  | 334121 => 289058818766519
  | 377177 => 768480161412071
  | 389017 => 278486592205351
  | 450337 => 514733243985007
  | 500707 => 103428037839781
  | 566029 => 2091944779723
  | 606119 => 700997268544793
  | 685193 => 814141842922519
  | _ => 0

private def witness : ℕ → ℕ → ℕ
  | 173 => w173
  | 179 => w179
  | 181 => w181
  | 191 => w191
  | 193 => w193
  | 197 => w197
  | 199 => w199
  | _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem larger {r e f a b c t y : ℕ} (hr : r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199)
    (hm : factor r e f a b c ≤ 700000)
    (he : num r * factor r e f a b c * t + 1 = reduced (six r e f a b c) * y)
    (hl : base r * factor r e f a b c * t < 10^21) :
    (r = 173 ∨ r = 179 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r e f a b c → n ≤ 700000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have he' : e < 5 := by
    by_contra! h
    have hh := low (19^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 4 := by
    by_contra! h
    have hh := low (31^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)
    exact absurd hh (by decide)
  have hb : b < 4 := by
    by_contra! h
    have hh := low (73^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 73 h) _) _)
    exact absurd hh (by decide)
  have hc : c < 3 := by
    by_contra! h
    have hh := low (r^3) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 173 ≤ r) 3
    omega
  have tab : ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 4, ∀ b ∈ range 4, ∀ c ∈ range 3,
      factor r e f a b c ≤ 700000 →
      ((r = 173 ∨ r = 179 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r e f a b c)) (num r * factor r e f a b c) (witness r (factor r e f a b c)) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine (tab e (mem_range.mpr he') f (mem_range.mpr hf) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the surviving prefixes, solve for the product and divisor sum of
-- the last two prime powers. At most fourteen pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → List ℕ
  | 173, 0, 0 => [2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4]
  | 173, 1, 0 => [2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 23]
  | 173, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 173, 2, 0 => [2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4]
  | 179, 0, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3]
  | 179, 1, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 17, 2, 3]
  | 179, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 179, 2, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3]
  | 191, 0, 0 => [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3]
  | 191, 1, 0 => [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 191, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 191, 2, 0 => [2, 3, 2, 3, 2, 16, 2, 3, 2, 3, 2, 4, 2, 3]
  | 193, 0, 0 => [2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3]
  | 193, 1, 0 => [2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4]
  | 193, 1, 1 => [5, 2, 5, 2, 3, 2, 7, 2, 7, 2, 3, 2, 5, 2]
  | 193, 2, 0 => [2, 8, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5]
  | 197, 0, 0 => [2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 197, 1, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3]
  | 197, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 197, 2, 0 => [2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 199, 0, 0 => [2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4]
  | 199, 1, 0 => [2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3]
  | 199, 1, 1 => [3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2]
  | 199, 2, 0 => [2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | _, _, _ => []

private def t₀ : ℕ → ℕ
  | 173 => 1016897837
  | 179 => 1515780467
  | 191 => 296809943
  | 193 => 2405919913
  | 197 => 261792341
  | 199 => 1387749967
  | _ => 0

private def y₀ : ℕ → ℕ
  | 173 => 1021039547
  | 179 => 1522247317
  | 191 => 298180315
  | 193 => 2417158509
  | 197 => 263042763
  | 199 => 1394449181
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 173 ∨ r = 179 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199) :
    ∀ w ∈ range 14, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli r i j).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 173 ∨ r = 179 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199) (hw : w < 14) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct r w = p^(i+1)*q^(j+1))
    (hy : tailSum r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {r t y : ℕ} (hr : r = 173 ∨ r = 179 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r * y) :
    ∃ j < 14, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r ∧ Nat.gcd (coeff r) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r * y₀ r ∧ 10^21 ≤ base r * tailProduct r 14 := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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
    have tl : tailProduct r 14 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 173 ∨ r = 179 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199)
    (hp : 208 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ base r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*73^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 75 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 75 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 73 (b+1) * geom r (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*73^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (73^(b+1)) from by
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
    geom_eq (by decide : Nat.Prime 73), geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 173 ≤ r) (e f a b c : ℕ) :
    ∑ x ∈ (core r 0 e f a b c).divisors, x = 6 * six r e f a b c := by
  rw [core_sum hr (by omega)]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (hr : r.Prime) (rl : 173 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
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

private theorem prime_bound {r e f a b c p q i j : ℕ} (hr : r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    208 ≤ p := by
  have dv := core_dvd (r := r) (d' := 0) (Nat.zero_le _) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos (by omega) ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos (by omega) ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime hrp (by omega) hp hp₀ 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp (by omega), geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem bounds {r p q k : ℕ} (hp : 208 ≤ p) (hq : 208 ≤ q) (rl : 173 ≤ r) (rp : r ≤ p) (pq : p ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 700000 ∧ q ≤ 145000000 ∧ r ≤ 20500 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 6900000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*73) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  refine ⟨by have ht := ql.trans_lt high; omega, ?_⟩
  by_contra! hh
  have rr : 20500 ≤ r := by omega
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (B*73) rr) (rr.trans rp)) (rr.trans (rp.trans pq))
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

private theorem lower {r e f a b c p q i j z : ℕ} (hsml : r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199)
    (hp : 208 ≤ p) (hcp : p ≤ q) (hfac : factor r e f a b c ≤ 700000)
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
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private theorem not_weird {r e f a b c p q i j : ℕ} (hr : r.Prime) (rl : 173 ≤ r)
    (path : r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r 0 e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r 0 e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ d ∈ (core r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, d.Deficient) : False := by
  have hl := prime_bound path hr hp hq hp₀ hd
  have ql : 208 ≤ q := hl.trans hlt.le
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
  have hfac : factor r e f a b c ≤ 700000 := by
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
      ((show Nat.Coprime 195 73 by decide).pow_right b)).mul_right (cr.pow_right c)).mul_right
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
    have mo : Odd (base r) := Odd.mul (by decide : Odd (B*73)) rOdd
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false),(73,1,false)]

private abbrev frozen : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,false),(23,1,false),(31,1,false),(73,1,false)]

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

private abbrev repeated : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,2,false),(19,1,false),(23,1,false),(31,1,false),(73,1,false)]

private theorem fits_repeated (d e f a b : ℕ) : List.Forall₂ Fits repeated
    [(3,1),(5,1),(13,d+2),(19,e+1),(23,f+1),(31,a+1),(73,b+1)] := by
  repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals
    simp [Fits]
    decide

private theorem cases3173 {r : ℕ} (hr : r.Prime) (hl : 173 ≤ r) (hu : r < 201) :
    r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 := by
  have h : ∀ r ∈ Finset.Ico 173 201, Nat.Prime r →
      r = 173 ∨ r = 179 ∨ r = 181 ∨ r = 191 ∨ r = 193 ∨ r = 197 ∨ r = 199 := by decide +kernel
  exact h r (Finset.mem_Ico.mpr ⟨hl,hu⟩) hr

private def primePrefix (e f a b : ℕ) : List (ℕ × ℕ) :=
  [(3,1),(5,1),(13,1),(19,e+1),(23,f+1),(31,a+1),(73,b+1)]

private theorem fits_frozen (e f a b : ℕ) : List.Forall₂ Fits frozen (primePrefix e f a b) := by
  repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals
    simp [Fits]
    decide

end OMA.Upper3173

open OMA.Upper3173

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  change (closes repeated 173 3 ∧ closes frozen 201 3) → closes slots 169 3
  intro h xs ys ht
  obtain ⟨hre,h201⟩ := h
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
  have clearCase : excludes ([(3,1),(5,1),(13,d+1),(19,e+1),(23,f+1),(31,a+1),(73,b+1)] ++
      [(r,c+1),(p,i+1),(q,j+1)]) → False := fun exc => exc hpw hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  have rl : 173 ≤ r := by
    by_contra! hu
    exact (show ∀ r ∈ Finset.Ico 169 173, ¬ Nat.Prime r by decide +kernel) r
      (Finset.mem_Ico.mpr ⟨lo, hu⟩) hr
  cases d with
  | succ d => exact clearCase (hre _ _ ⟨fits_repeated d e f a b, ⟨rl,h₂,hr,ho,hh,hy₀⟩, hl⟩)
  | zero =>
    by_cases hu : 201 ≤ r
    · exact clearCase (h201 (primePrefix e f a b) _ ⟨fits_frozen e f a b, ⟨hu,h₂,hr,ho,hh,hy₀⟩, hl⟩)
    exact not_weird hr rl (cases3173 hr rl (by omega)) hp hq hp₀ (by omega)
      (e := e) (f := f) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd
