import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H4.R1.H3.R1.H3.R1
-- Credit: @para1lel

/-
With M = 29557589685, write n = M*p*q*k. Deficiency fixes the exponents of
13 and 19. We obtain p ≥ 378 and k ≤ 237000, so the two tail exponents add to
at most four. Lift a proper-divisor subset-sum interval for M first by p and q,
then by k. For k dividing 713, use separate residue witnesses. Finally exclude
excess 30 using the simultaneous congruences on the product of the two tail
prime powers and its divisor sum.
-/

namespace OMA.Core67x167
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
private def base (r : ℕ) := B * 67 * r

private theorem small_cover : Covers B.properDivisors 2000000 := by
  exact cover_checked (P := [3,5,13,19,23,31]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prefix_cover {r : ℕ} (hr : r = 167) :
    Covers (base r).properDivisors 20000000000 := by
  apply cover_checked (P := [3,5,13,19,23,31,67,r])
  all_goals subst r; decide +kernel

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 67 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (hr : r = 167)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 67) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

private theorem blocks {r p q : ℕ} (hr : r = 167)
    (hp : p.Prime) (hq : q.Prime) (hl : 378 ≤ p) (hlt : p < q) (hu : q ≤ 100000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have hm : M ≤ 30000000000 := by unfold M; subst r; decide
  have mp : 0 < M := by unfold M; subst r; decide
  have hcov := prefix_cover hr
  have cp := coprime_base hr hp (by omega)
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hr hq (by omega), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound := Nat.mul_le_mul_right p hm
  have h1 := hcov.scale hcov (by decide) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by decide) hq.pos (by omega) (scaled_disjoint left hq cq)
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

/-- If k divides the base, it can only use 23 and 31. For each of those
    factors choose residue summands off the multiples of k. -/
private theorem residue {k z : ℕ} (hk : k.Coprime 3705) (hne : k ≠ 1) (hu : k ≤ 237000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hd : k ∣ B
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 3705 * 713 from hd)
    have tab : ∀ i ∈ range 714, i ∣ 713 → i ≠ 1 → i = 23 ∨ i = 31 ∨ i = 713 := by decide +kernel
    have small := Nat.le_of_dvd (by decide : 0 < 713) div
    rcases tab k (mem_range.mpr (by omega)) div hne with rfl | rfl | rfl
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
      have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, x ∣ B ∧ ¬713 ∣ x := by decide +kernel
      obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 31 ≤ 820) (by decide))
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r = 167) (kp : 0 < k)
    (ku : k ≤ 237000) (ck : k.Coprime 3705) (hp : p.Prime) (hq : q.Prime)
    (hl : 378 ≤ p) (hlt : p < q) (hu : q ≤ 100000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr hp hq hl hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base r*p*q*k := by
    have h : B < base r := by subst r; decide
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 20000000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by subst r; decide
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr).mono sub') z lo hsmall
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

private def factor (r f a b c : ℕ) := 23^f * 31^a * 67^b * r^c
private def coeff (r f a b c : ℕ) := 224 * geom 23 (f+1) * geom 31 (a+1) * geom 67 (b+1) * geom r (c+1)
private def num (r : ℕ) := 176111 * 67 * r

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

private def witness : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0, 1 => 5868308587
  | 0, 0, 0, 2 => 1486476201629
  | 0, 0, 2, 0 => 2610977197349
  | 0, 1, 0, 0 => 27703030931
  | 0, 1, 0, 1 => 1518187023925
  | 0, 1, 2, 0 => 95353217579579
  | 0, 3, 0, 0 => 9901882023251
  | 1, 0, 0, 0 => 14229756859
  | 1, 0, 0, 1 => 5560895453901
  | 1, 0, 2, 0 => 178818910996003
  | 1, 1, 0, 0 => 880522816741
  | 1, 1, 0, 1 => 162600742438931
  | 2, 0, 0, 0 => 45101253629
  | 2, 0, 0, 1 => 154312898373307
  | 2, 1, 0, 0 => 10203309639779
  | 3, 0, 0, 0 => 23928936592651
  | _, _, _, _ => 0

private theorem larger {r f a b c t y : ℕ} (hr : r = 167)
    (hm : factor r f a b c ≤ 237000)
    (he : num r * factor r f a b c * t + 1 = coeff r f a b c * y)
    (hl : base r * factor r f a b c * t < 10^21) : f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r f a b c → n ≤ 237000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hf : f < 4 := by
    by_contra! h
    exact absurd (low (23^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow 23 h) _) _) _)) (by decide)
  have ha : a < 4 := by
    by_contra! h
    exact absurd (low (31^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)) (by decide)
  have hb : b < 3 := by
    by_contra! h
    exact absurd (low (67^3) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 67 h) _) _)) (by decide)
  have hc : c < 3 := by
    by_contra! h
    have rr := low (r^3) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    subst r; exact absurd rr (by decide)
  have tab : ∀ f ∈ range 4, ∀ a ∈ range 4, ∀ b ∈ range 3, ∀ c ∈ range 3, factor r f a b c ≤ 237000 →
      (f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (coeff r f a b c) (num r * factor r f a b c) (witness f a b c) := by
    subst r; decide +kernel
  refine (tab f (mem_range.mpr hf) a (mem_range.mpr ha) b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num r = base r := by subst r; decide
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

/-- The product and geometric sums of two tail powers must agree even
    after reducing their prime bases modulo m. -/
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun p => (List.range m).all fun q =>
    decide (p^(i+1)*q^(j+1) % m = t % m → geom p (i+1)*geom q (j+1) % m ≠ y % m)

private def modulus (h i j : ℕ) : ℕ :=
  let row : List ℕ :=
    if i+j = 0 then [2,3,2,5,2,3,2,3,2,4,2,3,2,3,2,7,2]
    else if i+j = 1 then [2,3,2,4,2,3,2,3,2,7,2,3,2,3,2,4,2]
    else if i = 1 ∧ j = 1 then [3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3]
    else [2,3,2,7,2,3,2,3,2,4,2,3,2,3,2,5,2]
  row[h]?.getD 0

private def t₀ : ℕ := 1864547789
private def y₀ : ℕ := 1869492999

private def tailProduct (r j : ℕ) := t₀ + coeff r 0 0 0 0 * j
private def tailSum (r j : ℕ) := y₀ + num r * j

set_option maxRecDepth 4096 in
private theorem table {r : ℕ} (hr : r = 167) :
    ∀ h ∈ range 17, ∀ i ∈ range 3, ∀ j ∈ range 3, i+j < 3 → 0 < modulus h i j ∧
      impossible (modulus h i j) (tailProduct r h) (tailSum r h) i j = true := by
  subst r; decide +kernel

private theorem geom_mod {p q m : ℕ} (h : p ≡ q [MOD m]) (i : ℕ) :
    geom p i ≡ geom q i [MOD m] := by
  induction i with
  | zero => exact Nat.ModEq.refl _
  | succ i ih => exact ih.add (h.pow _)

private theorem obstruct {r h i j : ℕ} (hr : r = 167) (hh : h < 17)
    (p q : ℕ) (hs : i+j < 3) (ht : tailProduct r h = p^(i+1)*q^(j+1))
    (hy : tailSum r h = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, hc⟩ := table hr h (mem_range.mpr hh) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hs
  let m := modulus h i j
  have check := List.all_eq_true.mp (List.all_eq_true.mp hc (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  apply of_decide_eq_true check
  · exact (hp.pow _).mul (hq.pow _)
  · exact (geom_mod hp _).mul (geom_mod hq _)

private theorem residueClass {r t y : ℕ} (hr : r = 167)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r 0 0 0 0 * y) :
    ∃ j < 17, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ < coeff r 0 0 0 0 ∧ Nat.gcd (coeff r 0 0 0 0) (num r) = 1 ∧
      num r * t₀ + 1 = coeff r 0 0 0 0 * y₀ ∧ 10^21 ≤ base r * tailProduct r 17 := by
    subst r; decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num r * t + 1 ≡ num r * t₀ + 1 [MOD coeff r 0 0 0 0] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff r 0 0 0 0
  have tr : tailProduct r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct r 17 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 167)
    (hp : 378 ≤ p) (hq : 378 ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r 0 0 0 0 * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j < 3 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.pow_le_pow_left hp (i+1)) (Nat.pow_le_pow_left hq (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by decide : 0 < 378) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ base r := by subst r; decide
    exact absurd ((Nat.mul_le_mul lowM high).trans_lt hs) (by decide)
  exact obstruct hr hw p q sum tr yr

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*67^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (hr : r = 167) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r f a b c : ℕ) : core r 0 0 f a b c = base r * factor r f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r = 167) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 67 (b+1) * geom r (c+1) := by
  have hp : r.Prime := by subst r; decide +kernel
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*67^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    subst r; decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (67^(b+1)) from by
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
    geom_eq (by decide : Nat.Prime 67), geom_eq hp]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r = 167) (f a b c : ℕ) :
    ∑ x ∈ (core r 0 0 f a b c).divisors, x = 30 * coeff r f a b c := by
  rw [core_sum hr]
  unfold coeff
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (hr : r = 167) (hp : p.Prime) (hl : r+2 ≤ p)
    (e f a b c : ℕ) : (core r 0 e f a b c).Coprime p := by
  have hh := coprime_base hr hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem freeze {r d e f a b c p q i j : ℕ} (hr : r = 167) (hp : p.Prime) (hq : q.Prime)
    (hl : r+2 ≤ p) (hpq : p ≤ q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hd : ∀ x ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    d = 0 ∧ e = 0 := by
  let X := core r d e f a b c
  have low : X < X*p^(i+1)*q^(j+1) := by
    have h₁ := one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)
    have h₂ := pow_pos hq.pos (j+1)
    exact (lt_mul_of_one_lt_right (core_pos hr ..) h₁).trans_le (Nat.le_mul_of_pos_right _ h₂)
  have sub : ∀ n : ℕ, n ∣ X → ∑ x ∈ n.divisors, x < 2*n := by
    intro n hn
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      ((Nat.le_of_dvd (core_pos hr ..) hn).trans_lt low)
  refine ⟨?_, ?_⟩
  · by_contra h
    have t := sub (core r 1 0 0 0 0 0) (core_dvd (by omega) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    rw [core_sum hr] at t
    subst r; exact absurd t (by decide)
  · by_contra he
    let A := core r 0 1 0 0 0 0
    have ha : A ∣ X := core_dvd (Nat.zero_le _) (by omega) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have dp : A*p ∣ X*p^(i+1) := mul_dvd_mul ha (dvd_pow_self _ (Nat.succ_ne_zero _))
    have pos := Nat.mul_pos (core_pos hr d e f a b c) (pow_pos hp.pos (i+1))
    have lt := lt_mul_of_one_lt_right pos (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have t := sigma_lt hd (dvd_mul_of_dvd_left dp _) ((Nat.le_of_dvd pos dp).trans_lt lt)
    unfold A at t
    rw [(core_coprime hr hp hl 1 0 0 0 0).sum_divisors_mul, core_sum hr,
      hp.divisors, sum_pair hp.ne_one.symm] at t
    subst r
    change 1123165274112 * (1+p) < 2 * (561594204015*p) at t
    have lp : 48551 ≤ p := by omega
    have lq : 48551 ≤ q := lp.trans hpq
    have h₁ := Nat.le_of_dvd pos dp
    have h₂ := Nat.le_of_dvd (pow_pos hq.pos (j+1)) (dvd_pow_self q (Nat.succ_ne_zero j))
    have bound := Nat.mul_le_mul ((Nat.mul_le_mul_left A lp).trans h₁) (lq.trans h₂)
    unfold A at bound
    exact absurd (bound.trans_lt hs) (by decide)

private theorem min_prime {r f a b c p q i j : ℕ} (hr : r = 167)
    (hp : p.Prime) (hq : q.Prime) (hl : r+2 ≤ p)
    (hd : ∀ x ∈ (core r 0 0 f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : 378 ≤ p := by
  have dvd : base r*p ∣ core r 0 0 f a b c*p^(i+1) := by
    rw [core_split]
    exact mul_dvd_mul (dvd_mul_right ..) (dvd_pow_self _ (Nat.succ_ne_zero _))
  have hpos := Nat.mul_pos (core_pos hr 0 0 f a b c) (pow_pos hp.pos (i+1))
  have lt := lt_mul_of_one_lt_right hpos (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have t := sigma_lt hd (dvd_mul_of_dvd_left dvd _) ((Nat.le_of_dvd hpos dvd).trans_lt lt)
  have s : ∑ x ∈ (base r).divisors, x = 30 * coeff r 0 0 0 0 := by rw [← core0, calc_sum hr]
  rw [(coprime_base hr hp hl).sum_divisors_mul, s, hp.divisors, sum_pair hp.ne_one.symm] at t
  subst r
  change 58958807040 * (1+p) < 2*(29557589685*p) at t
  omega

private theorem bounds {r p q k : ℕ} (hr : r = 167) (hp : 378 ≤ p) (hq : 378 ≤ q) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 237000 ∧ q ≤ 100000000 := by
  have hbase : 29557589685 ≤ base r := by subst r; decide
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul hbase hp) hq)
  have ql := Nat.mul_le_mul_right q (Nat.mul_le_mul hbase hp)
  constructor
  · have ht := low.trans_lt hs; omega
  · have ht := ql.trans_lt high; omega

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

private theorem lower {r f a b c p q i j z : ℕ} (hr : r = 167)
    (hp : 378 ≤ p) (hq : 378 ≤ q)
    (hfac : factor r f a b c ≤ 237000)
    (hs : base r * factor r f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (hz : 0 < z)
    (he : 30 * coeff r f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r f a b c * (p^(i+1)*q^(j+1))) + z) : 31 ≤ z := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by subst r; decide
  have he' : 30 * (coeff r f a b c * y) = 30 * (num r * factor r f a b c * t) + z := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have hd : 30 ∣ z := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr
    (show 30 ∣ 30 * (num r * factor r f a b c * t) + z from he' ▸ dvd_mul_right _ _)
  by_contra! hz'
  have z30 : z = 30 := le_antisymm (by omega) (Nat.le_of_dvd hz hd)
  have claim : num r * factor r f a b c * t + 1 = coeff r f a b c * y := by
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30) (by rw [z30] at he'; rw [mul_add, mul_one, ← he'])
  obtain ⟨rfl, rfl, rfl, rfl⟩ := larger hr hfac claim hs
  rw [show factor r 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  exact noThirty hr hp hq hs claim

private theorem not_weird {r f a b c p q i j : ℕ} (hr : r = 167) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r 0 0 f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r 0 0 f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ d ∈ (core r 0 0 f a b c*p^(i+1)*q^(j+1)).properDivisors, d.Deficient) : False := by
  have hl := min_prime hr hp hq hp₀ hd
  have ql : 378 ≤ q := hl.trans hlt.le
  let k := factor r f a b c * p^i * q^j
  let n := core r 0 0 f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  obtain ⟨ku, qu⟩ := bounds hr hl ql kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r f a b c ≤ 237000 := by
    have d : factor r f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp d).trans ku
  have cp := (core_coprime hr hp hp₀ 0 f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime hr hq (hp₀.trans hlt.le) 0 f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos hr ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have lo : 31 ≤ z+1 := by
    unfold n at excess
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, calc_sum hr,
      geom_eq hp, geom_eq hq, mul_assoc (30 * _), core_split, mul_assoc (base r * _)] at excess
    rw [core_split, mul_assoc (base r * _)] at hs
    exact lower hr hl ql hfac hs (Nat.succ_pos _) excess
  have ck : k.Coprime 3705 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 3705 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 3705 ∣ B)
    have cr : Nat.Coprime 3705 r := by subst r; decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((show Nat.Coprime 3705 23 by decide).pow_right f).mul_right
      ((show Nat.Coprime 3705 31 by decide).pow_right a)).mul_right
      ((show Nat.Coprime 3705 67 by decide).pow_right b)).mul_right (cr.pow_right c)).mul_right
      (cp'.pow_right i)).mul_right (cq'.pow_right j)
  obtain ⟨T, hT, he⟩ := lift_blocks hr kp ku ck hp hq hl hlt qu (z+1) lo hi
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos hr ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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

private theorem closed {r : ℕ} (hr : r = 167) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ Fits [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false),
        (23, 1, false), (31, 1, false), (67, 1, false), (r, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (r+2)) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys hfit _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨d, _, rfl, h₃⟩ := free_slot h₂
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨a, _, rfl, h₆⟩ := free_slot h₅
  obtain ⟨b, _, rfl, h₇⟩ := free_slot h₆
  obtain ⟨c, _, rfl, h₈⟩ := free_slot h₇
  obtain rfl := List.forall₂_nil_left_iff.mp h₈
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  intro hs hw hd
  obtain ⟨rfl, rfl⟩ := freeze hr hp hq hp₀ (by omega) (d := d) (e := e) (f := f) (a := a) (b := b)
    (c := c) (i := i) (j := j) hs hd
  exact not_weird hr hp hq hp₀ (by omega) (f := f) (a := a) (b := b) (c := c) (i := i) (j := j) hs hw hd

end OMA.Core67x167

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  exact OMA.Core67x167.closed (r := 167) rfl
