import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib.Tactic

/- After the 41,43,59 prefix in Fang's search (arXiv:2207.12906),
the Euler upper bound on sigma/n forces the next prime below 127.
Use @para1lel's divisor intervals starting with the nine-divisor seed
through 43. At excess 30 a Euclidean sieve leaves 13 prefixes and
177 tail product/sigma pairs. -/
namespace OMA.Branch414359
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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 39, 41, 43]

private theorem seed_cover : Covers seed.toFinset 179 := by
  have cert : (List.range 118).all (fun i => possible seed (i+31)) = true := by decide +kernel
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
    Omit the nine seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop 9).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 179 (extra P) = true) (hs : n ≤ 179 + (extra P).sum) :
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

private abbrev B : ℕ := 6531915
private def base (r : ℕ) := B * 59 * r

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 59 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*41*43 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (rl : 61 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 59) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*59).properDivisors 359700000 := by
  exact cover_checked (P := [3,5,13,19,41,43,59]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 61 ≤ r) (ru : r ≤ 126) :
    Covers (base r).properDivisors (359000000*r) := by
  have hc : (B*59).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 59) d; omega)).symm
  have hd : ∀ x ∈ (B*59).properDivisors, x ∣ B*59 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 61 ≤ r)
    (ru : r ≤ 126) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 676000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((359000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (359000000*r-31) hlt.le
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
  | n, d :: L => decide (d + 70 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 70 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+70) := by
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 10750000)
    (zl : 39 ≤ z) (zu : z < 39 + k) :
    ∃ T ⊆ (B*59).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 43 < k
  · let A := seed.toFinset
    let L : List ℕ := [57, 59, 65, 95, 123, 129, 177, 195, 205, 215, 247, 285, 295, 533, 559, 615, 645, 741, 767, 779, 817, 885, 1121, 1235, 1599, 1677, 1763, 2301, 2337, 2419, 2451, 2537, 2665, 2795, 3363, 3705, 3835, 3895, 4085, 5289, 5605, 7257, 7611, 7995, 8385, 8815, 10127, 10621, 11505, 11685, 12095, 12255, 12685, 14573, 16815, 22919, 26445, 30381, 31447, 31863, 32981, 33497, 36285, 38055, 43719, 45961, 48203, 50635, 53105, 68757, 72865, 94341, 98943, 100491, 104017, 114595, 137883, 144609, 151905, 157235, 159315, 164905, 167485, 218595, 229805, 241015, 312051, 343785, 435461, 471705, 494715, 502455, 520085, 597493, 626639, 689415, 723045, 1306383, 1352221]
    have init : Covers A 179 := seed_cover
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 43) d h).trans_lt hgt
    have sup : k + 70 ≤ 179 + L.sum := le_trans (by omega : k + 70 ≤ 10750070) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B*59 ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B*59
  · have tab : ∀ i ∈ range 44, i.Coprime 15 → i ∣ B*59 → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 41 ∨ i = 43 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 41, 43]
      have cert : (List.range 13).all (fun i => possible L (i+39)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-39) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*59 ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 39, 41, 43]
      have cert : (List.range 19).all (fun i => possible L (i+39)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-39) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*59 ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43, 57, 59, 65]
      have cert : (List.range 41).all (fun i => possible L (i+39)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-39) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*59 ∧ ¬41 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 41]
      have cert : (List.range 43).all (fun i => possible L (i+39)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-39) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*59 ∧ ¬43 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover := first_cover
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 61 ≤ r) (ru : r ≤ 126) (kp : 0 < k)
    (ku : k ≤ 10750000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 676000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B*59 ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right ..) _) _) _
  have mlt : B*59 < base r*p*q*k := by
    have h : B*59 < base r := by unfold base B; omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : (B*59).divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 19500000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by unfold base B; omega
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr rl ru).mono sub') z lo (by omega)
  let y := (z-39)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base r)*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-39) k).trans (by omega)) kp
  have rlo : 39 ≤ z - y*k := by have := Nat.div_mul_le_self (z-39) k; unfold y; omega
  have rhi : z - y*k < 39+k := by have := Nat.lt_div_mul_add (a := z-39) kp; unfold y; omega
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

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 41^f * 43^a * 59^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 41 (f+1) * geom 43 (a+1) * geom 59 (b+1) * geom r (c+1)
private def coeff (d a r : ℕ) := 4 * geom 13 (d+1) * 4 * 42 * geom 43 (a+1) * 60 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 435461 * 59 * r
private def mBase (d a r : ℕ) := base r * (13^d * 43^a)
private def mNum (d a r : ℕ) := num r * (13^d * 43^a)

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

-- For coprime x,y try to solve x*t+1=y*u via Euclidean division.
-- This is a generator only. `rulesOut` checks the result directly.
private def trial : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y => if x = 0 then 0 else ((x - trial n (y%x) x)*y - 1)/x

-- At each exponent stop if the partial cofactor already exceeds the bound.
private def survives (d a r : ℕ) : Prop :=
  ((d = 0 ∧ a = 0 ∧ r = 61) ∨
      (d = 0 ∧ a = 0 ∧ r = 67) ∨
      (d = 0 ∧ a = 0 ∧ r = 71) ∨
      (d = 0 ∧ a = 0 ∧ r = 73) ∨
      (d = 1 ∧ a = 0 ∧ r = 73) ∨
      (d = 0 ∧ a = 0 ∧ r = 79) ∨
      (d = 0 ∧ a = 0 ∧ r = 83) ∨
      (d = 0 ∧ a = 0 ∧ r = 89) ∨
      (d = 0 ∧ a = 0 ∧ r = 97) ∨
      (d = 0 ∧ a = 0 ∧ r = 101) ∨
      (d = 0 ∧ a = 0 ∧ r = 107) ∨
      (d = 0 ∧ a = 0 ∧ r = 109) ∨
      (d = 0 ∧ a = 1 ∧ r = 109))

private instance (d a r : ℕ) : Decidable (survives d a r) := by
  unfold survives; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : (r = 61 ∨ r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113))
    (hm : factor r d e f a b c ≤ 10750000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    (((d = 0 ∧ a = 0 ∧ r = 61) ∨
      (d = 0 ∧ a = 0 ∧ r = 67) ∨
      (d = 0 ∧ a = 0 ∧ r = 71) ∨
      (d = 0 ∧ a = 0 ∧ r = 73) ∨
      (d = 1 ∧ a = 0 ∧ r = 73) ∨
      (d = 0 ∧ a = 0 ∧ r = 79) ∨
      (d = 0 ∧ a = 0 ∧ r = 83) ∨
      (d = 0 ∧ a = 0 ∧ r = 89) ∨
      (d = 0 ∧ a = 0 ∧ r = 97) ∨
      (d = 0 ∧ a = 0 ∧ r = 101) ∨
      (d = 0 ∧ a = 0 ∧ r = 107) ∨
      (d = 0 ∧ a = 0 ∧ r = 109) ∨
      (d = 0 ∧ a = 1 ∧ r = 109))) ∧ e = 0 ∧ f = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 10750000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd' : d < 7 := by
    by_contra! h
    have hh := low (13^7) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd hh (by decide)
  have he' : e < 6 := by
    by_contra! h
    have hh := low (19^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd hh (by decide)
  have hf' : f < 5 := by
    by_contra! h
    have hh := low (41^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 41 h) _) _)) _)) _)
    exact absurd hh (by decide)
  have ha' : a < 5 := by
    by_contra! h
    have hh := low (43^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 43 h) _) _)) _)
    exact absurd hh (by decide)
  have hb' : b < 5 := by
    by_contra! h
    have hh := low (59^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 59 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 61 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 7, ∀ e ∈ range 6, 13^d * 19^e ≤ 10750000 →
      ∀ f ∈ range 5, 13^d * 19^e * 41^f ≤ 10750000 →
      ∀ a ∈ range 5, 13^d * 19^e * 41^f * 43^a ≤ 10750000 →
      ∀ b ∈ range 5, 13^d * 19^e * 41^f * 43^a * 59^b ≤ 10750000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 10750000 →
      ((survives d a r) ∧ e = 0 ∧ f = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (trial 128 (num r * factor r d e f a b c) (reduced (six r d e f a b c))) := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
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

-- For the surviving prefixes, solve for the product and divisor sum of
-- the last two prime powers. Congruences modulo 2 through 9 suffice.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, 0, 61, 0, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3]
  | 0, 0, 61, 1, 0 => [2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 0, 0, 61, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 0, 61, 2, 0 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 0, 0, 61, 2, 1 => [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3]
  | 0, 0, 61, 3, 0 => [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3]
  | 0, 0, 67, 0, 0 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4]
  | 0, 0, 67, 1, 0 => [3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4]
  | 0, 0, 67, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 0, 67, 2, 0 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4]
  | 0, 0, 67, 2, 1 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4]
  | 0, 0, 67, 3, 0 => [3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4]
  | 0, 0, 71, 0, 0 => [2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2]
  | 0, 0, 71, 1, 0 => [2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2]
  | 0, 0, 71, 1, 1 => [4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4]
  | 0, 0, 71, 2, 0 => [2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2]
  | 0, 0, 71, 2, 1 => [2, 3, 2, 4, 2, 8, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2]
  | 0, 0, 71, 3, 0 => [2, 5, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2]
  | 0, 0, 73, 0, 0 => [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 0, 73, 1, 0 => [3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 13, 2, 3]
  | 0, 0, 73, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 0, 73, 2, 0 => [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 0, 73, 2, 1 => [3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 0, 73, 3, 0 => [3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3]
  | 1, 0, 73, 0, 0 => [2]
  | 1, 0, 73, 1, 0 => [2]
  | 1, 0, 73, 1, 1 => [3]
  | 1, 0, 73, 2, 0 => [2]
  | 1, 0, 73, 2, 1 => [2]
  | 1, 0, 73, 3, 0 => [2]
  | 0, 0, 79, 0, 0 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 0, 0, 79, 1, 0 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 0, 0, 79, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 0, 0, 79, 2, 0 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 0, 0, 79, 2, 1 => [3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 0, 0, 79, 3, 0 => [3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 0, 0, 83, 0, 0 => [3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4]
  | 0, 0, 83, 1, 0 => [5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 13, 2, 4]
  | 0, 0, 83, 1, 1 => [2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2]
  | 0, 0, 83, 2, 0 => [7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4]
  | 0, 0, 83, 2, 1 => [3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4]
  | 0, 0, 83, 3, 0 => [7, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 0, 0, 89, 0, 0 => [2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 9, 2]
  | 0, 0, 89, 1, 0 => [2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2]
  | 0, 0, 89, 1, 1 => [3, 2, 5, 2, 9, 2, 3, 2, 11, 2, 7, 2, 3]
  | 0, 0, 89, 2, 0 => [2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2]
  | 0, 0, 89, 2, 1 => [2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2]
  | 0, 0, 89, 3, 0 => [2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2]
  | 0, 0, 97, 0, 0 => [3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 0, 97, 1, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3]
  | 0, 0, 97, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 0, 97, 2, 0 => [3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 0, 97, 2, 1 => [3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 0, 97, 3, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3]
  | 0, 0, 101, 0, 0 => [2, 9, 2, 4, 2, 3, 2, 4, 2, 11]
  | 0, 0, 101, 1, 0 => [2, 4, 2, 3, 2, 4, 2, 13, 2, 3]
  | 0, 0, 101, 1, 1 => [7, 2, 3, 2, 8, 2, 5, 2, 3, 2]
  | 0, 0, 101, 2, 0 => [2, 5, 2, 3, 2, 13, 2, 4, 2, 3]
  | 0, 0, 101, 2, 1 => [2, 7, 2, 4, 2, 3, 2, 4, 2, 13]
  | 0, 0, 101, 3, 0 => [2, 3, 2, 8, 2, 4, 2, 3, 2, 4]
  | 0, 0, 107, 0, 0 => [5, 2, 3, 2, 5, 2, 4, 2, 3, 2]
  | 0, 0, 107, 1, 0 => [3, 2, 4, 2, 9, 2, 3, 2, 5, 2]
  | 0, 0, 107, 1, 1 => [2, 4, 2, 4, 2, 3, 2, 4, 2, 4]
  | 0, 0, 107, 2, 0 => [3, 2, 4, 2, 7, 2, 3, 2, 5, 2]
  | 0, 0, 107, 2, 1 => [5, 2, 3, 2, 5, 2, 4, 2, 3, 2]
  | 0, 0, 107, 3, 0 => [8, 2, 4, 2, 3, 2, 4, 2, 5, 2]
  | 0, 0, 109, 0, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 0, 109, 1, 0 => [2, 23, 2, 3, 2, 3, 2, 4, 2]
  | 0, 0, 109, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 0, 0, 109, 2, 0 => [2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 0, 109, 2, 1 => [2, 4, 2, 3, 2, 3, 2, 11, 2]
  | 0, 0, 109, 3, 0 => [2, 5, 2, 3, 2, 3, 2, 4, 2]
  | 0, 1, 109, 0, 0 => [5]
  | 0, 1, 109, 1, 0 => [8]
  | 0, 1, 109, 1, 1 => [2]
  | 0, 1, 109, 2, 0 => [7]
  | 0, 1, 109, 2, 1 => [5]
  | 0, 1, 109, 3, 0 => [5]
  | _, _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 61 => 145602461
  | 0, 0, 67 => 1014095843
  | 0, 0, 71 => 254527951
  | 0, 0, 73 => 1514587937
  | 1, 0, 73 => 712324709
  | 0, 0, 79 => 1493874119
  | 0, 0, 83 => 224910547
  | 0, 0, 89 => 871141009
  | 0, 0, 97 => 185279753
  | 0, 0, 101 => 1717843381
  | 0, 0, 107 => 18476923
  | 0, 0, 109 => 761428589
  | 0, 1, 109 => 202542023
  | _, _, _ => 0

private def y₀ : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 61 => 148185907
  | 0, 0, 67 => 1033581992
  | 0, 0, 71 => 259633887
  | 0, 0, 73 => 1545559310
  | 1, 0, 73 => 722918751
  | 0, 0, 79 => 1525988108
  | 0, 0, 83 => 229883960
  | 0, 0, 89 => 891119603
  | 0, 0, 97 => 189702766
  | 0, 0, 101 => 1759562953
  | 0, 0, 107 => 18936064
  | 0, 0, 109 => 780482255
  | 0, 1, 109 => 207500676
  | _, _, _ => 0

private def count : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 61 => 28
  | 0, 0, 67 => 23
  | 0, 0, 71 => 21
  | 0, 0, 73 => 19
  | 1, 0, 73 => 1
  | 0, 0, 79 => 16
  | 0, 0, 83 => 15
  | 0, 0, 89 => 13
  | 0, 0, 97 => 11
  | 0, 0, 101 => 10
  | 0, 0, 107 => 10
  | 0, 0, 109 => 9
  | 0, 1, 109 => 1
  | _, _, _ => 0

private def tailProduct (d a r j : ℕ) := t₀ d a r + coeff d a r * j
private def tailSum (d a r j : ℕ) := y₀ d a r + mNum d a r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {d a r : ℕ} (hr : ((d = 0 ∧ a = 0 ∧ r = 61) ∨
      (d = 0 ∧ a = 0 ∧ r = 67) ∨
      (d = 0 ∧ a = 0 ∧ r = 71) ∨
      (d = 0 ∧ a = 0 ∧ r = 73) ∨
      (d = 1 ∧ a = 0 ∧ r = 73) ∨
      (d = 0 ∧ a = 0 ∧ r = 79) ∨
      (d = 0 ∧ a = 0 ∧ r = 83) ∨
      (d = 0 ∧ a = 0 ∧ r = 89) ∨
      (d = 0 ∧ a = 0 ∧ r = 97) ∨
      (d = 0 ∧ a = 0 ∧ r = 101) ∨
      (d = 0 ∧ a = 0 ∧ r = 107) ∨
      (d = 0 ∧ a = 0 ∧ r = 109) ∨
      (d = 0 ∧ a = 1 ∧ r = 109))) :
    ∀ w ∈ range (count d a r), ∀ i ∈ range 4, ∀ j ∈ range 2, j ≤ i → i+j ≤ 3 →
      let m := (moduli d a r i j).getD w 0
      0 < m ∧ impossible m (tailProduct d a r w) (tailSum d a r w) i j = true := by
  rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {d a r w i j : ℕ} (hr : ((d = 0 ∧ a = 0 ∧ r = 61) ∨
      (d = 0 ∧ a = 0 ∧ r = 67) ∨
      (d = 0 ∧ a = 0 ∧ r = 71) ∨
      (d = 0 ∧ a = 0 ∧ r = 73) ∨
      (d = 1 ∧ a = 0 ∧ r = 73) ∨
      (d = 0 ∧ a = 0 ∧ r = 79) ∨
      (d = 0 ∧ a = 0 ∧ r = 83) ∨
      (d = 0 ∧ a = 0 ∧ r = 89) ∨
      (d = 0 ∧ a = 0 ∧ r = 97) ∨
      (d = 0 ∧ a = 0 ∧ r = 101) ∨
      (d = 0 ∧ a = 0 ∧ r = 107) ∨
      (d = 0 ∧ a = 0 ∧ r = 109) ∨
      (d = 0 ∧ a = 1 ∧ r = 109))) (hw : w < count d a r) (p q : ℕ)
    (hij : i+j ≤ 3) (hji : j ≤ i)
    (ht : tailProduct d a r w = p^(i+1)*q^(j+1))
    (hy : tailSum d a r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli d a r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {d a r t y : ℕ} (hr : ((d = 0 ∧ a = 0 ∧ r = 61) ∨
      (d = 0 ∧ a = 0 ∧ r = 67) ∨
      (d = 0 ∧ a = 0 ∧ r = 71) ∨
      (d = 0 ∧ a = 0 ∧ r = 73) ∨
      (d = 1 ∧ a = 0 ∧ r = 73) ∨
      (d = 0 ∧ a = 0 ∧ r = 79) ∨
      (d = 0 ∧ a = 0 ∧ r = 83) ∨
      (d = 0 ∧ a = 0 ∧ r = 89) ∨
      (d = 0 ∧ a = 0 ∧ r = 97) ∨
      (d = 0 ∧ a = 0 ∧ r = 101) ∨
      (d = 0 ∧ a = 0 ∧ r = 107) ∨
      (d = 0 ∧ a = 0 ∧ r = 109) ∨
      (d = 0 ∧ a = 1 ∧ r = 109)))
    (hs : mBase d a r * t < 10^21) (he : mNum d a r * t + 1 = coeff d a r * y) :
    ∃ j < count d a r, tailProduct d a r j = t ∧ tailSum d a r j = y := by
  have data : t₀ d a r < coeff d a r ∧ Nat.gcd (coeff d a r) (mNum d a r) = 1 ∧
      mNum d a r * t₀ d a r + 1 = coeff d a r * y₀ d a r ∧ 10^21 ≤ mBase d a r * tailProduct d a r (count d a r) := by
    rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : mNum d a r * t + 1 ≡ mNum d a r * t₀ d a r + 1 [MOD coeff d a r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff d a r
  have tr : tailProduct d a r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct d a r (count d a r) ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {d a r p q i j : ℕ} (hr : ((d = 0 ∧ a = 0 ∧ r = 61) ∨
      (d = 0 ∧ a = 0 ∧ r = 67) ∨
      (d = 0 ∧ a = 0 ∧ r = 71) ∨
      (d = 0 ∧ a = 0 ∧ r = 73) ∨
      (d = 1 ∧ a = 0 ∧ r = 73) ∨
      (d = 0 ∧ a = 0 ∧ r = 79) ∨
      (d = 0 ∧ a = 0 ∧ r = 83) ∨
      (d = 0 ∧ a = 0 ∧ r = 89) ∨
      (d = 0 ∧ a = 0 ∧ r = 97) ∨
      (d = 0 ∧ a = 0 ∧ r = 101) ∨
      (d = 0 ∧ a = 0 ∧ r = 107) ∨
      (d = 0 ∧ a = 0 ∧ r = 109) ∨
      (d = 0 ∧ a = 1 ∧ r = 109)))
    (hp : 63 ≤ p) (hcp : p ≤ q)
    (hs : mBase d a r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum d a r * (p^(i+1)*q^(j+1)) + 1 = coeff d a r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 3 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 6 ≤ i+1+(j+1))).trans low
    have lowM : 23500000000 ≤ mBase d a r := by rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 6).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private theorem lower {r d e f a b c p q i j : ℕ}
    (hsml : (r = 61 ∨ r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113))
    (hp : 63 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 10750000)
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
  obtain ⟨h6, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r d 0 0 a 0 0 = 13^d * 43^a by simp [factor]] at hs claim
  have key : six r d 0 0 a 0 0 = 5 * coeff d a r := by
    rcases h6 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*41^(f+1)*43^(a+1)*59^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 61 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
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

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 61 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 41 (f+1) * geom 43 (a+1) * geom 59 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 59 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*41^(f+1)*43^(a+1)*59^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*41^(f+1)*43^(a+1)) (59^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*41^(f+1)) (43^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (41^(f+1)) from by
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
    geom_eq (by decide : Nat.Prime 41), geom_eq (by decide : Nat.Prime 43),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 61 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 61 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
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

private theorem cutoff {r d e f a b c p q i j z : ℕ} (hr : r.Prime) (rl : 61 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q)
    (he : ∑ x ∈ (core r d e f a b c * p^(i+1) * q^(j+1)).divisors, x =
      2*(core r d e f a b c * p^(i+1) * q^(j+1)) + (z+1)) : r ≤ 126 := by
  by_contra! hh
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
    core_sum hr rl] at he
  have h₀ : 15*24 ≤ 24*(3*5) := by decide
  have h₁ := ratio h₀ (geometric (by decide : 1 ≤ 13) le_rfl (d+1))
  have h₂ := ratio h₁ (geometric (by decide : 1 ≤ 19) le_rfl (e+1))
  have h₃ := ratio h₂ (geometric (by decide : 1 ≤ 41) le_rfl (f+1))
  have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 43) le_rfl (a+1))
  have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 59) le_rfl (b+1))
  have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 127) (by omega : 127 ≤ r) (c+1))
  have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 127) (by omega : 127 ≤ p) (i+1))
  have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 127) (by omega : 127 ≤ q) (j+1))
  rw [he] at h₈
  unfold core at h₈
  omega

private theorem bounds {r p q k : ℕ} (hp : 63 ≤ p) (hq : 63 ≤ q) (rl : 61 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 10750000 ∧ q ≤ 676000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 1481000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*59) rl) hp)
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
    (rl : 61 ≤ r)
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
  have pl : 63 ≤ p := by omega
  obtain ⟨ku, qu⟩ := bounds pl (pl.trans hlt.le) rl kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r d e f a b c ≤ 10750000 := by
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
  have ru := cutoff hr rl hp hq hp₀ hlt (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) (z:=z) excess
  have tab : ∀ r ∈ range 127, r.Prime → 61 ≤ r → (r = 61 ∨ r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109 ∨ r = 113) := by decide +kernel
  have path := tab r (mem_range.mpr (by omega)) hr rl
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
    exact lower path pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 59 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
        ((show Nat.Coprime 15 41 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 43 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 59 := by decide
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false),(43,1,false),(59,1,false)]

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

end OMA.Branch414359

open OMA.Branch414359

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  change closes slots 61 3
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

