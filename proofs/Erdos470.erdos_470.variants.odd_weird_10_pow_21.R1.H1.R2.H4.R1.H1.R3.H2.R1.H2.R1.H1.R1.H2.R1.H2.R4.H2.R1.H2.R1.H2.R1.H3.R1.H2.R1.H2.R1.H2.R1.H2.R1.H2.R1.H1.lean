import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- In Fang's search (arXiv:2207.12906) use the supplied branches only when
37 occurs twice. The interval starts at 50. To handle the varying primes
x and y, extend the base divisor list by its scaling by x*y. The maximum
weight minus the previous sum on the base list is just four.
At excess 30, divisibility by 19 excludes odd exponents on 37. For the
remaining exponents bound the least Euclidean residue of the final
product. In the sole exceptional pair use an odd divisor sum modulo 3. -/
namespace OMA.AllPowers37
open Finset

/-- All sums in the interval from 50 to `n - 50` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 50 ≤ z → z + 50 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 99 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 50 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 100 ≤ m) (hp : 0 < p) (hw : 50 * p + 100 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-50) * p) := by
  intro z lo hi
  by_cases hz : z + 50 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-50)/p) (m-50)
  have yl : 50 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 50 := min_le_right _ _
  have ylo : y * p ≤ z - 50 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 50 ≤ n := by
    unfold y
    rcases le_total ((z-50)/p) (m-50) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-50) hp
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
  | n, d :: L => decide (d + 99 ≤ n) && growth (n+d) L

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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 37, 39, 57, 65]

private theorem seed_cover : Covers seed.toFinset 254 := by
  have cert : (List.range 155).all (fun i => possible seed (i+50)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-50) (List.mem_range.mpr (by omega))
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
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).filter (fun d => decide (83 < d))).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 254 (extra P) = true) (hs : n ≤ 254 + (extra P).sum) :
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


private abbrev B : ℕ := 137085
private def base (x y r : ℕ) := B * x * y * r
private def scaleBound (x y : ℕ) := 110000 * x * y
private def denom (u v r : ℕ) := 15*(13-1)*(19-1)*(37-1)*(u-1)*(v-1)*(r-1)*(r-1)*(r-1)
private def numer (u v r : ℕ) := 24*13*19*37*u*v*r*r*r

private def Pair (x y : ℕ) :=
  x.Prime ∧ y.Prime ∧ 41 ≤ x ∧ x < 82 ∧ x < y ∧ 43 ≤ y ∧ y < 109

private def Path (x y r : ℕ) := Pair x y ∧ 47 ≤ r ∧ r < 225 ∧ y < r ∧ r.Prime ∧
  2 * denom x y r < numer x y r

private theorem pair_data {x y : ℕ} (h : Pair x y) :
    41 ≤ x ∧ x < y ∧ 0 < B*x*y ∧ 190000000 ≤ scaleBound x y := by
  obtain ⟨_,_,xl,_,xy,yl,_⟩ := h
  exact ⟨xl,xy,by unfold B; have := yl; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega),
    (by decide : 190000000 ≤ 110000*41*43).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ xl) yl)⟩

private theorem path_data {x y r : ℕ} (h : Path x y r) :
    Pair x y ∧ 47 ≤ r ∧ r ≤ 224 ∧ y < r ∧ 11300000000 ≤ base x y r ∧
    9000000000 ≤ scaleBound x y * r ∧ 9*base x y r ≤ 13*(scaleBound x y*r-50) := by
  obtain ⟨pair,rl,ru,lt,_⟩ := h
  have xl := pair.2.2.1
  have yl := pair.2.2.2.2.2.1
  have low := Nat.mul_le_mul (Nat.mul_le_mul xl yl) rl
  refine ⟨pair,rl,by omega,lt,?_⟩
  unfold base B scaleBound
  rw [mul_assoc 137085, mul_assoc 137085, mul_assoc 110000, mul_assoc 110000]
  omega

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*37 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {x y r p : ℕ} (h : Path x y r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base x y r).Coprime p := by
  obtain ⟨pair, _, _, ylt, _⟩ := path_data h
  obtain ⟨xl,xlt,_⟩ := pair_data pair
  have small : ∀ t : ℕ, 0 < t → t < p → Nat.Coprime t p := fun t pos lt =>
    (hp.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt lt) (Nat.le_of_dvd pos d))).symm
  exact (((coprime_B hp (by omega)).mul_left (small x (by omega) (by omega))).mul_left
    (small y (by omega) (by omega))).mul_left (small r (by omega) (by omega))

private theorem multiply_cover {a n p : ℕ} (h : Covers a.properDivisors (n+50))
    (hp : p.Prime) (hc : a.Coprime p) (hn : 50*p+50 ≤ n) :
    Covers (a*p).properDivisors (n*p+50) := by
  have hd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := h.scale h (by omega) hp.pos (by omega) (scaled_disjoint hd hp hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro d h'
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) d h', ?_⟩
  rcases mem_union.mp h' with h' | h'
  · exact (Nat.mem_properDivisors.mp h').2.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hb).2 hp.pos

private theorem first_cover {x y : ℕ} (h : Pair x y) :
    Covers (B*x*y).properDivisors (scaleBound x y + 50) := by
  obtain ⟨px,py,xl,xu,xy,yl,yu⟩ := h
  have start : Covers B.properDivisors (110000+50) := by
    apply cover_checked (P := [3,5,13,19,37])
    all_goals decide +kernel
  have first := multiply_cover start px (coprime_B px xl) (by omega)
  exact multiply_cover first py ((coprime_B py (by omega)).mul_left
    ((Nat.coprime_primes px py).mpr xy.ne)) (by omega)

private theorem prefix_cover {x y r : ℕ} (hr : r.Prime) (h : Path x y r) :
    Covers (base x y r).properDivisors (scaleBound x y*r) := by
  obtain ⟨pair,rl,ru,ylt,_⟩ := path_data h
  obtain ⟨xl,xlt,_,sl⟩ := pair_data pair
  have hc : (B*x*y).Coprime r := ((coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < x) d; omega)).symm).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < y) d; omega)).symm
  have hd : ∀ d ∈ (B*x*y).properDivisors, d ∣ B*x*y := fun _ h => (Nat.mem_properDivisors.mp h).1
  have init := first_cover pair
  have cov := init.scale init (by omega) hr.pos (by omega) (scaled_disjoint hd hr hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos
private theorem blocks {x y r p q : ℕ} (hr : r.Prime) (path : Path x y r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (pu : p ≤ 300000) (hu : q ≤ 1850000000) :
    Covers (base x y r*p*q).properDivisors (2*base x y r*p + 50) := by
  let M := base x y r
  obtain ⟨_, _, _, _, ml, sl, bd⟩ := path_data path
  have mp : 0 < M := by unfold M; omega
  have hcov := prefix_cover hr path
  have cp := coprime_base path hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base path hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((scaleBound x y*r-50)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p bd
  have bound' := Nat.mul_le_mul_left (scaleBound x y*r-50) hlt.le
  have ph := hp.pos
  have mp' := Nat.mul_pos mp ph
  have mass := Nat.mul_le_mul (show 8999999950 ≤ scaleBound x y*r-50 by omega) (by omega : 49 ≤ p)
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
  change z + 50 ≤ 2*M*p + 50 at hi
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
  | n, d :: L => decide (d + 100 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 100 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+100) := by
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

private def coins : List ℕ := seed ++ extra [3,5,13,19,37]

private def steps : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d::L => decide (d ≤ n) && steps (n+d) L

private theorem wide_scaled {L : List ℕ} {n start f : ℕ}
    (hw : steps n L = true) (lo : n*f + 100 ≤ start) :
    wide start (L.map (· * f)) = true := by
  induction L generalizing n start with
  | nil => rfl
  | cons a L ih =>
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [List.map_cons, wide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by have := Nat.mul_le_mul_right f hw.1; omega, ih hw.2 (by rw [add_mul]; omega)⟩

private theorem wide_append {A C : List ℕ} {n : ℕ} (ha : wide n A = true)
    (hc : wide (n + A.sum) C = true) : wide n (A ++ C) = true := by
  induction A generalizing n with
  | nil => simpa using hc
  | cons a A ih =>
    simp only [wide, Bool.and_eq_true] at ha
    simp only [List.cons_append, wide, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [add_assoc] using hc)⟩

private theorem large_residue {x y k z : ℕ} (pair : Pair x y) (ku : k ≤ 37000000)
    (kl : 65 < k) (zl : 50 ≤ z) (zu : z < 50 + k) :
    ∃ T ⊆ (B*x*y).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  let A := seed.toFinset
  let L := extra [3,5,13,19,37]
  let S := coins.map (· * (x*y))
  have xylo := Nat.mul_le_mul pair.2.2.1 pair.2.2.2.2.2.1
  have xyhi := Nat.mul_le_mul pair.2.2.2.1.le pair.2.2.2.2.2.2.le
  have pos : 0 < x*y := by omega
  have pB : 0 < B*x*y := (pair_data pair).2.2.1
  have base : ∀ d ∈ coins, d ∣ B ∧ 0 < d := by decide +kernel
  have sub : ∀ d ∈ S, x ∣ d ∧ d ∣ B*x*y ∧ 0 < d := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hd
    exact ⟨dvd_mul_of_dvd_right (dvd_mul_right ..) _, by rw [mul_assoc B]; exact mul_dvd_mul_right (base m hm).1 _,
      Nat.mul_pos (base m hm).2 pos⟩
  have dis : List.Disjoint coins S := by
    intro d hd he
    exact pair.1.coprime_iff_not_dvd.mp (coprime_B pair.1 pair.2.2.1).symm
      ((sub d he).1.trans (base d hd).1)
  have nd : (seed ++ (L ++ S)).Nodup := by
    rw [← List.append_assoc]
    apply List.nodup_append.mpr
    have hc : coins.Nodup := by decide +kernel
    exact ⟨hc, hc.map (fun _ _ h => Nat.eq_of_mul_eq_mul_right pos h), fun _ ha _ hb h => dis ha (h.symm ▸ hb)⟩
  obtain ⟨_,nl,ds⟩ := List.nodup_append.mp nd
  have top : L.sum = 118021 := by decide +kernel
  have mass : S.sum = 118275*(x*y) := by
    unfold S
    rw [List.sum_map_mul_right, show (coins.map (fun i => i)).sum = 118275 from by decide +kernel]
  have wideS : wide (254+L.sum) S = true :=
    wide_scaled (n := 4) (by decide +kernel) (by omega)
  have wideL := wide_append (by decide +kernel : wide 254 L = true) wideS
  have small : ∀ d ∈ A, d < k := fun d h => ((by decide : ∀ w ∈ A, w ≤ 65) d h).trans_lt kl
  obtain ⟨F,hF,km,cov⟩ := stop_before seed_cover small nl
    (fun d h hd => ds d (List.mem_toFinset.mp hd) d h rfl) wideL
    (by rw [List.sum_append]; omega : k+100 ≤ 254+(L++S).sum)
  obtain ⟨T,ht,e⟩ := cov z zl (by omega)
  have dvd : ∀ d ∈ T, d ∣ B*x*y ∧ 0 < d := by
    intro d hd
    have h := hF (ht hd)
    rw [← List.toFinset_append, ← List.append_assoc, List.mem_toFinset, List.mem_append] at h
    rcases h with h | h
    · exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (base d h).1 _) _, (base d h).2⟩
    exact (sub d h).2
  exact ⟨T, fun d h => Nat.mem_divisors.mpr ⟨(dvd d h).1,pB.ne'⟩,
    fun d h hk => (not_le_of_gt (km d (ht h))) (Nat.le_of_dvd (dvd d h).2 hk), e⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem short_residues : ∀ k ∈ Ico 1 66, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible (seed.filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  decide +kernel

private theorem shift {k z x y : ℕ} (pair : Pair x y) (kp : 0 < k)
    (ku : k ≤ 37000000) (hz : 8999999950 < z) :
    ∃ j, 50 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ (B*x*y).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 65 < k
  · let j := (z-50)/k
    have hj := Nat.div_mul_le_self (z-50) k
    have rlo : 50 ≤ z - j*k := by unfold j; omega
    have rhi : z - j*k < 50+k := by have := Nat.lt_div_mul_add (a := z-50) kp; unfold j; omega
    exact ⟨j,(Nat.le_div_iff_mul_le kp).mpr (by omega), hj.trans (Nat.sub_le ..),
      large_residue pair ku big rlo rhi⟩
  obtain ⟨m,hm,w⟩ := short_residues k (mem_Ico.mpr ⟨kp,by omega⟩) (z%k)
    (mem_range.mpr (Nat.mod_lt z kp))
  have ml := mem_range.mp hm
  have hl : 53 ≤ z/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have d := Nat.mod_add_div z k
  rw [mul_comm k] at d
  have mlt : m ≤ z/k := by omega
  have tm : (z/k-m)*k = z/k*k-m*k := Nat.sub_mul ..
  have lt := Nat.mul_le_mul_right k mlt
  obtain ⟨T,ht,et⟩ := possible_sound (List.Nodup.filter _ (by decide : seed.Nodup)) w
  refine ⟨z/k-m,by omega,by omega,T,?_,?_,by omega⟩
  · intro d hd
    have div := (by decide : ∀ a ∈ seed, a ∣ B) d (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).1
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _, (pair_data pair).2.2.1.ne'⟩
  · intro d hd
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).2

private theorem lift_blocks {k x y r p q : ℕ} (hr : r.Prime) (path : Path x y r) (kp : 0 < k)
    (ku : k ≤ 37000000) (pu : p ≤ 300000) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 1850000000)
    (z : ℕ) (lo : 50 ≤ z) (hi : z ≤ 2*base x y r*p*k) :
    ∃ T ⊆ (base x y r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨pair, rl, _, _, lowM, lowS, _⟩ := path_data path
  have posB := (pair_data pair).2.2.1
  have block := blocks hr path hp hq hp₀ hlt pu hu
  have hm : B*x*y ∣ base x y r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right ..) _) _) _
  have mlt : B*x*y < base x y r*p*q*k := by
    have h : B*x*y < base x y r := lt_mul_of_one_lt_right posB hr.one_lt
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : (B*x*y).divisors ⊆ (base x y r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd posB hd').trans_lt mlt⟩
  by_cases hsmall : z + 50 ≤ 9000000000
  · have sub' : (base x y r).properDivisors ⊆ (base x y r*p*q*k).properDivisors := by
      have pos : 0 < base x y r := by omega
      have dt : base x y r ∣ base x y r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr path).mono sub') z lo (by omega)
  obtain ⟨j,yli,jz,T,ht,hnd,et⟩ := shift pair kp ku (by omega : 8999999950 < z)
  have yhi : j ≤ 2*(base x y r)*p := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U, hu, eu⟩ := block j yli (by omega)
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
  · rw [← sum_mul, eu]
    exact Nat.sub_add_cancel jz
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def primes82 : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
private theorem mem82 {p : ℕ} (hp : p.Prime) (lo : 41 ≤ p) (hi : p < 82) : p ∈ primes82 := by
  exact (show ∀ z ∈ Ico 41 82, Nat.Prime z → z ∈ primes82 by decide +kernel)
    p (mem_Ico.mpr ⟨lo,hi⟩) hp

private def primes109 : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]
private theorem mem109 {p : ℕ} (hp : p.Prime) (lo : 41 ≤ p) (hi : p < 109) : p ∈ primes109 := by
  exact (show ∀ z ∈ Ico 41 109, Nat.Prime z → z ∈ primes109 by decide +kernel)
    p (mem_Ico.mpr ⟨lo,hi⟩) hp

private def primes225 : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
private theorem mem225 {p : ℕ} (hp : p.Prime) (lo : 41 ≤ p) (hi : p < 225) : p ∈ primes225 := by
  exact (show ∀ z ∈ Ico 41 225, Nat.Prime z → z ∈ primes225 by decide +kernel)
    p (mem_Ico.mpr ⟨lo,hi⟩) hp

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private def factor (u v r d e g a b c : ℕ) := 13^d * 19^e * 37^g * u^a * v^b * r^c
private def six (u v r d e g a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 37 (g+1) * geom u (a+1) * geom v (b+1) * geom r (c+1)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (u v r : ℕ) := 9139 * u * v * r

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

private def accepts (u v r d e f a b c : ℕ) :=
  let y := reduced (six u v r d e f a b c)
  let x := num u v r * factor u v r d e f a b c
  rulesOut y x (trial 128 x y)

private instance (u v r d e f a b c : ℕ) : Decidable (accepts u v r d e f a b c) := by
  unfold accepts; exact inferInstanceAs (Decidable (rulesOut _ _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem fourth : ∀ u ∈ primes82, ∀ v ∈ primes109, u < v →
    ∀ r ∈ primes225, v < r → 2 * denom u v r < numer u v r →
    ∀ d ∈ range 3, ∀ e ∈ range 3, 13^d*19^e ≤ 730 →
    ∀ a ∈ range 2, 13^d*19^e*u^a ≤ 730 →
    ∀ b ∈ range 2, 13^d*19^e*u^a*v^b ≤ 730 →
    ∀ c ∈ range 2, 13^d*19^e*u^a*v^b*r^c ≤ 730 →
      accepts u v r d e 3 a b c := by
  decide +kernel

private theorem large_fourth {u v r d e a b c t y : ℕ} (hr : Path u v r)
    (hm : factor u v r d e 3 a b c ≤ 37000000)
    (he : num u v r * factor u v r d e 3 a b c * t + 1 = reduced (six u v r d e 3 a b c) * y)
    (hl : base u v r * factor u v r d e 3 a b c * t < 10^21) : False := by
  obtain ⟨⟨hu,hv,ul,uu,uv,vl,vu⟩,rl,ru,vr,rp,ratio⟩ := hr
  let k := 13^d * 19^e * u^a * v^b * r^c
  have pos : 0 < k := by unfold k; positivity
  have cap : k ≤ 730 := by
    rw [show factor u v r d e 3 a b c = 37^3*k by unfold factor k; ring] at hm
    omega
  have low : ∀ n : ℕ, n ∣ k → n ≤ 730 := fun _ h => (Nat.le_of_dvd pos h).trans cap
  have de : 13^d*19^e ≤ 730 := low _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
  have hd : d < 3 := by
    by_contra! h
    exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 13) h).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 19^e)).trans de)) (by decide)
  have hf : e < 3 := by
    by_contra! h
    exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 19) h).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 13^d)).trans de)) (by decide)
  have small : ∀ p m : ℕ, 41 ≤ p → p^m ∣ k → m < 2 := by
    intro p m pl pd
    by_contra! h
    have hh := low _ ((pow_dvd_pow p h).trans pd)
    exact absurd ((Nat.pow_le_pow_left pl 2).trans hh) (by decide)
  have ha := small u a ul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  have hb := small v b (by omega) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hc := small r c (by omega) (dvd_mul_left ..)
  have hx := fourth u (mem82 hu ul uu) v (mem109 hv (by omega) vu) uv
    r (mem225 rp (by omega) ru) vr ratio d (mem_range.mpr hd) e (mem_range.mpr hf) de
    a (mem_range.mpr ha) (low _ (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
    b (mem_range.mpr hb) (low _ (dvd_mul_right ..)) c (mem_range.mpr hc) cap
  have hbase : 15*num u v r = base u v r := by unfold num base B; ring
  exact ruled hx he (by rw [← mul_assoc,hbase]; exact hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem larger {u v r d e a b c t y : ℕ} (hr : Path u v r) (small : u = 41 ∧ v < 49)
    (hm : factor u v r d e 1 a b c ≤ 37000000)
    (he : num u v r * factor u v r d e 1 a b c * t + 1 = reduced (six u v r d e 1 a b c) * y)
    (hl : base u v r * factor u v r d e 1 a b c * t < 10^21) :
    u = 41 ∧ v = 43 ∧ r = 83 ∧ d = 0 ∧ e = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨pair,rl,ru,yr,rp,ratio⟩ := hr
  obtain ⟨xl,xy,_⟩ := pair_data pair
  have pos : 0 < r := by omega
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  have fp : 0 < factor u v r d e 1 a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor u v r d e 1 a b c → n ≤ 37000000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd' : d < 7 := by
    by_contra! h
    have hh := low (13^7) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd hh (by decide)
  have he' : e < 6 := by
    by_contra! h
    have hh := low (19^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd hh (by decide)
  have ha' : a < 5 := by
    by_contra! h
    have hh := low (u^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow u h) _) _)) _)
    exact absurd ((Nat.pow_le_pow_left xl 5).trans hh) (by decide)
  have hb' : b < 5 := by
    by_contra! h
    have hh := low (v^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow v h) _) _)
    exact absurd ((Nat.pow_le_pow_left (xl.trans xy.le) 5).trans hh) (by decide)
  have hc' : c < 5 := by
    by_contra! h
    have hh := low (r^5) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 47 ≤ r) 5
    exact absurd (this.trans hh) (by decide)
  have tab : ∀ r ∈ Ico 47 225, v < r → Nat.Prime r → 2 * denom u v r < numer u v r →
      ∀ d ∈ range 7, ∀ e ∈ range 6, 13^d * 19^e * 37^1 ≤ 37000000 →
      ∀ a ∈ range 5, 13^d * 19^e * 37^1 * u^a ≤ 37000000 →
      ∀ b ∈ range 5, 13^d * 19^e * 37^1 * u^a * v^b ≤ 37000000 →
      ∀ c ∈ range 5, factor u v r d e 1 a b c ≤ 37000000 →
      (u = 41 ∧ v = 43 ∧ r = 83 ∧ d = 0 ∧ e = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six u v r d e 1 a b c)) (num u v r * factor u v r d e 1 a b c)
        (trial 128 (num u v r * factor u v r d e 1 a b c) (reduced (six u v r d e 1 a b c))) := by
    have opt : v = 43 ∨ v = 47 :=
      (show ∀ t ∈ Ico 43 49, Nat.Prime t → t = 43 ∨ t = 47 by decide)
        v (mem_Ico.mpr ⟨pair.2.2.2.2.2.1,small.2⟩) pair.2.1
    rcases small with ⟨rfl,_⟩
    rcases opt with rfl|rfl <;> decide +kernel
  have hbase : 15*num u v r = base u v r := by unfold num base B; ring
  refine (tab r (mem_Ico.mpr ⟨rl,ru⟩) yr rp ratio d (mem_range.mpr hd') e (mem_range.mpr he')
    (low _ ?_) a (mem_range.mpr ha') (low _ ?_) b (mem_range.mpr hb') (low _ ?_)
    c (mem_range.mpr hc') hm).resolve_right ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..
  intro bad
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

private theorem geomParity {x : ℕ} (hx : Odd x) (n : ℕ) : geom x n % 2 = (n+1)%2 := by
  obtain ⟨k,hk⟩ := hx
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have h2 : x%2 = 1 := by omega
    rw [geom, Nat.add_mod, ih, Nat.pow_mod x, h2, one_pow]
    omega

private theorem oddSigma {p q i j : ℕ} (hp : Odd p) (hq : Odd q)
    (t : p^(i+1)*q^(j+1) = 1106267273)
    (s : geom p (i+1)*geom q (j+1) = 1118838757) : False := by
  have w := congrArg (· % 2) s
  have pm := geomParity hp (i+1)
  have qm := geomParity hq (j+1)
  rw [Nat.mul_mod, pm, qm] at w
  have even : (i+1)%2 = 0 ∧ (j+1)%2 = 0 := by
    have hi : (i+1+1)%2 = 0 ∨ (i+1+1)%2 = 1 := by omega
    have hj : (j+1+1)%2 = 0 ∨ (j+1+1)%2 = 1 := by omega
    rcases hi with h|h <;> rcases hj with g|g <;> rw [h,g] at w <;> omega
  let m := p^((i+1)/2)*q^((j+1)/2)
  have sq : m^2 = 1106267273 := by
    unfold m
    rw [mul_pow, ← pow_mul, ← pow_mul, show (i+1)/2*2 = i+1 by omega,
      show (j+1)/2*2 = j+1 by omega, t]
  have w' := congrArg (· % 3) sq
  rw [Nat.pow_mod] at w'
  have v : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
  rcases v with h|h|h <;> rw [h] at w' <;> norm_num at w'

private theorem uniquePair {t y : ℕ}
    (he : 244620794880 * y = 5*(49480127047*t + 1))
    (hb : 15 * 49480127047 * t < 10^21) : t = 1106267273 ∧ y = 1118838757 := by
  have hd : 48924158976 ∣ 49480127047*(t + 47817891703) := by
    refine ⟨y + 48361288290, ?_⟩
    have hh : 48924158976*y = 49480127047*t + 1 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [← mul_assoc]; exact he)
    rw [mul_add, mul_add, hh, add_assoc]
  have co : Nat.Coprime 48924158976 49480127047 := by decide +kernel
  have key := co.dvd_of_dvd_mul_left hd
  clear hd co
  obtain ⟨m,hm⟩ := key
  have ht : t = 1106267273 := by
    clear he
    have : m = 1 := by omega
    rw [this] at hm
    omega
  refine ⟨ht, ?_⟩
  rw [ht] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 244620794880) he

private theorem lower {u v r d e f a b c p q i j : ℕ}
    (hsml : Path u v r) (small : f = 1 → u = 41 ∧ v < 49) (hp : Odd p) (hq : Odd q)
    (hfac : factor u v r d e f a b c ≤ 37000000)
    (hs : base u v r * factor u v r d e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six u v r d e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base u v r * factor u v r d e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base u v r = 30*num u v r := by unfold base B num; ring
  have he' : 6 * (six u v r d e f a b c * y) = 30 * (num u v r * factor u v r d e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six u v r d e f a b c * y = 5*(num u v r * factor u v r d e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨ul,uv,_⟩ := pair_data hsml.1
  have rl := hsml.2.1
  have vl : 0 < v := by omega
  have cap : f < 5 := by
    by_contra! h
    have pos : 0 < factor u v r d e f a b c := by unfold factor; positivity
    have div : 37^5 ∣ factor u v r d e f a b c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow 37 h) _) _) _) _
    exact absurd ((Nat.le_of_dvd pos div).trans hfac) (by decide)
  have cases : f = 1 ∨ f = 3 := by
    by_contra h
    have dv : 19 ∣ geom 37 (f+1) := by
      have : f = 0 ∨ f = 2 ∨ f = 4 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    have lt : 19 ∣ six u v r d e f a b c * y :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right dv _) _) _) _) _
    have rt : 19 ∣ num u v r * factor u v r d e f a b c * t := by
      unfold num
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 19 ∣ 9139) _
    rw [claim] at lt
    omega
  rcases cases.symm with rfl | rfl
  · exact large_fourth hsml hfac hw hs
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := larger hsml (small rfl) hfac hw hs
  change 244620794880 * y = 5*(49480127047 * t + 1) at claim
  change 15 * 49480127047 * t < 10^21 at hs
  have ts := uniquePair claim hs
  exact oddSigma hp hq ts.1 ts.2

private def core (u v r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*37^(f+1)*u^(a+1)*v^(b+1)*r^(c+1)

private theorem core_pos {u v r : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (d e f a b c : ℕ) : 0 < core u v r d e f a b c := by
  have up := hu.pos
  have vp := hv.pos
  have := hr.pos
  unfold core; positivity

private theorem core_split (u v r d e f a b c : ℕ) : core u v r d e f a b c = base u v r * factor u v r d e f a b c := by
  unfold core base B factor; ring

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {u v r : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 41 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core u v r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 37 (f+1) * geom u (a+1) * geom v (b+1) * geom r (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*37^(f+1)*u^(a+1)*v^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*37^(f+1)*u^(a+1)) (v^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hv.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*37^(f+1)) (u^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hu.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (37^(f+1)) from by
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
    geom_eq (by decide : Nat.Prime 37), geom_eq hu,
    geom_eq hv, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {u v r : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 41 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core u v r d e f a b c).divisors, x = 6 * six u v r d e f a b c := by
  rw [core_sum hu hv hr ul uv vr]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {u v r p : ℕ} (ul : 41 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) (d e f a b c : ℕ) : (core u v r d e f a b c).Coprime p := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by omega) d; omega)).symm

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

private theorem cutoff {u v r d e f a b c p q i j z : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 41 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q)
    (he : ∑ x ∈ (core u v r d e f a b c * p^(i+1) * q^(j+1)).divisors, x =
      2*(core u v r d e f a b c * p^(i+1) * q^(j+1)) + (z+1)) : Path u v r := by
  have cp := (core_coprime ul uv vr hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime ul uv vr hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
    core_sum hu hv hr ul uv vr] at he
  have h₀ : 15*24 ≤ 24*(3*5) := by decide
  have h₁ := ratio h₀ (geometric (by decide : 1 ≤ 13) le_rfl (d+1))
  have h₂ := ratio h₁ (geometric (by decide : 1 ≤ 19) le_rfl (e+1))
  have h₃ := ratio h₂ (geometric (by decide : 1 ≤ 37) le_rfl (f+1))
  have vl : 43 ≤ v := by omega
  have rlo : 47 ≤ r := by
    by_contra! h
    exact (show ∀ x ∈ range 47, 45 ≤ x → ¬ Nat.Prime x by decide +kernel)
      r (mem_range.mpr h) (by omega) hr
  have uu : u < 82 := by
    by_contra! h
    have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 82) (by omega : 82 ≤ u) (a+1))
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 82) (by omega : 82 ≤ v) (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 82) (by omega : 82 ≤ r) (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 82) (by omega : 82 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 82) (by omega : 82 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  have vu : v < 109 := by
    by_contra! h
    have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 41) (by omega : 41 ≤ u) (a+1))
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 109) (by omega : 109 ≤ v) (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 109) (by omega : 109 ≤ r) (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 109) (by omega : 109 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 109) (by omega : 109 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  have ru : r < 225 := by
    by_contra! h
    have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 41) (by omega : 41 ≤ u) (a+1))
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 43) (by omega : 43 ≤ v) (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 225) (by omega : 225 ≤ r) (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 225) (by omega : 225 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 225) (by omega : 225 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  have h₄ := ratio h₃ (geometric (by omega : 1 ≤ u) le_rfl (a+1))
  have h₅ := ratio h₄ (geometric (by omega : 1 ≤ v) le_rfl (b+1))
  have h₆ := ratio h₅ (geometric (by omega : 1 ≤ r) le_rfl (c+1))
  have h₇ := ratio h₆ (geometric (by omega : 1 ≤ r) (by omega : r ≤ p) (i+1))
  have h₈ := ratio h₇ (geometric (by omega : 1 ≤ r) (by omega : r ≤ q) (j+1))
  rw [he] at h₈
  let N := core u v r d e f a b c * p^(i+1) * q^(j+1)
  let D := denom u v r
  change D * (2*N+(z+1)) ≤ numer u v r * N at h₈
  have pd : 0 < D := by
    unfold D denom
    repeat' apply Nat.mul_pos
    all_goals omega
  have step : D * (2*N) < numer u v r * N :=
    (Nat.mul_lt_mul_of_pos_left (by omega) pd).trans_le h₈
  rw [← mul_assoc, mul_comm D] at step
  have high := Nat.lt_of_mul_lt_mul_right step
  exact ⟨⟨hu,hv,ul,uu,by omega,vl,vu⟩,rlo,ru,by omega,hr,high⟩

private theorem bounds {u v r p q k : ℕ} (hp : 49 ≤ p) (hq : p ≤ q) (path : Path u v r) (hk : 0 < k)
    (hs : base u v r*p*q*k < 10^21) : k ≤ 37000000 ∧ p ≤ 300000 ∧ q ≤ 1850000000 := by
  have low := (path_data path).2.2.2.2.1
  have bp := Nat.mul_le_mul low hp
  have nlow := Nat.mul_le_mul_right k (Nat.mul_le_mul bp (hp.trans hq))
  have n0 := (Nat.le_mul_of_pos_right _ hk).trans_lt hs
  have lowq := Nat.mul_le_mul_right q bp
  refine ⟨by omega,?_,by omega⟩
  by_contra! h
  have hsq := Nat.mul_le_mul (Nat.mul_le_mul low h.le) (h.le.trans hq)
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

private theorem not_weird {u v r d e f a b c p q i j : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 41 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (small : f = 1 → u = 41 ∧ v < 49)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core u v r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core u v r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ w ∈ (core u v r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, w.Deficient) : False := by
  let k := factor u v r d e f a b c * p^i * q^j
  let n := core u v r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base u v r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have up := hu.pos
    have vp := hv.pos
    have : 0 < r := hr.pos
    unfold k factor
    positivity
  have cp := (core_coprime ul uv vr hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime ul uv vr hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have path := cutoff hu hv hr ul uv vr hp hq hp₀ hlt (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) (z:=z) excess
  have pl : 49 ≤ p := le_trans (Nat.add_le_add_right (path_data path).2.1 2) hp₀
  obtain ⟨ku, pu, qu⟩ := bounds pl hlt.le path kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor u v r d e f a b c ≤ 37000000 := by
    have dv : factor u v r d e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have hi : z+1 ≤ 2*base u v r*p*k := by
    have maxex := upper (Nat.mul_pos (core_pos hu hv hr ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at maxex
    unfold k
    convert maxex using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core u v r d e f a b c).divisors, x), mul_assoc (core u v r d e f a b c)] at excess
    rw [mul_assoc (core u v r d e f a b c), core_split] at hs
    rw [calc_sum hu hv hr ul uv vr, core_split] at excess
    exact lower path small (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega)) hfac hs excess
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so := hv.odd_of_ne_two (by omega)
    have to₁ := hu.odd_of_ne_two (by omega)
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base u v r) := Odd.mul (Odd.mul (Odd.mul (by decide : Odd B) to₁) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base u v r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hu hv hr ul uv vr]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base u v r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 50 ≤ z+1
    · exact lift_blocks hr path kp ku pu hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 ∨ z+1 = 42 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base u v r*p*q*k).properDivisors := by
      have dv : B ∣ base u v r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base u v r*p*q*k := nk ▸ hw.pos
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd pos dv)⟩
    have sub : ({1,3,5,15,19} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15,19} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,5,15,19}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos hu hv hr ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(37,2,true)]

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

end OMA.AllPowers37

open OMA.AllPowers37

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (closes slots 43 5 ∧ closes (slots ++ [(41,1,false)]) 49 4) →
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(37,1,false)] 39 5
  rintro branches xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,m⟩,ys₁,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨v,n⟩,ys₂,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len₃
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ul, _, hu, _, hm, uv, _, hv, _, hn, vr, _, hr, _, hh, hp₀, _, hp, _, hi,
    hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨f, _, rfl, hx₅⟩ := free_slot hx₄
  obtain rfl := List.forall₂_nil_left_iff.mp hx₅
  have ulo : 41 ≤ u := by
    by_contra! h
    exact (show ∀ x ∈ Finset.Ico 39 41, ¬ Nat.Prime x by decide) u (Finset.mem_Ico.mpr ⟨ul,h⟩) hu
  by_cases small : f = 1 → u = 41 ∧ v < 49
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    unfold excludes
    intro _
    dsimp only
    intro hs hw hd
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
    exact not_weird hu hv hr ulo uv vr small hp hq hp₀ (by omega)
      (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd
  have hf : f = 1 := by by_contra h; exact small (fun h' => (h h').elim)
  subst f
  by_cases hu' : 43 ≤ u
  · apply branches.1 [(3,1),(5,1),(13,d+1),(19,e+1),(37,2)] [(u,a+1),(v,b+1),(r,h),(p,i),(q,j)]
    refine ⟨?_,?_,rfl⟩
    · unfold slots
      repeat' apply List.Forall₂.cons
      all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
    · exact ⟨hu',by omega,hu,hu.odd_of_ne_two (by omega),by omega,
        uv,by omega,hv,hv.odd_of_ne_two (by omega),by omega,
        vr,by omega,hr,hr.odd_of_ne_two (by omega),hh,hp₀,by omega,hp,
        hp.odd_of_ne_two (by omega),hi,hlt,by omega,hq,hq.odd_of_ne_two (by omega),hj,trivial⟩
  have eu : u = 41 := by have := hu.odd_of_ne_two (by omega); obtain ⟨t,ht⟩ := this; omega
  subst u
  apply branches.2 [(3,1),(5,1),(13,d+1),(19,e+1),(37,2),(41,a+1)] [(v,b+1),(r,h),(p,i),(q,j)]
  refine ⟨?_,?_,rfl⟩
  · unfold slots
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | (simp [Fits]; decide)
  · exact ⟨by omega,by omega,hv,hv.odd_of_ne_two (by omega),by omega,
      vr,by omega,hr,hr.odd_of_ne_two (by omega),hh,hp₀,by omega,hp,
      hp.odd_of_ne_two (by omega),hi,hlt,by omega,hq,hq.odd_of_ne_two (by omega),hj,trivial⟩
