import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Four primes after 3,5,13,19,37²,47 in Fang's search
(arXiv:2207.12906). Euler bounds give v < 101 and r < 143.
Adapt @para1lel's divisor intervals to start at 50, since 49
is absent. At excess 30 the fixed second copy of 37 makes the
Euclidean sieve alone sufficient for all terminal powers. -/
namespace OMA.Square3747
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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 37, 39, 47]

private theorem seed_cover : Covers seed.toFinset 179 := by
  have cert : (List.range 80).all (fun i => possible seed (i+50)) = true := by decide +kernel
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


private abbrev B : ℕ := 137085
private def base (x y r : ℕ) := B * x * y * r
private def scaleBound (x y : ℕ) := B * x * y * 4 / 5

private def Pair (x y : ℕ) : Prop :=
    (x = 47 ∧ y = 53) ∨
    (x = 47 ∧ y = 59) ∨
    (x = 47 ∧ y = 61) ∨
    (x = 47 ∧ y = 67) ∨
    (x = 47 ∧ y = 71) ∨
    (x = 47 ∧ y = 73) ∨
    (x = 47 ∧ y = 79) ∨
    (x = 47 ∧ y = 83) ∨
    (x = 47 ∧ y = 89) ∨
    (x = 47 ∧ y = 97)

private def Path (x y r : ℕ) := Pair x y ∧ 59 ≤ r ∧ r < 143 ∧ y < r ∧ r.Prime

private theorem path_data {x y r : ℕ} (h : Path x y r) :
    Pair x y ∧ 59 ≤ r ∧ r ≤ 142 ∧ y < r ∧ 20100000000 ≤ base x y r ∧
    15000000000 ≤ scaleBound x y * r ∧ 9*base x y r ≤ 13*(scaleBound x y*r-50) := by
  obtain ⟨pair,rl,ru,lt,_⟩ := h
  refine ⟨pair,rl,by omega,lt,?_⟩
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold base scaleBound B <;> omega

private theorem pair_data {x y : ℕ} (h : Pair x y) :
    47 ≤ x ∧ x < y ∧ 0 < B*x*y ∧ 270000000 ≤ scaleBound x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 45 ≤ p) : B.Coprime p := by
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem first_cover {x y : ℕ} (h : Pair x y) :
    Covers (B*x*y).properDivisors (scaleBound x y + 50) := by
  apply cover_checked (P := [3,5,13,19,37,x,y])
  all_goals rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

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
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 23000000) :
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

private def offset (k : ℕ) := if 47 < k then 50 else 55

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem residue {k z x y : ℕ} (h : Pair x y) (hk : 37 ∣ k) (kp : 0 < k)
    (ku : k ≤ 13400000) (zl : offset k ≤ z) (zu : z < offset k + k) :
    ∃ T ⊆ (B*x*y).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  have pos := (pair_data h).2.2.1
  by_cases hgt : 47 < k
  · simp only [offset, if_pos hgt] at zl zu
    let A := seed.toFinset
    let L := extra [3,5,13,19,37,x,y]
    have init : Covers A 179 := seed_cover
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 47) d h).trans_lt hgt
    have cert : L.Nodup ∧ (∀ d ∈ L, d ∉ A) ∧ wide 179 L = true ∧ 13400100 ≤ 179 + L.sum ∧
        (∀ d ∈ A ∪ L.toFinset, d ∣ B*x*y ∧ 0 < d) := by
      unfold A L
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    obtain ⟨nd,ds,hw,sup,d⟩ := cert
    obtain ⟨F,hF,km,cov⟩ := stop_before init small nd ds hw (by omega : k+100 ≤ 179+L.sum)
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, pos.ne'⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  simp only [offset, if_neg hgt] at zl zu
  have eq : k = 37 := by obtain ⟨m,e⟩ := hk; omega
  subst k
  let L : List ℕ := [1,3,5,13,15,19,39,47]
  have d : ∀ a ∈ L.toFinset, a ∣ B*x*y ∧ ¬ 37 ∣ a := by
    unfold L
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have v : (List.range 37).all (fun j => possible L (j+55)) = true := by decide +kernel
  have w := List.all_eq_true.mp v (z-55) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel zl] at w
  obtain ⟨T,ht,e⟩ := possible_sound (by decide : L.Nodup) w
  exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, pos.ne'⟩, fun x h => (d x (ht h)).2, e⟩

private theorem lift_blocks {k x y r p q : ℕ} (hr : r.Prime) (path : Path x y r) (kp : 0 < k)
    (ku : k ≤ 13400000) (ck : 37 ∣ k) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 23000000)
    (z : ℕ) (lo : 50 ≤ z) (hi : z ≤ 2*base x y r*p*k) :
    ∃ T ⊆ (base x y r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨pair, rl, _, _, lowM, lowS, _⟩ := path_data path
  have posB := (pair_data pair).2.2.1
  have block := blocks hr path hp hq hp₀ hlt hu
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
  by_cases hsmall : z + 50 ≤ 15000000000
  · have sub' : (base x y r).properDivisors ⊆ (base x y r*p*q*k).properDivisors := by
      have pos : 0 < base x y r := by omega
      have dt : base x y r ∣ base x y r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr path).mono sub') z lo (by omega)
  have off : offset k ≤ 55 := by unfold offset; split <;> omega
  let j := (z-offset k)/k
  have yli : 50 ≤ j := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : j ≤ 2*(base x y r)*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-offset k) k).trans (by omega)) kp
  have rlo : offset k ≤ z - j*k := by have := Nat.div_mul_le_self (z-offset k) k; unfold j; omega
  have rhi : z - j*k < offset k+k := by have := Nat.lt_div_mul_add (a := z-offset k) kp; unfold j; omega
  obtain ⟨T, ht, hnd, et⟩ := residue pair ck kp ku rlo rhi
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
    exact Nat.sub_add_cancel ((Nat.div_mul_le_self (z-offset k) k).trans (Nat.sub_le ..))
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem larger {u v r d e a b c t y : ℕ} (hr : Path u v r)
    (hm : factor u v r d e 1 a b c ≤ 13400000)
    (he : num u v r * factor u v r d e 1 a b c * t + 1 = reduced (six u v r d e 1 a b c) * y)
    (hl : base u v r * factor u v r d e 1 a b c * t < 10^21) :
    False := by
  obtain ⟨pair,rl,ru,yr,rp⟩ := hr
  obtain ⟨xl,xy,_⟩ := pair_data pair
  have pos : 0 < r := by omega
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  have fp : 0 < factor u v r d e 1 a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor u v r d e 1 a b c → n ≤ 13400000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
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
    have := Nat.pow_le_pow_left (by omega : 59 ≤ r) 5
    exact absurd (this.trans hh) (by decide)
  have tab : ∀ r ∈ Ico 59 143, v < r → Nat.Prime r →
      ∀ d ∈ range 7, ∀ e ∈ range 6, 13^d * 19^e * 37^1 ≤ 13400000 →
      ∀ a ∈ range 5, 13^d * 19^e * 37^1 * u^a ≤ 13400000 →
      ∀ b ∈ range 5, 13^d * 19^e * 37^1 * u^a * v^b ≤ 13400000 →
      ∀ c ∈ range 5, factor u v r d e 1 a b c ≤ 13400000 →
      rulesOut (reduced (six u v r d e 1 a b c)) (num u v r * factor u v r d e 1 a b c)
        (trial 128 (num u v r * factor u v r d e 1 a b c) (reduced (six u v r d e 1 a b c))) := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have hbase : 15*num u v r = base u v r := by unfold num base B; ring
  refine ruled (tab r (mem_Ico.mpr ⟨rl,ru⟩) yr rp d (mem_range.mpr hd') e (mem_range.mpr he')
    (low _ ?_) a (mem_range.mpr ha') (low _ ?_) b (mem_range.mpr hb') (low _ ?_)
    c (mem_range.mpr hc') hm) he (by rw [← mul_assoc, hbase]; exact hl)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..

private theorem lower {u v r d e a b c p q i j : ℕ}
    (hsml : Path u v r)
    (hfac : factor u v r d e 1 a b c ≤ 13400000)
    (hs : base u v r * factor u v r d e 1 a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six u v r d e 1 a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base u v r * factor u v r d e 1 a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base u v r = 30*num u v r := by unfold base B num; ring
  have he' : 6 * (six u v r d e 1 a b c * y) = 30 * (num u v r * factor u v r d e 1 a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six u v r d e 1 a b c * y = 5*(num u v r * factor u v r d e 1 a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  exact larger hsml hfac hw hs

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
    (ul : 45 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (d e f a b c : ℕ) :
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
    (ul : 45 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core u v r d e f a b c).divisors, x = 6 * six u v r d e f a b c := by
  rw [core_sum hu hv hr ul uv vr]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {u v r p : ℕ} (ul : 45 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r)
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
    (ul : 45 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (fixed : u = 47)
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
  subst u
  have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 47) le_rfl (a+1))
  have vec : ∀ x ∈ range 53, 49 ≤ x → ¬ Nat.Prime x := by decide +kernel
  have vl : 53 ≤ v := by
    by_contra! h
    exact vec v (mem_range.mpr h) uv hv
  have rlo : 59 ≤ r := by
    by_contra! h
    exact (show ∀ x ∈ range 59, 55 ≤ x → ¬ Nat.Prime x by decide +kernel)
      r (mem_range.mpr h) (by omega) hr
  have vu : v < 101 := by
    by_contra! h
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 101) h (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 101) (by omega : 101 ≤ r) (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 101) (by omega : 101 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 101) (by omega : 101 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  have ru : r < 143 := by
    by_contra! h
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 53) vl (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 143) h (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 143) (by omega : 143 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 143) (by omega : 143 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  have pairs : ∀ x ∈ Ico 53 101, Nat.Prime x → Pair 47 x := by unfold Pair; decide +kernel
  exact ⟨pairs v (mem_Ico.mpr ⟨vl,vu⟩) hv, rlo, ru, by omega, hr⟩

private theorem bounds {u v r p q k : ℕ} (hp : 61 ≤ p) (hq : 61 ≤ q) (path : Path u v r) (hk : 37 ≤ k)
    (hs : base u v r*p*q*k < 10^21) : k ≤ 13400000 ∧ q ≤ 23000000 := by
  have bp := Nat.mul_le_mul (path_data path).2.2.2.2.1 hp
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have lowq := Nat.mul_le_mul (Nat.mul_le_mul_right q bp) hk
  constructor
  · have ht := low.trans_lt hs; omega
  have ht := lowq.trans_lt hs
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
    (ul : 45 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (fixed : u = 47) (f37 : f = 1)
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
  have path := cutoff hu hv hr ul uv vr fixed hp hq hp₀ hlt (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) (z:=z) excess
  have pl : 61 ≤ p := le_trans (Nat.add_le_add_right (path_data path).2.1 2) hp₀
  have ck : 37 ∣ k := by
    unfold k factor
    rw [f37, pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _) _) _
  obtain ⟨ku, qu⟩ := bounds pl (pl.trans hlt.le) path (Nat.le_of_dvd kp ck) (nk ▸ (show n < 10^21 from hs))
  have hfac : factor u v r d e f a b c ≤ 13400000 := by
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
    subst f
    exact lower path hfac hs excess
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
    · exact lift_blocks hr path kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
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
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(37,2,true),(47,1,false)]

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

end OMA.Square3747

open OMA.Square3747

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  change closes slots 49 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨v,n⟩,ys₂,rfl,len₂⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,h⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len₃
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨uv, _, hv, _, hn, vr, _, hr, _, hh, hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨⟨s,t⟩, _, hf, hx₅, rfl⟩ := List.forall₂_cons_left_iff.mp hx₄
  obtain rfl : s = 37 := (show 37 = s from hf.2.1).symm
  obtain rfl : t = 2 := (show 2 = t from hf.2.2.2 rfl).symm
  obtain ⟨a, _, rfl, hx₆⟩ := free_slot hx₅
  obtain rfl := List.forall₂_nil_left_iff.mp hx₆
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird (by decide : Nat.Prime 47) hv hr (by decide) uv vr rfl rfl hp hq hp₀ (by omega)
    (d:=d) (e:=e) (f:=1) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd
