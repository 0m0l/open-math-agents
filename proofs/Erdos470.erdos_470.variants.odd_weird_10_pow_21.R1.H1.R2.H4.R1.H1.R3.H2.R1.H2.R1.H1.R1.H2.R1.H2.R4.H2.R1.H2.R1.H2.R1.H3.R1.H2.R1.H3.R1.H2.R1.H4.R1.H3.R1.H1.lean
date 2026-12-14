import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Tactic

/- The 31,47,599 branch of Fang's search (arXiv:2207.12906).
The extra multiplier is ≤ 39000. Lift proper-divisor subset intervals as
in @para1lel's 31,47 branch. For excess 30 a Euclidean sieve leaves just
the squarefree prefix and 3 possible tail products and divisor sums. -/
namespace OMA.Branch47599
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
private def base (r : ℕ) := B * 47 * r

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

private theorem coprime_base {r p : ℕ} (rl : 599 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 47) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*47).properDivisors 120000000 := by
  exact cover_checked (P := [3,5,13,19,23,31,47]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 599 ≤ r) (ru : r ≤ 599) :
    Covers (base r).properDivisors (110000000*r) := by
  have hc : (B*47).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 47) d; omega)).symm
  have hd : ∀ x ∈ (B*47).properDivisors, x ∣ B*47 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 599 ≤ r)
    (ru : r ≤ 599) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 23000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((110000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (110000000*r-31) hlt.le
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 2400000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 57 < k
  · let A := seed.toFinset ∪ ([39,57] : List ℕ).toFinset
    let L : List ℕ := [65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705, 4485, 5681, 6045, 6555, 7657, 8835, 9269, 10695, 13547, 17043, 22971, 27807, 28405, 38285, 40641, 46345, 67735, 85215, 114855, 139035, 176111, 203205, 528333, 880555]
    have init : Covers A 206 := extend_list (L := [39,57]) seed_cover (by decide) (by decide) (by decide)
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 57) d h).trans_lt hgt
    have sup : k + 101 ≤ 206 + L.sum := le_trans (by omega : k + 101 ≤ 2400101) (by decide)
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
  have small_cover : Covers B.properDivisors 2400000 := cover_checked (P := [3,5,13,19,23,31])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 599 ≤ r) (ru : r ≤ 599) (kp : 0 < k)
    (ku : k ≤ 39000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 23000000)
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
  by_cases hsmall : z + 31 ≤ 25000000000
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
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone (by omega) rlo rhi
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

private def factor (r a b c : ℕ) := 31^a * 47^b * r^c
private def coeff (r a b c : ℕ) := 5376 * geom 31 (a+1) * geom 47 (b+1) * geom r (c+1)
private def num (r : ℕ) := 8277217 * r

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
set_option maxHeartbeats 2400000 in
private theorem sieve : ∀ r ∈ Ico 599 600,
    ∀ a ∈ range 4, ∀ b ∈ range 3, ∀ c ∈ range 2, factor r a b c ≤ 39000 →
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ r = 599) ∨
      rulesOut (coeff r a b c) (num r * factor r a b c)
        (trial 128 (num r * factor r a b c) (coeff r a b c)) := by
  decide +kernel

private theorem larger {r a b c t y : ℕ} (hr : r.Prime) (rl : 599 ≤ r) (ru : r ≤ 599)
    (hm : factor r a b c ≤ 39000)
    (he : num r * factor r a b c * t + 1 = coeff r a b c * y)
    (hs : base r * factor r a b c * t < 10^21) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ r = 599 := by
  have fp : 0 < factor r a b c := by unfold factor; have := hr.pos; positivity
  have low : ∀ n : ℕ, n ∣ factor r a b c → n ≤ 39000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have ha : a < 4 := by
    by_contra! h
    have := low (31^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 31 h) _) _)
    omega
  have hb : b < 3 := by
    by_contra! h
    have := low (47^3) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 47 h) _) _)
    omega
  have hc : c < 2 := by
    by_contra! h
    have := (Nat.pow_le_pow_left rl 2).trans (low (r^2) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _))
    omega
  rcases sieve r (mem_Ico.mpr ⟨rl,by omega⟩) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm with good|bad
  · exact good
  have key : 15*num r = base r := by unfold num base B; ring
  exact (ruled bad he (by rw [← mul_assoc, key]; exact hs)).elim

-- Simultaneous congruences on the product and the divisor sum of the last two powers.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → List ℕ
  | 599, 0, 0 => [2, 7, 2]
  | 599, 1, 0 => [2, 4, 2]
  | _, _, _ => []

private def t₀ : ℕ → ℕ
  | 599 => 1542023353
  | _ => 0

private def y₀ : ℕ → ℕ
  | 599 => 1543122445
  | _ => 0

private def count : ℕ → ℕ
  | 599 => 3
  | _ => 0

private def tailProduct (r j : ℕ) := t₀ r + coeff r 0 0 0 * j
private def tailSum (r j : ℕ) := y₀ r + num r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {r : ℕ} (hr : r = 599) :
    ∀ w ∈ range (count r), ∀ i ∈ range 2, ∀ j ∈ range 2, j ≤ i → i+j ≤ 1 →
      let m := (moduli r i j).getD w 0
      0 < m ∧ impossible m (tailProduct r w) (tailSum r w) i j = true := by
  rcases hr with rfl; decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {r w i j : ℕ} (hr : r = 599) (hw : w < count r) (p q : ℕ)
    (hij : i+j ≤ 1) (hji : j ≤ i)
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

private theorem residueClass {r t y : ℕ} (hr : r = 599)
    (hs : base r * t < 10^21) (he : num r * t + 1 = coeff r 0 0 0 * y) :
    ∃ j < count r, tailProduct r j = t ∧ tailSum r j = y := by
  have data : t₀ r < coeff r 0 0 0 ∧ Nat.gcd (coeff r 0 0 0) (num r) = 1 ∧
      num r * t₀ r + 1 = coeff r 0 0 0 * y₀ r ∧ 10^21 ≤ base r * tailProduct r (count r) := by
    rcases hr with rfl; decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num r * t + 1 ≡ num r * t₀ r + 1 [MOD coeff r 0 0 0] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff r 0 0 0
  have tr : tailProduct r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct r (count r) ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {r p q i j : ℕ} (hr : r = 599)
    (hp : 599 ≤ p) (hcp : p ≤ q)
    (hs : base r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num r * (p^(i+1)*q^(j+1)) + 1 = coeff r 0 0 0 * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 1 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 4 ≤ i+1+(j+1))).trans low
    have lowM : 74000000000 ≤ base r := by rcases hr with rfl; decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 4).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private theorem lower {r a b c p q i j : ℕ}
    (hr : r.Prime) (rl : 599 ≤ r) (ru : r ≤ 599)
    (hp : 599 ≤ p) (hcp : p ≤ q) (hfac : factor r a b c ≤ 39000)
    (hs : base r * factor r a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 30 * coeff r a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : num r * factor r a b c * (p^(i+1)*q^(j+1)) + 1 =
      coeff r a b c * (geom p (i+1)*geom q (j+1)) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30)
    rw [mul_add, mul_one]
    simpa only [← mul_assoc, hbase] using he.symm
  obtain ⟨rfl,rfl,rfl,s⟩ := larger hr rl ru hfac he' hs
  rw [show factor r 0 0 0 = 1 by simp [factor], mul_one] at hs he'
  exact noThirty s hp hcp hs he'

private def core (r a b c : ℕ) : ℕ :=
  3*5*13*19*23*31^(a+1)*47^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 599 ≤ r) (a b c : ℕ) : 0 < core r a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r a b c : ℕ) : core r a b c = base r * factor r a b c := by
  unfold core base B factor; ring

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 599 ≤ r) (a b c : ℕ) :
    ∑ x ∈ (core r a b c).divisors, x = 30 * coeff r a b c := by
  have sp : Nat.Prime 47 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19*23*31^(a+1)*47^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19*23*31^(a+1)) (47^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19*23) (31^(a+1)) from
    (show Nat.Coprime (3*5*13*19*23) 31 by decide).pow_right _)]
  have h : ∑ x ∈ (3*5*13*19*23 : ℕ).divisors, x = 161280 := by
    rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13*19) 23 by decide)]
    rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13) 19 by decide)]
    rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) 13 by decide)]
    rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3) 5 by decide)]
    decide
  rw [h, geom_eq (by decide : Nat.Prime 31), geom_eq sp, geom_eq hr]
  unfold coeff
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 599 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (a b c : ℕ) : (core r a b c).Coprime p := by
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

private theorem bounds {r p q k : ℕ} (hp : 599 ≤ p) (hq : 599 ≤ q) (rl : 599 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 39000 ∧ q ≤ 23000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 44500000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*47) rl) hp)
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

private theorem not_weird {r a b c p q i j : ℕ} (hr : r.Prime)
    (rl : 599 ≤ r) (ru : r ≤ 599)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  let k := factor r a b c * p^i * q^j
  let n := core r a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  have pl : 599 ≤ p := by omega
  obtain ⟨ku, qu⟩ := bounds pl (pl.trans hlt.le) rl kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r a b c ≤ 39000 := by
    have dv : factor r a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hp hp₀ a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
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
      mul_assoc (∑ x ∈ (core r a b c).divisors, x), mul_assoc (core r a b c)] at excess
    rw [mul_assoc (core r a b c), core_split] at hs
    rw [calc_sum hr rl, core_split] at excess
    exact lower hr rl ru pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 47 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact (((((show Nat.Coprime 15 31 by decide).pow_right a).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 47 := by decide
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
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, calc_sum hr rl]
    unfold coeff
    simp only [mul_assoc]
    rw [← mul_assoc 30 5376]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 30 * 5376) _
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

private abbrev slots (r : ℕ) : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(31,1,false),(47,1,false),(r,1,false)]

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

private theorem close_prefix : closes (slots 599) 601 2 := by
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨_, rfl, hx₃⟩ := fixed_slot hx₂
  obtain ⟨_, rfl, hx₄⟩ := fixed_slot hx₃
  obtain ⟨_, rfl, hx₅⟩ := fixed_slot hx₄
  obtain ⟨a, _, rfl, hx₆⟩ := free_slot hx₅
  obtain ⟨b, _, rfl, hx₇⟩ := free_slot hx₆
  obtain ⟨c, _, rfl, hx₈⟩ := free_slot hx₇
  obtain rfl := List.forall₂_nil_left_iff.mp hx₈
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird (r:=599) (by decide +kernel) le_rfl le_rfl hp hq hp₀ (by omega)
    (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd

end OMA.Branch47599

open OMA.Branch47599

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  exact close_prefix
