import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- The first cut leaves 53 as the next prime. Lift 22 divisor weights
from 3²·5²·41·53 to cover all excesses from 37 onwards. Two disjoint
triples each give an even factor of the divisor sum. Of the smaller
excesses only 2 and 22 require more work. Both force 41 and 53 to repeat,
leaving at most 15 possible products of the last six primes per excess.
Compare divisibility of each product by its first prime u and divisibility
of its divisor sum by u+1. See Fang, arXiv:2207.12906. -/

namespace OMA.OddWeirdSeven4153
open Finset

/-- All sums in the interval from 37 to `n - 37` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 37 ≤ z → z + 37 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 73 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 37 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 74 ≤ m) (hp : 0 < p) (hw : 37 * p + 74 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-37) * p) := by
  intro z lo hi
  by_cases hz : z + 37 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-37)/p) (m-37)
  have yl : 37 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 37 := min_le_right _ _
  have ylo : y * p ≤ z - 37 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 37 ≤ n := by
    unfold y
    rcases le_total ((z-37)/p) (m-37) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-37) hp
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
  | n, d :: L => decide (d + 73 ≤ n) && growth (n+d) L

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

private def B : ℕ := 3^2*5^2*41*53

private def seed : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 53, 75]
private def more : List ℕ :=
  [159, 265, 615, 1025, 2173, 3975, 6519, 11925, 19557, 32595, 54325, 97785]

private theorem seed_cover : Covers seed.toFinset 272 := by
  have cert : (List.range 199).all (fun i => possible seed (i+37)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-37) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private theorem checked :
    (seed ++ more).Nodup ∧ (∀ x ∈ seed ++ more, x ∣ B ∧ x < B) := by decide +kernel

private theorem first : Covers B.properDivisors (200000+37) := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have cov := extend_list seed_cover hm hd (by decide)
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans (by decide))
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (checked.2 d (List.mem_toFinset.mp hd))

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

private theorem multiply_cover {a n p : ℕ} (h : Covers a.properDivisors (n+37))
    (hp : p.Prime) (hc : a.Coprime p) (hn : 37*p+37 ≤ n) :
    Covers (a*p).properDivisors (n*p+37) := by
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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 59 ≤ p) : B.Coprime p := by
  unfold B
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) : (m*p).Coprime q := by
  refine cm.mul_left (hp.coprime_iff_not_dvd.mpr ?_)
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem initial {u : ℕ} (hu : u.Prime) (ul : 59 ≤ u) (uu : u < 400) :
    Covers (B*u).properDivisors (11000000+37) := by
  have cov := multiply_cover first hu (coprime_B hu ul) (by omega)
  intro z lo hi
  exact cov z lo (by omega)

private theorem blocks {u t s r p q : ℕ} (hu : u.Prime) (ul : 59 ≤ u) (uu : u < 400) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 61 ≤ t) (tu : t < 1000)
    (hs : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 2071320) :
    Covers (B*u*t*s*r*p*q).properDivisors (2*(B*u*t*s*r*p)+37) := by
  have init := multiply_cover (initial hu ul uu) ht (step hu ht (by omega) (coprime_B ht (by omega))) (by omega)
  have cs := step ht hs (by omega) (step hu hs (by omega) (coprime_B hs (by omega)))
  have cr := step hs hr (by omega) (step ht hr (by omega) (step hu hr (by omega) (coprime_B hr (by omega))))
  have cp := step hr hp (by omega) (step hs hp (by omega)
    (step ht hp (by omega) (step hu hp (by omega) (coprime_B hp (by omega)))))
  have cq := step hp hq (by omega) (step hr hq (by omega)
    (step hs hq (by omega) (step ht hq (by omega) (step hu hq (by omega) (coprime_B hq (by omega))))))
  have a := multiply_cover init hs cs (by omega)
  have hs₁ := Nat.le_mul_of_pos_right (11000000*t) hs.pos
  have hs₂ := hs₁.trans (Nat.le_mul_of_pos_right _ hr.pos)
  have hs₃ := hs₂.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have b := multiply_cover a hr cr (le_trans (by omega) hs₁)
  have c := multiply_cover b hp cp (le_trans (by omega) hs₂)
  have d := multiply_cover c hq cq (le_trans (by omega) hs₃)
  have hi := Nat.mul_le_mul_left (t*s*r*p) (by unfold B; omega : 2*(B*u) ≤ 11000000*q)
  intro z lo h
  refine d z lo (h.trans ?_)
  apply Nat.add_le_add_right
  convert hi using 1 <;> ring

private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 74 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 74 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+74) := by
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

private theorem large_residue {k z : ℕ} (ku : k ≤ 30019)
    (kl : 75 < k) (zl : 37 ≤ z) (zu : z < 37+k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have low : ∀ x ∈ seed.toFinset, x < k := fun x hx =>
    lt_of_le_of_lt ((show ∀ x ∈ seed.toFinset, x ≤ 75 by decide) x hx) kl
  obtain ⟨F,hF,km,cov⟩ := stop_before seed_cover low hm hd (by decide)
    ((Nat.add_le_add_right ku 74).trans (by decide))
  obtain ⟨T,hT,e⟩ := cov z zl (by omega)
  rw [← List.toFinset_append] at hF
  have hv : ∀ d ∈ T, d ∣ B := fun d h => (checked.2 d (List.mem_toFinset.mp (hF (hT h)))).1
  refine ⟨T,fun d h => Nat.mem_divisors.mpr ⟨hv d h,by decide⟩,?_,e⟩
  intro d h div
  exact (km d (hT h)).not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hv d h) (by decide)) div)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem short_residues : ∀ k ∈ Ico 1 76, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible (seed.filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  decide +kernel

private theorem shift {k z : ℕ} (kp : 0 < k)
    (ku : k ≤ 30019) (hz : 10999963 < z) :
    ∃ j, 37 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 75 < k
  · let j := (z-37)/k
    have hj := Nat.div_mul_le_self (z-37) k
    have rlo : 37 ≤ z - j*k := by unfold j; omega
    have rhi : z - j*k < 37+k := by have := Nat.lt_div_mul_add (a := z-37) kp; unfold j; omega
    exact ⟨j,(Nat.le_div_iff_mul_le kp).mpr (by omega), hj.trans (Nat.sub_le ..),
      large_residue ku big rlo rhi⟩
  obtain ⟨m,hm,w⟩ := short_residues k (mem_Ico.mpr ⟨kp,by omega⟩) (z%k)
    (mem_range.mpr (Nat.mod_lt z kp))
  have ml := mem_range.mp hm
  have hl : 40 ≤ z/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have d := Nat.mod_add_div z k
  rw [mul_comm k] at d
  have mlt : m ≤ z/k := by omega
  have tm : (z/k-m)*k = z/k*k-m*k := Nat.sub_mul ..
  have lt := Nat.mul_le_mul_right k mlt
  obtain ⟨T,ht,et⟩ := possible_sound (List.Nodup.filter _ (by decide : seed.Nodup)) w
  refine ⟨z/k-m,by omega,by omega,T,?_,?_,by omega⟩
  · intro d hd
    have div := (by decide : ∀ a ∈ seed, a ∣ B) d (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).1
    exact Nat.mem_divisors.mpr ⟨div, by decide⟩
  · intro d hd
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).2

private theorem lift_blocks {k u t s r p q : ℕ} (hu : u.Prime) (ul : 59 ≤ u) (uu : u < 400) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 61 ≤ t) (tu : t < 1000)
    (hs : s.Prime) (ts : t+2 ≤ s)
    (hr : r.Prime) (sr : s+2 ≤ r) (kp : 0 < k)
    (ku : k ≤ 30019) (hp : p.Prime) (hq : q.Prime)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 2071320)
    (z : ℕ) (lo : 37 ≤ z) (hi : z ≤ 2*(B*u*t*s*r*p)*k) :
    ∃ T ⊆ (B*u*t*s*r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have hm : B ∣ B*u*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
  have mlt : B < B*u*t*s*r*p*q*k :=
    (lt_mul_of_one_lt_right (by decide : 0 < B) hu.one_lt).trans_le
      ((Nat.le_mul_of_pos_right _ ht.pos).trans
      ((Nat.le_mul_of_pos_right _ hs.pos).trans
      ((Nat.le_mul_of_pos_right _ hr.pos).trans ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp))))))
  have sub : B.divisors ⊆ (B*u*t*s*r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide : 0 < B) hd').trans_lt mlt⟩
  by_cases hsmall : z + 37 ≤ 11000000
  · refine ((initial hu ul uu).mono ?_) z lo (by omega)
    intro d h
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp h
    have dvu : B*u ∣ B*u*t*s*r*p*q*k := by rw [show B*u*t*s*r*p*q*k = B*u*(t*s*r*p*q*k) by ring]; exact dvd_mul_right ..
    exact Nat.mem_properDivisors.mpr ⟨hd.trans dvu, hl.trans_le (Nat.le_of_dvd (lt_trans (by decide : 0 < B) mlt) dvu)⟩
  obtain ⟨j,yli,jz,T,htsub,hnd,et⟩ := shift kp ku (by omega : 10999963 < z)
  have yhi : j ≤ 2*(B*u*t*s*r*p) := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U,hu,eu⟩ := blocks hu ul uu ut ht tl tu hs ts hr sr hp hq rp pq qu j yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (htsub.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]
    exact Nat.sub_add_cancel jz
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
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

private def core (d e f a b u t : ℕ) :=
  3^2 * 5^(d+2) * 41^(e+1) * 53^(a+1) * u^(f+1) * t^(b+1)

private theorem core_pos (d e f a b u t : ℕ) (u0 : 0 < u) (t0 : 0 < t) : 0 < core d e f a b u t := by
  unfold core; positivity

private theorem core_coprime {u t r : ℕ} (hr : r.Prime) (ul : 59 ≤ u) (ut : u+2 ≤ t) (tr : t < r) (d e f a b : ℕ) :
    (core d e f a b u t).Coprime r := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by first | decide | omega) h; omega)).symm

private theorem core_sum {d e f a b u t : ℕ} (hu : u.Prime) (ul : 59 ≤ u)
    (ut : u+2 ≤ t) (ht : t.Prime) :
    ∑ x ∈ (core d e f a b u t).divisors, x =
      13*geom 5 (d+2)*geom 41 (e+1)*geom 53 (a+1)*geom u (f+1)*geom t (b+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*41^(e+1)*53^(a+1)*u^(f+1)) (t^(b+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (ht.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by first | decide | omega) d; omega)).symm), geom_eq ht]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*41^(e+1)*53^(a+1)) (u^(f+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (hu.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by decide) d; omega)).symm), geom_eq hu]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*41^(e+1)) (53^(a+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide), geom_eq (by decide : Nat.Prime 53)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)) (41^(e+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide), geom_eq (by decide : Nat.Prime 41)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2) (5^(d+2)) from by
      simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide), geom_eq (by decide : Nat.Prime 5)]
  rw [geom_eq (by decide : Nat.Prime 3)]
  rfl

private theorem progression {b m a v x y z : ℕ}
    (hc : (32*m).gcd b = 1) (ha : a < 32*m) (he : b*a+z = 32*m*v)
    (eq : 2*(b*x)+2*z = m*y) (hy : 64 ∣ y) : ∃ j, x = a+32*m*j := by
  obtain ⟨w,rfl⟩ := hy
  have ew : b*x+z = 32*m*w := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [mul_add,eq]; ring
  have h : b*x+z ≡ b*a+z [MOD 32*m] := by
    rw [he,ew]; unfold Nat.ModEq; simp
  have h' : x ≡ a [MOD 32*m] := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h)
  unfold Nat.ModEq at h'
  rw [Nat.mod_eq_of_lt ha] at h'
  exact ⟨x/(32*m),by rw [← h', Nat.mod_add_div]⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1700000 in
private theorem sieve : ∀ a ∈ [12692799591,12390174893], ∀ j ∈ range 15, ∀ u ∈ Ico 59 400,
    let x := a+63615310304*j
    let z := if a = 12692799591 then 2 else 22
    ¬3 ∣ u → u ∣ x → ¬u+1 ∣ (2*(1062434025*x)+z)/1987978447 := by
  decide +kernel

private theorem no_tiny {d u x y z : ℕ} (hd : d ≤ 1) (hz : z = 2 ∨ z = 22)
    (hu : u.Prime) (ul : 59 ≤ u) (uu : u < 400) (dx : u ∣ x) (dy : u+1 ∣ y)
    (hy : 64 ∣ y) (hn : 3^2*5^(d+2)*41^2*53^2*x < 10^21)
    (he : 2*(3^2*5^(d+2)*41^2*53^2*x)+z = 13*geom 5 (d+2)*1723*2863*y) : False := by
  interval_cases d
  · change 2*(1062434025*x)+z = 1987978447*y at he
    change 1062434025*x < 10^21 at hn
    have bad : ∃ a ∈ [12692799591,12390174893], (if a = 12692799591 then 2 else 22) = z ∧
        ∃ j, x = a+63615310304*j := by
      rcases hz with rfl|rfl
      · refine ⟨12692799591,by decide,rfl,?_⟩
        exact progression (a:=12692799591) (z:=1) (v:=211981394) (by decide) (by decide) (by decide) he hy
      · refine ⟨12390174893,by decide,rfl,?_⟩
        exact progression (a:=12390174893) (z:=11) (v:=206927284) (by decide) (by decide) (by decide) he hy
    obtain ⟨a,ha,ea,j,rfl⟩ := bad
    have h3 : ¬3 ∣ u := fun h => (by omega : 3 ≠ u) ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h)
    have hm := sieve a ha j (mem_range.mpr (by omega)) u (mem_Ico.mpr ⟨ul,uu⟩) h3 dx
    rw [ea,he,Nat.mul_div_cancel_left _ (by decide)] at hm
    exact hm dy
  · change 2*(5312170125*x)+z = 10004020572*y at he
    omega

private theorem even_geom {r : ℕ} (hr : r.Prime) (rl : 59 ≤ r) : 2 ∣ geom r (0+1) := by
  obtain ⟨s,es⟩ := hr.odd_of_ne_two (by omega)
  change 2 ∣ 1 + r^1
  rw [pow_one]
  omega

private theorem some_zero {p q r e a b : ℕ} (pp : 1 ≤ p) (pq : 1 ≤ q) (pr : 1 ≤ r)
    (hi : p^e*q^a*r^b ≤ 30019) (lo : 30019 < p*q*r) : e = 0 ∨ a = 0 ∨ b = 0 := by
  by_contra! h
  have hl := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right pp (by omega : 1 ≤ e)) (Nat.pow_le_pow_right pq (by omega : 1 ≤ a)))
    (Nat.pow_le_pow_right pr (by omega : 1 ≤ b))
  simp only [pow_one] at hl
  omega

private theorem even_three {p q r e a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pl : 59 ≤ p) (ql : 59 ≤ q) (rl : 59 ≤ r) (hi : p^e*q^a*r^b ≤ 30019) :
    2 ∣ geom p (e+1)*geom q (a+1)*geom r (b+1) := by
  have lo := Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl
  rcases some_zero hp.pos hq.pos hr.pos hi (lt_of_lt_of_le (by decide : 30019 < 59*59*59) lo) with h|h|h
  · subst e; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_geom hp pl) _) _
  · subst a; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_geom hq ql) _) _
  · subst b; exact dvd_mul_of_dvd_right (even_geom hr rl) _

private theorem small_triple {p q r e a b : ℕ} (pl : 59 ≤ p) (ql : 59 ≤ q) (rl : 59 ≤ r)
    (hi : p^e*q^a*r^b ≤ 25) : e = 0 ∧ a = 0 ∧ b = 0 := by
  have low {x n : ℕ} (xl : 59 ≤ x) (h : x^n ≤ 25) : n = 0 := by
    by_contra! hn
    have h1 := Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ n from Nat.pos_of_ne_zero hn)
    rw [pow_one] at h1
    omega
  have pp := pow_pos (by omega : 0 < p) e
  have pq := pow_pos (by omega : 0 < q) a
  have pr := pow_pos (by omega : 0 < r) b
  have h1 := (Nat.le_mul_of_pos_right _ pr).trans hi
  exact ⟨low pl ((Nat.le_mul_of_pos_right _ pq).trans h1), low ql ((Nat.le_mul_of_pos_left _ pp).trans h1),
    low rl ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pp pq)).trans hi)⟩

private theorem small_powers {X Y d e a : ℕ} (ep : 0 < e) (ap : 0 < a) (xp : 0 < X) (yp : 0 < Y)
    (ku : 41^e*53^a*5^d*X*Y ≤ 30019) : e = 1 ∧ a = 1 ∧ d ≤ 1 ∧ X ≤ 25 ∧ Y ≤ 25 := by
  have hxy := (Nat.le_mul_of_pos_right _ yp).trans ku
  have h5 := (Nat.le_mul_of_pos_right _ xp).trans hxy
  have h1 := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5^d)).trans h5
  have pe := Nat.pow_le_pow_right (by decide : 0 < 41) (show 1 ≤ e from ep)
  have pa := Nat.pow_le_pow_right (by decide : 0 < 53) (show 1 ≤ a from ap)
  have he : e = 1 := by
    by_contra! h
    exact (by decide : ¬41^2*53^1 ≤ 30019) ((Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ e)) pa).trans h1)
  have ha : a = 1 := by
    by_contra! h
    exact (by decide : ¬41^1*53^2 ≤ 30019) ((Nat.mul_le_mul pe
      (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ a))).trans h1)
  have hd : d ≤ 1 := by
    by_contra! h
    exact (by decide : ¬41^1*53^1*5^2 ≤ 30019) ((Nat.mul_le_mul (Nat.mul_le_mul pe pa)
      (Nat.pow_le_pow_right (by decide) h)).trans h5)
  have l := (Nat.mul_le_mul pe pa).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5^d))
  have hx := (Nat.mul_le_mul_right X l).trans hxy
  have hy := (Nat.mul_le_mul_right Y (l.trans (Nat.le_mul_of_pos_right _ xp))).trans ku
  exact ⟨he,ha,hd,by omega,by omega⟩

private theorem geom_one {p : ℕ} : geom p (0+1) = p+1 := by simp [geom,add_comm]

set_option maxHeartbeats 600000 in
private theorem no_small {d e f a b c h i j u t s r p q n z : ℕ}
    (hu : u.Prime) (ul : 59 ≤ u) (uu : u < 400) (ht : t.Prime) (tl : 59 ≤ t)
    (hs : s.Prime) (sl : 59 ≤ s) (hr : r.Prime) (rl : 59 ≤ r)
    (hp : p.Prime) (pl : 59 ≤ p) (hq : q.Prime) (ql : 59 ≤ q)
    (ku : 41^e*53^a*5^d*(u^f*t^b*s^c)*(r^h*p^i*q^j) ≤ 30019)
    (hn : n < 10^21) (hd : 3 ∣ n) (hz : z = 2 ∨ z = 22)
    (ne : n = 3^2*5^(d+2)*41^(e+1)*53^(a+1)*(u^(f+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)))
    (he : 2*n+z = 13*geom 5 (d+2)*geom 41 (e+1)*geom 53 (a+1)*
      (geom u (f+1)*geom t (b+1)*geom s (c+1))*(geom r (h+1)*geom p (i+1)*geom q (j+1))) : False := by
  have h3 : ¬3 ∣ 13*geom 5 (d+2)*geom 41 (e+1)*geom 53 (a+1) := by
    intro div
    have h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div (geom u (f+1)*geom t (b+1)*geom s (c+1)))
      (geom r (h+1)*geom p (i+1)*geom q (j+1))
    rw [← he] at h
    omega
  have ep : 0 < e := Nat.pos_of_ne_zero (fun e0 => h3 (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by rw [e0]; decide : 3 ∣ geom 41 (e+1)) _) _))
  have ap : 0 < a := Nat.pos_of_ne_zero (fun a0 => h3 (dvd_mul_of_dvd_right
    (by rw [a0]; decide : 3 ∣ geom 53 (a+1)) _))
  obtain ⟨rfl,rfl,d2,lx,ly⟩ := small_powers ep ap (by have := hu.pos; have := ht.pos; have := hs.pos; positivity)
    (by have := hr.pos; have := hp.pos; have := hq.pos; positivity) ku
  obtain ⟨rfl,rfl,rfl⟩ := small_triple ul tl sl lx
  obtain ⟨rfl,rfl,rfl⟩ := small_triple rl pl ql ly
  simp only [Nat.zero_add, pow_one] at ne
  have du := even_geom hu ul
  have dt := even_geom ht tl
  have ds := even_geom hs sl
  have dr := even_geom hr rl
  have dp := even_geom hp pl
  have dq := even_geom hq ql
  have div := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul du dt) ds) (mul_dvd_mul (mul_dvd_mul dr dp) dq)
  simp only [geom_one] at div he
  rw [ne] at hn he
  rw [mul_assoc (13*geom 5 (d+2)*geom 41 2*geom 53 2)] at he
  refine no_tiny d2 hz hu ul uu ?_ ?_ div hn he
  · simp only [mul_assoc]; exact dvd_mul_right ..
  · simp only [mul_assoc]; exact dvd_mul_right ..

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem bounds {u t s r p q k : ℕ} (ul : 59 ≤ u) (ut : u+2 ≤ t)
    (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (kp : 0 < k) (small : B*u*t*s*r*p*q*k < 10^21) :
    k ≤ 30019 ∧ q ≤ 2071320 ∧ u < 400 ∧ t < 1000 := by
  have tl : 61 ≤ t := (Nat.add_le_add_right ul 2).trans ut
  have sl : 63 ≤ s := (Nat.add_le_add_right tl 2).trans ts
  have rl : 65 ≤ r := (Nat.add_le_add_right sl 2).trans sr
  have pl : 67 ≤ p := (Nat.add_le_add_right rl 2).trans rp
  have ql : 69 ≤ q := (Nat.add_le_add_right pl 2).trans pq
  have ut' := (Nat.le_add_right u 2).trans ut
  have ts' := (Nat.le_add_right t 2).trans ts
  have sr' := (Nat.le_add_right s 2).trans sr
  have rp' := (Nat.le_add_right r 2).trans rp
  have pq' := (Nat.le_add_right p 2).trans pq
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B ul)
    tl) sl) rl) pl
  have baseSmall := (Nat.le_mul_of_pos_right _ kp).trans_lt small
  have ku : k ≤ 30019 := by
    by_contra! hk
    exact small.not_ge (le_trans (by decide : 10^21 ≤ B*59*61*63*65*67*69*30020)
      (Nat.mul_le_mul (Nat.mul_le_mul low ql) hk))
  have qu : q ≤ 2071320 := by
    by_contra! hq
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*59*61*63*65*67*2071321)
      (Nat.mul_le_mul low hq))
  have uu : u < 400 := by
    by_contra! hu
    have ht := hu.trans ut'
    have hs := ht.trans ts'
    have hr := hs.trans sr'
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B hu) ht) hs) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*400*400*400*400*400*400) bad)
  have tu : t < 1000 := by
    by_contra! ht
    have hs := ht.trans ts'
    have hr := hs.trans sr'
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B ul) ht) hs) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*59*1000*1000*1000*1000*1000) bad)
  exact ⟨ku,qu,uu,tu⟩

set_option maxHeartbeats 1200000 in
private theorem not_weird {d e f a b u t c s r p q h i j : ℕ}
    (hu : u.Prime) (ul : 59 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t) (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (hs : core d e f a b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core d e f a b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ x ∈ (core d e f a b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  let A := 41^e*u^f*53^a
  let C := r^h*p^i*q^j
  let D := 5^d*t^b*s^c
  let k := A*C*D
  let n := core d e f a b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)
  have nk : n = B*u*t*s*r*p*q*k := by unfold n core B k A C D; ring
  have u0 := hu.pos
  have t0 := ht.pos
  have s0 := hs₀.pos
  have r0 := hr.pos
  have p0 := hp.pos
  have q0 := hq.pos
  have ap : 0 < A := by unfold A; positivity
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := by unfold D; positivity
  have kp := Nat.mul_pos (Nat.mul_pos ap cp) dp
  have small : B*u*t*s*r*p*q*k < 10^21 := nk ▸ (show n < 10^21 from hs)
  have tl : 61 ≤ t := by omega
  obtain ⟨ku,qu,uu,tu⟩ := bounds ul ut ts sr rp pq kp small
  have cs := core_coprime hs₀ ul ut (by omega) d e f a b
  have cr := coprime_step hs₀ hr (by omega) (core_coprime hr ul ut (by omega) d e f a b) (c+1)
  have pc := coprime_step hr hp (by omega)
    (coprime_step hs₀ hp (by omega) (core_coprime hp ul ut (by omega) d e f a b) (c+1)) (h+1)
  have qc := coprime_step hp hq (by omega) (coprime_step hr hq (by omega)
    (coprime_step hs₀ hq (by omega) (core_coprime hq ul ut (by omega) d e f a b) (c+1)) (h+1)) (i+1)
  have keys : 41^e*53^a*5^d*(u^f*t^b*s^c)*(r^h*p^i*q^j) ≤ 30019 := by
    convert ku using 1; unfold A C D; ring
  have fact : ∑ x ∈ n.divisors, x = 13*geom 5 (d+2)*geom 41 (e+1)*geom 53 (a+1)*
      (geom u (f+1)*geom t (b+1)*geom s (c+1))*(geom r (h+1)*geom p (i+1)*geom q (j+1)) := by
    unfold n
    rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
      (cr.pow_right (h+1)).sum_divisors_mul, (cs.pow_right (c+1)).sum_divisors_mul,
      core_sum hu ul ut ht,geom_eq hs₀,geom_eq hr,geom_eq hp,geom_eq hq]
    simp only [mul_assoc]
  have div4 : 4 ∣ ∑ x ∈ n.divisors, x := by
    rw [fact, mul_assoc (13*geom 5 (d+2)*geom 41 (e+1)*geom 53 (a+1))]
    have aux := (Nat.le_mul_of_pos_right _ cp).trans keys
    have low := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 41^e*53^a*5^d)).trans aux
    have hi := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 41^e*53^a*5^d*(u^f*t^b*s^c))).trans keys
    apply dvd_mul_of_dvd_right
    exact mul_dvd_mul (even_three hu ht hs₀ ul (by omega) (by omega) low)
      (even_three hr hp hq (by omega) (by omega) (by omega) hi)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
    omega
  have high : z+1 ≤ 2*(B*u*t*s*r*p)*k := by
    have maxex := upper (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (core_pos d e f a b u t u0 t0) (pow_pos s0 _))
      (pow_pos r0 _)) (pow_pos p0 _)) hq qc hd excess
    unfold k A C D B
    convert maxex using 1
    unfold core; ring
  obtain ⟨T,hT,eT⟩ : ∃ T ⊆ (B*u*t*s*r*p*q*k).properDivisors, ∑ w ∈ T, w = z+1 := by
    by_cases hl : 37 ≤ z+1
    · exact lift_blocks hu ul uu ut ht tl tu hs₀ ts hr sr kp ku hp hq rp pq qu _ hl high
    have odd : Odd n := by
      have huo := hu.odd_of_ne_two (by omega)
      have hto := ht.odd_of_ne_two (by omega)
      have hso := hs₀.odd_of_ne_two (by omega)
      have hro := hr.odd_of_ne_two (by omega)
      have op := hp.odd_of_ne_two (by omega)
      have oq := hq.odd_of_ne_two (by omega)
      unfold n core
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have three : 3 ∣ n := by
      rw [nk]
      exact dvd_trans (by decide : 3 ∣ B) (by simp only [mul_assoc]; exact dvd_mul_right ..)
    have notiny : ¬ (z+1 = 2 ∨ z+1 = 22) := by
      intro hz₀
      refine no_small hu ul uu ht (by omega) hs₀ (by omega) hr (by omega) hp (by omega) hq
        (by omega) keys hs three hz₀ ?_ (excess.symm.trans fact)
      unfold core
      simp only [mul_assoc]
    have sm : z+1 = 6 ∨ z+1 = 10 ∨ z+1 = 14 ∨ z+1 = 18 ∨ z+1 = 26 ∨ z+1 = 30 ∨ z+1 = 34 := by
      obtain ⟨w,hw⟩ := odd
      omega
    have dv : B ∣ B*u*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
    have hn : 0 < B*u*t*s*r*p*q*k := nk ▸ hw.pos
    have sub : ({1,3,5,9,15,25} : Finset ℕ) ⊆ (B*u*t*s*r*p*q*k).properDivisors := by
      intro x hx
      obtain ⟨xd,xl⟩ := (show ∀ x ∈ ({1,3,5,9,15,25} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx
      exact Nat.mem_properDivisors.mpr ⟨xd.trans dv, xl.trans_le (Nat.le_of_dvd hn dv)⟩
    rcases sm with h|h|h|h|h|h|h
    · exact ⟨{1,5}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{1,9}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{5,9}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{1,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{5,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{9,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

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

private theorem extend_slots {xs ys zs ws} (a : List.Forall₂ Fits xs ys)
    (b : List.Forall₂ Fits zs ws) : List.Forall₂ Fits (xs++zs) (ys++ws) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

private theorem next_slot {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : Fits (p,1,false) (p,a) :=
  ⟨hp,rfl,ha,by simp⟩

private theorem close53 : closes [(3,2,true),(5,2,false),(41,1,false),(53,1,false)] 55 6 := by
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,f⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨t,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨s,c⟩,ys,rfl,len₀⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ul, _, hu, _, hf, ut, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh, rp, _, hp, _, hi, pq, _, hq, _, hj, _⟩ := hy
  have ul : 59 ≤ u := by
    by_contra! bad
    exact (show ∀ x ∈ Finset.Ico 55 59, ¬Nat.Prime x by decide) u (Finset.mem_Ico.mpr ⟨ul,bad⟩) hu
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨d, _, rfl, hx₂⟩ := free_slot hx₁
  obtain ⟨e, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨a, _, rfl, hx₅⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₅
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hu ul ht ut hs₀ ts hr sr hp hq rp pq (d:=d) (e:=e) (f:=f) (a:=a) (b:=b)
    (c:=c) (h:=h) (i:=i) (j:=j) hs hw hd

end OMA.OddWeirdSeven4153

open OMA.OddWeirdSeven4153

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  change (closes [(3, 2, true), (5, 2, false), (41, 1, false)] 55 7 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (53, 1, false)] 63 6 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (53, 1, false), (61, 1, false)] 69 5 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (53, 1, false), (61, 1, false), (67, 1, false)] 73 4) →
    closes [(3, 2, true), (5, 2, false), (41, 1, false)] 49 7
  rintro ⟨upper,_,_,_⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨w,a⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp hlen
  simp only [after, List.foldr_cons] at hy
  obtain ⟨wl,wp,hw,wo,ha,tail⟩ := hy
  by_cases hi : 55 ≤ w
  · exact upper xs ((w,a)::ys) ⟨hx,⟨hi,wp,hw,wo,ha,tail⟩,congrArg Nat.succ len⟩
  have hw' : w = 53 := (show ∀ w ∈ Finset.Ico 49 55, Nat.Prime w → w = 53 by decide) w
    (Finset.mem_Ico.mpr ⟨wl,by omega⟩) hw
  subst w
  have ext := extend_slots hx (.cons (next_slot hw ha) .nil)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using close53 _ ys ⟨ext,tail,len⟩
