import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Four supplied cuts force 47 and 53 among the seven remaining primes.
Reorder the possible 43 to work with a fixed prefix 3²·5²·41·47·53.
The multiplier k ≤ 89695 is less than 41·47·53, so one of the last three
prefix primes has exponent one. This gives a factor six of the divisor
sum, and one of the three largest primes gives a further factor two.
Lift a 29-divisor interval for excesses ≥37. See Fang, arXiv:2207.12906. -/

namespace OMA.OddWeirdSeven41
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

private def B : ℕ := 3^2*5^2*41*47*53

private def seed : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 47, 53]
private def more : List ℕ :=
  [159, 265, 477, 1025, 1927, 3975, 7473, 12455,
   22419, 48175, 97785, 186825, 306393, 560475, 919179,
   1531965, 2553275, 4595895, 7659825]

private theorem seed_cover : Covers seed.toFinset 244 := by
  have cert : (List.range 171).all (fun i => possible seed (i+37)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-37) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private theorem checked :
    (seed ++ more).Nodup ∧ (∀ x ∈ seed ++ more, x ∣ B ∧ x < B) := by decide +kernel

private theorem first : Covers B.properDivisors (11000000+37) := by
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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 55 ≤ p) : B.Coprime p := by
  unfold B
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) : (m*p).Coprime q := by
  refine cm.mul_left (hp.coprime_iff_not_dvd.mpr ?_)
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem blocks {t s r p q : ℕ} (ht : t.Prime) (tl : 43 ≤ t) (tc : t = 43 ∨ 55 ≤ t) (sl : 55 ≤ s) (tu : t < 16000)
    (hs : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 5471443) :
    Covers (B*t*s*r*p*q).properDivisors (2*(B*t*s*r*p)+37) := by
  have cb : B.Coprime t := by
    rcases tc with rfl|h
    · decide
    exact coprime_B ht h
  have init := multiply_cover first ht cb (by omega)
  have cs := step ht hs (by omega) (coprime_B hs (by omega))
  have cr := step hs hr (by omega) (step ht hr (by omega) (coprime_B hr (by omega)))
  have cp := step hr hp (by omega) (step hs hp (by omega)
    (step ht hp (by omega) (coprime_B hp (by omega))))
  have cq := step hp hq (by omega) (step hr hq (by omega)
    (step hs hq (by omega) (step ht hq (by omega) (coprime_B hq (by omega)))))
  have a := multiply_cover init hs cs (by omega)
  have hs₁ := Nat.le_mul_of_pos_right (11000000*t) hs.pos
  have hs₂ := hs₁.trans (Nat.le_mul_of_pos_right _ hr.pos)
  have hs₃ := hs₂.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have b := multiply_cover a hr cr (le_trans (by omega) hs₁)
  have c := multiply_cover b hp cp (le_trans (by omega) hs₂)
  have d := multiply_cover c hq cq (le_trans (by omega) hs₃)
  have hi := Nat.mul_le_mul_left (t*s*r*p) (by unfold B; omega : 2*B ≤ 11000000*q)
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

private theorem large_residue {k z : ℕ} (ku : k ≤ 89695)
    (kl : 53 < k) (zl : 37 ≤ z) (zu : z < 37+k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have low : ∀ x ∈ seed.toFinset, x < k := fun x hx =>
    lt_of_le_of_lt ((show ∀ x ∈ seed.toFinset, x ≤ 53 by decide) x hx) kl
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
private theorem short_residues : ∀ k ∈ Ico 1 54, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible (seed.filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  decide +kernel

private theorem shift {k z : ℕ} (kp : 0 < k)
    (ku : k ≤ 89695) (hz : 10999963 < z) :
    ∃ j, 37 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 53 < k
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

private theorem lift_blocks {k t s r p q : ℕ} (ht : t.Prime) (tl : 43 ≤ t) (tc : t = 43 ∨ 55 ≤ t) (sl : 55 ≤ s) (tu : t < 16000)
    (hs : s.Prime) (ts : t+2 ≤ s)
    (hr : r.Prime) (sr : s+2 ≤ r) (kp : 0 < k)
    (ku : k ≤ 89695) (hp : p.Prime) (hq : q.Prime)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 5471443)
    (z : ℕ) (lo : 37 ≤ z) (hi : z ≤ 2*(B*t*s*r*p)*k) :
    ∃ T ⊆ (B*t*s*r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have hm : B ∣ B*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
  have mlt : B < B*t*s*r*p*q*k :=
    (lt_mul_of_one_lt_right (by decide : 0 < B) ht.one_lt).trans_le
      ((Nat.le_mul_of_pos_right _ hs.pos).trans
      ((Nat.le_mul_of_pos_right _ hr.pos).trans ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))))
  have sub : B.divisors ⊆ (B*t*s*r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide : 0 < B) hd').trans_lt mlt⟩
  by_cases hsmall : z + 37 ≤ 11000000
  · exact (first.mono (Nat.properDivisors_subset_divisors.trans sub)) z lo (by omega)
  obtain ⟨j,yli,jz,T,htsub,hnd,et⟩ := shift kp ku (by omega : 10999963 < z)
  have yhi : j ≤ 2*(B*t*s*r*p) := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U,hu,eu⟩ := blocks ht tl tc sl tu hs ts hr sr hp hq rp pq qu j yli (by omega)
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

private def core (d e f a b t : ℕ) :=
  3^2 * 5^(d+2) * 41^(e+1) * 47^(f+1) * 53^(a+1) * t^(b+1)

private theorem core_pos (d e f a b t : ℕ) (t0 : 0 < t) : 0 < core d e f a b t := by
  unfold core; positivity

private theorem core_coprime {t r : ℕ} (hr : r.Prime) (rl : 55 ≤ r) (tl : 43 ≤ t) (tr : t < r) (d e f a b : ℕ) :
    (core d e f a b t).Coprime r := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by first | decide | omega) h; omega)).symm

private theorem six {d e f a b t : ℕ} (ht : t.Prime) (tc : t = 43 ∨ 55 ≤ t) (u : e = 0 ∨ f = 0 ∨ a = 0) :
    6 ∣ ∑ x ∈ (core d e f a b t).divisors, x := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*41^(e+1)*47^(f+1)*53^(a+1)) (t^(b+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      rcases tc with rfl|tl
      · decide
      repeat' apply And.intro
      all_goals exact (ht.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*41^(e+1)*47^(f+1)) (53^(a+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*41^(e+1)) (47^(f+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)) (41^(e+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [geom_eq (by decide : Nat.Prime 41), geom_eq (by decide : Nat.Prime 47),
    geom_eq (by decide : Nat.Prime 53)]
  rcases u with rfl|rfl|rfl
  · iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (by decide) _
  · iterate 2 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (by decide) _
  · apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (by decide) _

private theorem even_geom {r : ℕ} (hr : r.Prime) (rl : 55 ≤ r) : 2 ∣ geom r (0+1) := by
  obtain ⟨s,es⟩ := hr.odd_of_ne_two (by omega)
  change 2 ∣ 1 + r^1
  rw [pow_one]
  omega

private theorem some_zero {p q r e a b : ℕ} (pp : 1 ≤ p) (pq : 1 ≤ q) (pr : 1 ≤ r)
    (hi : p^e*q^a*r^b ≤ 89695) (lo : 89695 < p*q*r) : e = 0 ∨ a = 0 ∨ b = 0 := by
  by_contra! h
  have hl := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right pp (by omega : 1 ≤ e)) (Nat.pow_le_pow_right pq (by omega : 1 ≤ a)))
    (Nat.pow_le_pow_right pr (by omega : 1 ≤ b))
  simp only [pow_one] at hl
  omega

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem bounds {t s r p q k : ℕ} (tl : 43 ≤ t) (sl : 55 ≤ s) (ts : t+2 ≤ s) (rl : 57 ≤ r)
    (pl : 59 ≤ p) (ql : 61 ≤ q) (kp : 0 < k) (small : B*t*s*r*p*q*k < 10^21) :
    k ≤ 89695 ∧ q ≤ 5471443 ∧ t < 16000 := by
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B tl)
    sl) rl) pl
  have loq := Nat.mul_le_mul_right q low
  have lowk := Nat.mul_le_mul_right k (Nat.mul_le_mul low ql)
  have baseSmall := (Nat.le_mul_of_pos_right _ kp).trans_lt small
  have tu : t < 16000 := by
    by_cases hu : 16000 ≤ t
    · have hs : 16000 ≤ s := le_trans hu (le_trans (Nat.le_add_right _ 2) ts)
      have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left B hu) hs) rl) pl) ql
      have bot : 10^21 ≤ B*16000*16000*57*59*61 := by decide
      exact False.elim (baseSmall.not_ge (bot.trans bad))
    exact lt_of_not_ge hu
  unfold B at lowk small loq baseSmall
  omega

set_option maxHeartbeats 1000000 in
private theorem not_weird {d e f a b t c s r p q h i j : ℕ}
    (ht : t.Prime) (tc : t = 43 ∨ 55 ≤ t) (sl : 55 ≤ s) (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (hs : core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ x ∈ (core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  let A := 41^e*47^f*53^a
  let C := r^h*p^i*q^j
  let D := 5^d*t^b*s^c
  let k := A*C*D
  let n := core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)
  have nk : n = B*t*s*r*p*q*k := by unfold n core B k A C D; ring
  have t0 := ht.pos
  have s0 := hs₀.pos
  have r0 := hr.pos
  have p0 := hp.pos
  have q0 := hq.pos
  have ap : 0 < A := by unfold A; positivity
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := by unfold D; positivity
  have kp := Nat.mul_pos (Nat.mul_pos ap cp) dp
  have small : B*t*s*r*p*q*k < 10^21 := nk ▸ (show n < 10^21 from hs)
  have tl : 43 ≤ t := by omega
  have rl : 57 ≤ r := by omega
  obtain ⟨ku,qu,tu⟩ := bounds tl sl ts rl (by omega) (by omega) kp small
  have au : A ≤ 89695 := (Nat.le_mul_of_pos_right A cp).trans
    ((Nat.le_mul_of_pos_right _ dp).trans ku)
  have cu : C ≤ 89695 := (Nat.le_mul_of_pos_left C ap).trans
    ((Nat.le_mul_of_pos_right _ dp).trans ku)
  have ac := some_zero (by decide : 1 ≤ 41) (by decide : 1 ≤ 47) (by decide : 1 ≤ 53) au (by decide)
  have cc := some_zero r0 p0 q0 cu ((by decide : 89695 < 57*59*61).trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul rl (by omega)) (by omega)))
  have cs := core_coprime hs₀ (by omega) tl (by omega) d e f a b
  have cr := coprime_step hs₀ hr (by omega) (core_coprime hr (by omega) tl (by omega) d e f a b) (c+1)
  have pc := coprime_step hr hp (by omega)
    (coprime_step hs₀ hp (by omega) (core_coprime hp (by omega) tl (by omega) d e f a b) (c+1)) (h+1)
  have qc := coprime_step hp hq (by omega) (coprime_step hr hq (by omega)
    (coprime_step hs₀ hq (by omega) (core_coprime hq (by omega) tl (by omega) d e f a b) (c+1)) (h+1)) (i+1)
  have div12 : 12 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
      (cr.pow_right (h+1)).sum_divisors_mul, geom_eq hr, geom_eq hp, geom_eq hq,
      mul_assoc, mul_assoc, ← mul_assoc (geom r (h+1))]
    rw [show 12 = 6*2 by decide]
    rw [(cs.pow_right (c+1)).sum_divisors_mul]
    refine mul_dvd_mul (dvd_mul_of_dvd_left (six ht tc ac) _) ?_
    rcases cc with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_geom hr (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_geom hp (by omega)) _) _
    · exact dvd_mul_of_dvd_right (even_geom hq (by omega)) _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
    omega
  have high : z+1 ≤ 2*(B*t*s*r*p)*k := by
    have maxex := upper (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (core_pos d e f a b t t0) (pow_pos s0 _))
      (pow_pos r0 _)) (pow_pos p0 _)) hq qc hd excess
    unfold k A C D B
    convert maxex using 1
    unfold core; ring
  obtain ⟨T,hT,eT⟩ : ∃ T ⊆ (B*t*s*r*p*q*k).properDivisors, ∑ w ∈ T, w = z+1 := by
    by_cases hl : 37 ≤ z+1
    · exact lift_blocks ht tl tc sl tu hs₀ ts hr sr kp ku hp hq rp pq qu _ hl high
    have odd : Odd n := by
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
    have sm : z+1 = 6 ∨ z+1 = 18 ∨ z+1 = 30 := by obtain ⟨w,hw⟩ := odd; omega
    have dv : B ∣ B*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
    have hn : 0 < B*t*s*r*p*q*k := nk ▸ hw.pos
    have sub : ({1,3,5,15,25} : Finset ℕ) ⊆ (B*t*s*r*p*q*k).properDivisors := by
      intro x hx
      obtain ⟨xd,xl⟩ := (show ∀ x ∈ ({1,3,5,15,25} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx
      exact Nat.mem_properDivisors.mpr ⟨xd.trans dv, xl.trans_le (Nat.le_of_dvd hn dv)⟩
    rcases sm with h|h|h
    · exact ⟨{1,5}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{5,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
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

end OMA.OddWeirdSeven41

open OMA.OddWeirdSeven41

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  change (closes [(3, 2, true), (5, 2, false), (41, 1, false)] 49 7 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (47, 1, false)] 55 6 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (47, 1, false), (53, 1, false), (61, 1, false)] 63 4 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (47, 1, false), (53, 1, false), (67, 1, false)] 69 4 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (47, 1, false), (53, 1, false), (71, 1, false)] 73 4 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (47, 1, false), (53, 1, false)] 75 5 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (47, 1, false), (53, 1, false), (73, 1, false)] 85 4 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false)] 49 6 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (47, 1, false)] 55 5 ∧
    closes [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (47, 1, false), (53, 1, false)] 63 4) →
  closes [(3, 2, true), (5, 2, false), (41, 1, false)] 43 7
  rintro ⟨high,h47,_,_,_,_,_,h43,h4347,_⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨w,v⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨u,a⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₃
  obtain ⟨⟨t,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨s,c⟩,ys,rfl,len₀⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨wl,wp,hw,wo,hv,wu,up,hu,uo,ha,ut,tp,ht,too,hb,tail⟩ := hy
  have ty : after [(t,b),(s,c),(r,h),(p,i),(q,j)] (u+2) := ⟨ut,tp,ht,too,hb,tail⟩
  have uy : after [(u,a),(t,b),(s,c),(r,h),(p,i),(q,j)] (w+2) := ⟨wu,up,hu,uo,ha,ty⟩
  by_cases big : 49 ≤ w
  · exact high xs [(w,v),(u,a),(t,b),(s,c),(r,h),(p,i),(q,j)] ⟨hx,⟨big,wp,hw,wo,hv,uy⟩,rfl⟩
  by_cases route : (w = 43 ∧ u = 47 ∧ t = 53) ∨ (w = 47 ∧ u = 53 ∧ 55 ≤ t)
  · clear ty uy
    obtain ⟨ts,_,hs₀,_,hc,sr,_,hr,_,hh,rp,_,hp,_,hi,pq,_,hq,_,hj,_⟩ := tail
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx
    obtain ⟨d,_,rfl,hx₂⟩ := free_slot hx₁
    obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
    obtain rfl := List.forall₂_nil_left_iff.mp hx₃
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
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
    rcases route with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,tl⟩
    · rw [show 3^2*5^(d+2)*41^(e+1)*43^(v+1)*47^(a+1)*53^(b+1) =
        3^2*5^(d+2)*41^(e+1)*47^(a+1)*53^(b+1)*43^(v+1) by ring] at hs hw hd
      exact not_weird (t:=43) (by decide) (Or.inl rfl) ts hs₀ (by omega) hr sr hp hq rp pq
        (d:=d) (e:=e) (f:=a) (a:=b) (b:=v) (c:=c) (h:=h) (i:=i) (j:=j) hs hw hd
    · exact not_weird ht (Or.inr tl) (by omega) hs₀ ts hr sr hp hq rp pq
        (d:=d) (e:=e) (f:=v) (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) hs hw hd
  have cases : w = 43 ∨ w = 47 :=
    (show ∀ x ∈ Finset.Ico 43 49, Nat.Prime x → x = 43 ∨ x = 47 by decide) w
      (Finset.mem_Ico.mpr ⟨wl,by omega⟩) hw
  have ext := extend_slots hx (.cons (next_slot hw hv) .nil)
  rcases cases with rfl|rfl
  · by_cases upper : 49 ≤ u
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        h43 _ [(u,a),(t,b),(s,c),(r,h),(p,i),(q,j)] ⟨ext,⟨upper,up,hu,uo,ha,ty⟩,rfl⟩
    have ul : u = 47 :=
      (show ∀ x ∈ Finset.Ico 45 49, Nat.Prime x → x = 47 by decide) u
        (Finset.mem_Ico.mpr ⟨wu,by omega⟩) hu
    subst u
    have tl : 55 ≤ t := by
      by_contra! h
      have eq := (show ∀ x ∈ Finset.Ico 49 55, Nat.Prime x → x = 53 by decide) t
        (Finset.mem_Ico.mpr ⟨ut,h⟩) ht
      exact route (.inl ⟨rfl,rfl,eq⟩)
    have ext₂ := extend_slots hx (.cons (next_slot hw hv) (.cons (next_slot hu ha) .nil))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      h4347 _ [(t,b),(s,c),(r,h),(p,i),(q,j)] ⟨ext₂,⟨tl,tp,ht,too,hb,tail⟩,rfl⟩
  · have ul : 55 ≤ u := by
      by_contra! h
      have eq := (show ∀ x ∈ Finset.Ico 49 55, Nat.Prime x → x = 53 by decide) u
        (Finset.mem_Ico.mpr ⟨wu,h⟩) hu
      exact route (.inr ⟨rfl,eq,by omega⟩)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      h47 _ [(u,a),(t,b),(s,c),(r,h),(p,i),(q,j)] ⟨ext,⟨ul,up,hu,uo,ha,ty⟩,rfl⟩
