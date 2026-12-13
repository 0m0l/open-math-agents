import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R2.H1.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R2.H1.R1
-- Credit: @para1lel

/-
Write n = 1155*1153*t*p*q*k with k collecting the extra prime powers.
Since σ(1155) = 2304 and n is odd and divisible by 3, the excess σ(n)-2n
is 6 modulo 12. Such values below 1153 are sums of divisors of 1155.
Starting at 1153 we use an interval of subset sums. Extend it by p and q,
then use unscaled residues and a disjoint scaled copy for k. Deficiency
bounds the excess by 2*n/q. Complementing the subset gives the result.
-/

namespace OMA.SixTails
open Finset

/-- All sums in the interval from 1153 to `n - 1153` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 1153 ≤ z → z + 1153 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 2305 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 1153 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 2306 ≤ m) (hp : 0 < p) (hw : 1153 * p + 2306 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-1153) * p) := by
  intro z lo hi
  by_cases hz : z + 1153 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-1153)/p) (m-1153)
  have yl : 1153 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 1153 := min_le_right _ _
  have ylo : y * p ≤ z - 1153 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 1153 ≤ n := by
    unfold y
    rcases le_total ((z-1153)/p) (m-1153) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-1153) hp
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

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 2305 ≤ n) && growth (n+d) L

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

private abbrev M (t : ℕ) := 1155*1153*t

private def Case (t : ℕ) : Prop := t = 1201 ∨ t = 1213 ∨ t = 1217 ∨ t = 1223 ∨ t = 1229 ∨ t = 1231

private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let a := mask xs; a ||| (a <<< x)

private theorem witness {L : List ℕ} {z : ℕ} (hL : L.Nodup) (hz : (mask L).testBit z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    change (2^1-1 : ℕ).testBit z = true at hz
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp hL
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.toFinset_cons]
    rcases hz with h | ⟨h,hz⟩
    · obtain ⟨T,ht,e⟩ := ih hl h
      exact ⟨T, ht.trans (subset_insert ..), e⟩
    obtain ⟨T,ht,e⟩ := ih hl hz
    exact ⟨insert d T, insert_subset_insert d ht, by
      rw [sum_insert (fun hm => hd (List.mem_toFinset.mp (ht hm))), e]; omega⟩

private def base : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155]

private def seed (t : ℕ) : List ℕ := t :: 3459 :: 1153 :: base

private theorem seed_cover {t : ℕ} (hcase : Case t) : Covers (seed t).toFinset 8100 := by
  have all : (mask (seed t) >>> 1153) % 2^5795 = 2^5795-1 := by
    rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  intro z lo hi
  have h := congrArg (fun n => Nat.testBit n (z-1153)) all
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show z-1153 < 5795 by omega, decide_true, Bool.true_and] at h
  exact witness (by rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel : (seed t).Nodup) h

private theorem small {z n : ℕ} (dn : 1155 ∣ n) (nl : 1155 < n)
    (hu : z < 1153) (hz : z % 12 = 6) :
    ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have tab : ∀ i ∈ range 1153, i % 12 = 6 → (mask base).testBit i = true := by decide +kernel
  obtain ⟨T,ht,e⟩ := witness (by decide : base.Nodup) (tab z (mem_range.mpr hu) hz)
  have ds : ∀ d ∈ base.toFinset, d ∣ 1155 := by decide +kernel
  refine ⟨T,fun d hd => Nat.mem_properDivisors.mpr ?_,e⟩
  have dvd := ds d (ht hd)
  exact ⟨dvd.trans dn,(Nat.le_of_dvd (by decide) dvd).trans_lt nl⟩

private def tail (t : ℕ) : List ℕ :=
  [3*t, 5765, 5*t, 8071, 7*t, 12683, 11*t, 17295, 15*t, 24213, 21*t, 38049,
    33*t, 40355, 35*t, 63415, 55*t, 88781, 77*t, 121065, 105*t, 190245, 165*t,
    266343, 231*t, 443905, 385*t, 1331715, 1153*t, 1155*t] ++
    [3,5,7,11,15,21,33,35,55,77,105,165,231,385].map (fun d => d*1153*t)

private theorem prefix_cover {t : ℕ} (hcase : Case t) : Covers (M t).properDivisors 1500000000 := by
  have chk : (tail t).Nodup ∧ (∀ d ∈ tail t, d ∉ (seed t).toFinset) ∧
      growth 8100 (tail t) = true ∧ 1500000000 ≤ 8100+(tail t).sum ∧
      ∀ d ∈ (seed t).toFinset ∪ (tail t).toFinset, d ∣ M t ∧ d < M t := by
    rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨nd, dis, ok, big, ds⟩ := chk
  have cov := extend_list (seed_cover hcase) nd dis ok
  intro z lo hi
  exact (cov.mono fun d hd => Nat.mem_properDivisors.mpr (ds d hd)) z lo (hi.trans big)

private theorem special {t k z : ℕ} {L : List ℕ} (kp : 0 < k) (ku : k ≤ 1300) (nd : L.Nodup)
    (ds : ∀ d ∈ L.toFinset, (d ∣ M t ∧ d < M t) ∧ ¬ k ∣ d)
    (tab : (mask L ||| (mask L >>> k)) % 2^k = 2^k-1) :
    ∃ w ≤ 500000, w ≡ z [MOD k] ∧ ∃ T ⊆ (M t).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have m := Nat.mod_lt z kp
  have h := congrArg (fun n => Nat.testBit n (z%k)) tab
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_shiftRight, m, decide_true, Bool.true_and, Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨T,ht,e⟩ := witness nd h
    exact ⟨_, by omega, by simp [Nat.ModEq], T, fun d hd => Nat.mem_properDivisors.mpr (ds d (ht hd)).1,
      fun d hd => (ds d (ht hd)).2, e⟩
  · obtain ⟨T,ht,e⟩ := witness nd h
    exact ⟨_, by omega, by simp [Nat.ModEq], T, fun d hd => Nat.mem_properDivisors.mpr (ds d (ht hd)).1,
      fun d hd => (ds d (ht hd)).2, e⟩

private theorem residue {t k z : ℕ} (hcase : Case t) (ht : t.Prime) (kp : 0 < k) (ku : k ≤ 440000)
    (ck : k.Coprime 1155) (hne : k ≠ 1) (lo : 1153 ≤ z) :
    ∃ w ≤ 500000, w ≡ z [MOD k] ∧ ∃ T ⊆ (M t).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  by_cases hd : k ∣ M t
  · have dv : k ∣ 1153*t := ck.dvd_of_dvd_mul_left (by rwa [← mul_assoc])
    by_cases h : 1153 ∣ k
    · obtain ⟨u,rfl⟩ := h
      have ut := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 1153) dv
      rcases (Nat.dvd_prime ht).mp ut with rfl|rfl
      · rw [mul_one]
        apply special (L := t :: base) (by decide) (by decide)
        all_goals rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
      have tl : 1201 ≤ u := by rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
      omega
    have kt := (Nat.dvd_prime ht).mp
      (((by decide +kernel : Nat.Prime 1153).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left dv)
    obtain rfl := kt.resolve_left hne
    apply special (L := 1153 :: base) kp
    all_goals rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  let w := 1153+(z-1153)%k
  have wu : w < 1153+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨T,ht,e⟩ := prefix_cover hcase w (by unfold w; omega) (by omega)
  refine ⟨w, by omega, ?_, T,ht,fun d hm dv => hd (dv.trans (Nat.mem_properDivisors.mp (ht hm)).1),e⟩
  unfold w Nat.ModEq
  rw [Nat.add_mod_mod, Nat.add_sub_of_le lo]

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 1153*p + 2306 ≤ v) : Covers (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
  intro z lo hi
  refine (h'.mono ?_) z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _, lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p, Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
  · rw [Nat.sub_mul]; omega

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (ha : 0 < a) (hh : a < p) :
    a.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun d => hh.not_ge (Nat.le_of_dvd ha d))).symm

private theorem coprime_base {t p : ℕ} (hp : p.Prime) (tl : 1201 ≤ t) (tp : t < p) :
    (M t).Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨small_coprime hp (by decide) (by omega), small_coprime hp (by decide) (by omega)⟩,
    small_coprime hp (by omega) tp⟩

private theorem blocks {t p q : ℕ} (hcase : Case t) (hp : p.Prime) (hq : q.Prime)
    (tl : 1201 ≤ t) (tp : t < p) (pq : p < q) (pu : p ≤ 800000) (qu : q ≤ 530000000) :
    Covers (M t*p*q).properDivisors (2*M t*p+1153) := by
  have h1 := extend_prime (prefix_cover hcase) hp (coprime_base hp tl tp) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq tl (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have big : 2*M t+1153 ≤ 1500000000*q := by unfold M; omega
  have pos := hp.pos
  intro z lo hi
  refine h2 z lo (hi.trans ?_)
  calc
    2*M t*p+1153 ≤ (2*M t+1153)*p := by rw [add_mul]; omega
    _ ≤ 1500000000*q*p := Nat.mul_le_mul_right _ big
    _ = 1500000000*p*q := by ring

private theorem lift_blocks {t k p q : ℕ} (hcase : Case t) (ht : t.Prime) (kp : 0 < k)
    (ku : k ≤ 440000) (ck : k.Coprime 1155) (hp : p.Prime) (hq : q.Prime)
    (tl : 1201 ≤ t) (tp : t < p) (pq : p < q) (pu : p ≤ 800000) (qu : q ≤ 530000000)
    (z : ℕ) (lo : 1153 ≤ z) (hi : z ≤ 2*M t*p*k) :
    ∃ T ⊆ (M t*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hcase hp hq tl tp pq pu qu
  have sub : (M t*p*q).properDivisors ⊆ (M t*p*q*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ 2*M t*p
  · exact (block.mono sub) z lo (by omega)
  have large := Nat.mul_le_mul (Nat.mul_le_mul_left (2*(1155*1153)) tl) (by omega : 1201 ≤ p)
  rw [mul_assoc 2 (1155*1153) t] at large
  change 2*(1155*1153)*1201*1201 ≤ 2*M t*p at large
  have hne : k ≠ 1 := by rintro rfl; rw [mul_one] at hi; omega
  obtain ⟨w,wu,hw,T,ht,hnd,et⟩ := residue hcase ht kp ku ck hne lo
  have dvd : k ∣ z-w := (Nat.modEq_iff_dvd' (by omega : w ≤ z)).mp hw
  let y := (z-w)/k
  have eq : y*k = z-w := Nat.div_mul_cancel dvd
  have yli : 1153 ≤ y := by unfold y; exact (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*M t*p := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ 2*M t*p*k) kp
  have tm : T ⊆ (M t*p*q).properDivisors := by
    intro d h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (ht h)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _,
      lt.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos))⟩
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (tm.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)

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
private theorem mod_excess {n z : ℕ} (odd : Odd n) (dn : 1155 ∣ n) (dv : 2304 ∣ 2*n+z) :
    z % 12 = 6 := by
  obtain ⟨a,ha⟩ := odd
  have d : 3 ∣ n := dvd_trans (by decide : 3 ∣ 1155) dn
  have e : 12 ∣ 2*n+z := dvd_trans (by decide : 12 ∣ 2304) dv
  clear dn dv
  omega

private theorem not_weird {t p q d e i j : ℕ} (hcase : Case t)
    (hp : p.Prime) (hq : q.Prime) (tp : t < p) (pq : p < q) :
    let n := 1155 * 1153^(d+1) * t^(e+1) * p^(i+1) * q^(j+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have ht : t.Prime := by rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have tl : 1201 ≤ t := by rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h0 : Nat.Prime 1153 := by decide +kernel
  have h1 : Nat.Coprime 1155 1153 := by decide
  have h2 := small_coprime (a := 1155) ht (by decide) (by omega)
  have h3 := small_coprime (a := 1155) hp (by decide) (by omega)
  have h4 := small_coprime (a := 1155) hq (by decide) (by omega)
  have pl := hp.pos
  have ql := hq.pos
  let k := 1153^d*t^e*p^i*q^j
  have kp : 0 < k := by unfold k; positivity
  have nk : n = M t*p*q*k := by
    unfold n M k
    rw [pow_succ 1153, pow_succ t, pow_succ p,pow_succ q]; ring
  have bound := sz
  rw [nk] at bound
  have low : 1599389715 ≤ M t := Nat.mul_le_mul_left (1155*1153) tl
  have ku : k ≤ 440000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul low
      (by omega : 1201 ≤ p)) (by omega : 1201 ≤ q))).trans_lt bound
    omega
  have pu : p ≤ 800000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul low (by omega : 800000 ≤ p))
      (by omega : 800000 ≤ q)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have qu : q ≤ 530000000 := by
    have := (Nat.mul_le_mul_right q (Nat.mul_le_mul low (by omega : 1201 ≤ p))).trans_lt
      ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    omega
  have ck : k.Coprime 1155 := by
    unfold k
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨h1.symm.pow_left _,h2.symm.pow_left _⟩,h3.symm.pow_left _⟩,h4.symm.pow_left _⟩
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have dn : 1155 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have small_mod : (z+1) % 12 = 6 := by
    let v := 1153^(d+1)*t^(e+1)*p^(i+1)*q^(j+1)
    have split : n = 1155*v := by unfold n v; simp only [mul_assoc]
    have cv : Nat.Coprime 1155 v := by
      unfold v
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    have odd : Odd n := by
      unfold n
      exact ((((by decide : Odd (1155:ℕ)).mul ((by decide : Odd (1153:ℕ)).pow)).mul
        ((ht.odd_of_ne_two (by omega)).pow)).mul ((hp.odd_of_ne_two (by omega)).pow)).mul
        ((hq.odd_of_ne_two (by omega)).pow)
    have dv : 2304 ∣ 2*n+(z+1) := by
      rw [← excess,split,cv.sum_divisors_mul,show ∑ x ∈ Nat.divisors 1155, x = 2304 by decide +kernel]
      exact dvd_mul_right ..
    exact mod_excess odd dn dv
  have hi : z+1 ≤ 2*M t*p*k := by
    let v := 1155*1153^(d+1)*t^(e+1)*p^(i+1)
    have hv : 0 < v := by unfold v; positivity
    have cv : v.Coprime q := by
      unfold v
      simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨h4,small_coprime hq (by decide) (by omega)⟩,
        (Nat.coprime_primes ht hq).mpr (by omega)⟩, (Nat.coprime_primes hp hq).mpr pq.ne⟩
    have h := Nat.mul_le_mul_right q (upper (j := j) hv hq cv hd excess)
    have hn : v*q^(j+1) = M t*p*q*k := nk
    apply Nat.le_of_mul_le_mul_right _ ql
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*v),← pow_succ,mul_assoc 2 v,hn]
    ring
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hs : z+1 < 1153
    · have nl : 1155 < n := by
        rw [nk]
        exact ((show 1155 < M t by omega).trans_le (Nat.le_mul_of_pos_right _ pl)).trans_le
          ((Nat.le_mul_of_pos_right _ ql).trans (Nat.le_mul_of_pos_right _ kp))
      exact small dn nl hs small_mod
    rw [nk]
    exact lift_blocks hcase ht kp ku ck hp hq tl tp pq pu qu (z+1) (by omega) hi
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,true) :: L) xs) :
    ∃ ys, xs = (p,v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show v = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,false) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private theorem closes {t cut : ℕ} (hcase : Case t) (tc : t < cut)
    (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ Fits [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false),(t,1,false)] xs)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) cut) (hlen : ys.length = 2) :
    let n := ((xs ++ ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl, _, hp, _, hi, hpq, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨_, rfl, h₃⟩ := fixed_slot h₂
  obtain ⟨_, rfl, h₄⟩ := fixed_slot h₃
  obtain ⟨d, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨e, _, rfl, h₆⟩ := free_slot h₅
  obtain rfl := List.forall₂_nil_left_iff.mp h₆
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (i := i) (j := j) hcase hp hq (by omega) (by omega)

end OMA.SixTails

open OMA.SixTails

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1.H3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xs ys hfit _
    exact closes (t := 1201) (cut := 1203) (by unfold Case; decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (t := 1213) (cut := 1215) (by unfold Case; decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (t := 1217) (cut := 1219) (by unfold Case; decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (t := 1223) (cut := 1225) (by unfold Case; decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (t := 1229) (cut := 1231) (by unfold Case; decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (t := 1231) (cut := 1233) (by unfold Case; decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
