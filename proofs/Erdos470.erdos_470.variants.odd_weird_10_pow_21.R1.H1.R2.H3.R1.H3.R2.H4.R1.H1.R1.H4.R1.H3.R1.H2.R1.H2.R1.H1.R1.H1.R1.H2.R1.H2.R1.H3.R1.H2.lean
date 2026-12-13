import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (347, 1, false)] 381 3 (10 ^ 21)

/-
For M = 315·337·347, write n = M·p·q·r·k. The minimum prefix has gaps in
its attainable sums below 1002, but none of them can be the excess: it is
always divisible by 18 or 42, according to the exponent of 347. Extend the
interval above those gaps through p, q, r. Larger sums use multiples of k
and a separate representative modulo k. Bit masks record attainable sums
for the short initial lists, including the exceptional moduli 337 and 347.
-/

namespace OMA.Tail381
open Finset

/-- All sums in the interval from 1002 to `n - 1002` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 1002 ≤ z → z + 1002 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 2003 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 1002 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 2004 ≤ m) (hp : 0 < p) (hw : 1002 * p + 2004 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-1002) * p) := by
  intro z lo hi
  by_cases hz : z + 1002 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-1002)/p) (m-1002)
  have yl : 1002 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 1002 := min_le_right _ _
  have ylo : y * p ≤ z - 1002 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 1002 ≤ n := by
    unfold y
    rcases le_total ((z-1002)/p) (m-1002) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-1002) hp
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
  | n, d :: L => decide (d + 2003 ≤ n) && growth (n+d) L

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

private abbrev M : ℕ := 315*337*347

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

private def seed : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 337, 347, 1011, 1041, 1685]

private theorem seed_cover : Covers seed.toFinset 5045 := by
  have all : (mask seed >>> 1002) % 2^3042 = 2^3042-1 := by decide +kernel
  intro z lo hi
  have h := congrArg (fun n => Nat.testBit n (z-1002)) all
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show z-1002 < 3042 by omega, decide_true, Bool.true_and] at h
  exact witness (by decide : seed.Nodup) h

private theorem small {z : ℕ} (hu : z < 1002) (hz : 18 ∣ z ∨ 42 ∣ z) :
    ∃ T ⊆ M.properDivisors, ∑ x ∈ T, x = z := by
  have tab : ∀ i ∈ range 1002, 18 ∣ i ∨ 42 ∣ i → (mask seed).testBit i = true := by decide +kernel
  obtain ⟨T,ht,e⟩ := witness (by decide : seed.Nodup) (tab z (mem_range.mpr hu) hz)
  have ds : ∀ d ∈ seed.toFinset, d ∣ M ∧ d < M := by decide +kernel
  exact ⟨T,fun d hd => Nat.mem_properDivisors.mpr (ds d (ht hd)),e⟩

private def middle : List ℕ :=
  [1735, 2359, 2429, 3033, 3123, 5055, 5205, 7077, 7287, 11795, 12145,
   15165, 15615, 21231, 21861, 35385, 36435, 106155, 109305]

private theorem medium_cover : Covers (seed.toFinset ∪ middle.toFinset) 427440 := by
  exact extend_list (L := middle) seed_cover (by decide) (by decide) (by decide)

private theorem prefix_cover : Covers M.properDivisors 36000000 := by
  let L : List ℕ := [116939, 350817, 584695, 818573, 1052451, 1754085,
    2455719, 4092865, 5262255, 7367157, 12278595]
  have cov := extend_list (L := L) medium_cover (by decide) (by decide) (by decide)
  have ds : ∀ d ∈ seed.toFinset ∪ middle.toFinset ∪ L.toFinset, d ∣ M ∧ d < M := by decide +kernel
  intro z lo hi
  exact (cov.mono (fun d hd => Nat.mem_properDivisors.mpr (ds d hd))) z lo (hi.trans (by decide))

private theorem special {k z : ℕ} {L : List ℕ} (kp : 0 < k) (ku : k ≤ 347) (nd : L.Nodup)
    (ds : ∀ d ∈ L.toFinset, (d ∣ M ∧ d < M) ∧ ¬ k ∣ d)
    (tab : ∀ i ∈ range k, ∃ j ∈ range 6, (mask L).testBit (i + j*k) = true) :
    ∃ w ≤ 500000, w ≡ z [MOD k] ∧ ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have m := Nat.mod_lt z kp
  obtain ⟨j,hj,h⟩ := tab (z%k) (mem_range.mpr m)
  have bound := Nat.mul_le_mul (by simpa using hj : j < 6).le ku
  obtain ⟨T,ht,e⟩ := witness nd h
  refine ⟨_, by omega, ?_, T, fun d hd => Nat.mem_properDivisors.mpr (ds d (ht hd)).1,
    fun d hd => (ds d (ht hd)).2, e⟩
  exact show (z%k+j*k)%k = z%k by simp

private theorem residue {k z : ℕ} (kp : 0 < k) (hu : k ≤ 491000) (hk : k.Coprime 315)
    (hne : k ≠ 1) (zl : 1002 ≤ z) :
    ∃ w ≤ 500000, w ≡ z [MOD k] ∧ ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  let w := 1002 + (z-1002)%k
  have u := Nat.mod_lt (z-1002) kp
  have e : w ≡ z [MOD k] := by
    change (1002 + (z-1002)%k)%k = z%k
    rw [Nat.add_mod_mod, Nat.add_sub_of_le zl]
  by_cases hd : k ∣ M
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 315 * (337*347) from hd)
    have cases : k = 337 ∨ k = 347 ∨ k = 116939 := by
      by_cases h : 337 ∣ k
      · obtain ⟨c,rfl⟩ := h
        have dc := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 337) div
        rcases (Nat.dvd_prime (by decide +kernel : Nat.Prime 347)).mp dc with rfl|rfl <;> decide
      have dc := (show Nat.Prime 337 by decide +kernel).coprime_iff_not_dvd.mpr h
      exact Or.inr (Or.inl (((Nat.dvd_prime (by decide +kernel : Nat.Prime 347)).mp
        (dc.symm.dvd_of_dvd_mul_left div)).resolve_left hne))
    rcases cases with rfl|rfl|rfl
    · exact special (L := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 347, 1041]) kp (by decide)
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact special (L := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315, 337, 1011]) kp (by decide)
        (by decide) (by decide +kernel) (by decide +kernel)
    have d : ∀ x ∈ seed.toFinset ∪ middle.toFinset, (x ∣ M ∧ x < M) ∧ ¬ 116939 ∣ x := by decide +kernel
    obtain ⟨T,ht,he⟩ := medium_cover w (by unfold w; omega) (by unfold w; omega)
    exact ⟨w, by unfold w; omega, e, T, fun x h => Nat.mem_properDivisors.mpr (d x (ht h)).1,
      fun x h => (d x (ht h)).2, he⟩
  obtain ⟨T,ht,he⟩ := prefix_cover w (by unfold w; omega) (by unfold w; omega)
  exact ⟨w, by unfold w; omega, e, T, ht, fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), he⟩

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 381 ≤ p) (ha : 0 < a) (hh : a < 381) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 381 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 1002*p + 2004 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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

private theorem blocks {r p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : 381 ≤ p) (hpq : p < q) (hqr : q < r) (ph : p ≤ 31000) (qh : q ≤ 1000000) (rh : r ≤ 188000000) :
    Covers (M*p*q*r).properDivisors (2*M*p*q+1002) := by
  have h1 := extend_prime prefix_cover hp (coprime_base hp hl) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr hpq.ne)) (by omega)
  have pl := Nat.mul_le_mul (show 381 ≤ p from hl) (by omega : 381 ≤ q)
  rw [mul_assoc 36000000] at h2
  have h3 := extend_prime h2 hr (((coprime_base hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (lt_trans hpq hqr).ne)).mul_left
    ((Nat.coprime_primes hq hr).mpr hqr.ne)) (by omega)
  have bound := Nat.mul_le_mul_left (p*q) (by omega : 381 ≤ r)
  intro z lo hi
  rw [mul_assoc (2*M)] at hi
  refine h3 z lo ?_
  rw [mul_assoc 36000000]
  change z+1002 ≤ 2*36835785*(p*q)+1002 at hi
  omega

private theorem lift_blocks {k p q r : ℕ} (kp : 0 < k)
    (ku : k ≤ 491000) (ck : k.Coprime 315) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : 381 ≤ p) (pq : p < q) (qr : q < r) (pu : p ≤ 31000) (qu : q ≤ 1000000) (ru : r ≤ 188000000)
    (z : ℕ) (lo : 1002 ≤ z) (hi : z ≤ 2*M*p*q*k) :
    ∃ T ⊆ (M*p*q*r*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hp hq hr hl pq qr pu qu ru
  have sub : (M*p*q*r).properDivisors ⊆ (M*p*q*r*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ 2*M*p*q
  · exact (block.mono sub) z lo (by omega)
  have large := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2*M)) hl) (by omega : 381 ≤ q)
  change 2*36835785*381*381 ≤ _ at large
  have hne : k ≠ 1 := by rintro rfl; rw [mul_one] at hi; omega
  obtain ⟨w,wu,hw,T,ht,hnd,et⟩ := residue kp ku ck hne lo
  have dvd : k ∣ z-w := (Nat.modEq_iff_dvd' (by omega : w ≤ z)).mp hw
  let y := (z-w)/k
  have eq : y*k = z-w := Nat.div_mul_cancel dvd
  have yli : 1002 ≤ y := by unfold y; exact (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*M*p*q := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ 2*M*p*q*k) kp
  have tm : T ⊆ (M*p*q*r).properDivisors := by
    intro d h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (ht h)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left dv _) _) _, lt.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
        ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ hr.pos)))⟩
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
  rw [(hc.pow_right j).sum_divisors_mul, Nat.sum_divisors_prime_pow hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, Nat.sum_divisors_prime_pow hq, sum_range_succ, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem excess_dvd {b u z : ℕ} (bu : b ≤ 2) (hu : (315*347^(b+1)).Coprime u)
    (h : ∑ x ∈ (315*347^(b+1)*u).divisors, x = 2*(315*347^(b+1)*u)+z) :
    18 ∣ z ∨ 42 ∣ z := by
  have c : Nat.Coprime 315 347 := by decide
  rw [hu.sum_divisors_mul, (c.pow_right _).sum_divisors_mul,
    Nat.sum_divisors_prime_pow (show Nat.Prime 347 by decide +kernel),
    show ∑ x ∈ Nat.divisors 315, x = 624 by decide] at h
  interval_cases b <;> simp only [sum_range_succ, sum_range_zero, pow_zero] at h <;> omega

private theorem not_weird {d e p q r i j l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hl : 381 ≤ p) (pq : p < q) (qr : q < r) :
    let n := 315*337^(d+1)*347^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  let k := 337^d*347^e*p^i*q^j*r^l
  have kp : 0 < k := by unfold k; positivity
  have nk : n = M*p*q*r*k := by
    unfold n M k
    rw [pow_succ 337, pow_succ 347, pow_succ p, pow_succ q, pow_succ r]
    ring
  have bound := sz
  rw [nk] at bound
  have base := (Nat.le_mul_of_pos_right _ kp).trans_lt bound
  have low := Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hl) (by omega : 381 ≤ q)
  have ku : k ≤ 491000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low (by omega : 381 ≤ r))).trans_lt bound
    change 36835785*381*381*381*k < 10^21 at this
    omega
  have ru : r ≤ 188000000 := by
    have := (Nat.mul_le_mul_right r low).trans_lt base
    change 36835785*381*381*r < 10^21 at this
    omega
  have qu : q ≤ 1000000 := by
    by_contra! h
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hl)
      (by omega : 1000000 ≤ q)) (by omega : 1000000 ≤ r)).trans_lt base) (by decide)
  have pu : p ≤ 31000 := by
    by_contra! h
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M)
      (by omega : 31000 ≤ p)) (by omega : 31000 ≤ q)) (by omega : 31000 ≤ r)).trans_lt base) (by decide)
  have eu : e ≤ 2 := by
    by_contra! h
    have dv : 347^3 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 347 h) _) _) _) _
    exact absurd ((Nat.le_of_dvd kp dv).trans ku) (by decide)
  have cp := coprime_base hp hl
  have cq := coprime_base hq (by omega)
  have cr := coprime_base hr (by omega)
  unfold M at cp cq cr
  simp only [Nat.coprime_mul_iff_left] at cp cq cr
  have ck : k.Coprime 315 := by
    unfold k
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 337 315).pow_left _,
      (by decide : Nat.Coprime 347 315).pow_left _⟩, cp.1.1.symm.pow_left _⟩,
      cq.1.1.symm.pow_left _⟩, cr.1.1.symm.pow_left _⟩
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases lo : 1002 ≤ z+1
    · let u := 315*337^(d+1)*347^(e+1)*p^(i+1)*q^(j+1)
      have hu : 0 < u := by unfold u; positivity
      have cc : u.Coprime r := by
        unfold u
        simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
        exact ⟨⟨cr, (Nat.coprime_primes hp hr).mpr (by omega)⟩, (Nat.coprime_primes hq hr).mpr qr.ne⟩
      have hi := upper (j := l) hu hr cc hd excess
      have prod : 2*u*r^l = 2*M*p*q*k := by
        unfold u M k
        rw [pow_succ 337, pow_succ 347, pow_succ p, pow_succ q]
        ring
      rw [prod] at hi
      rw [nk]
      exact lift_blocks kp ku ck hp hq hr hl pq qr pu qu ru (z+1) lo hi
    let v := 337^(d+1)*p^(i+1)*q^(j+1)*r^(l+1)
    have cv : (315*347^(e+1)).Coprime v := by
      unfold v
      simp only [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left,
        Nat.coprime_pow_left_iff (Nat.succ_pos _), Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      have a : Nat.Coprime 315 337 := by decide
      have b : Nat.Coprime 347 337 := by decide
      tauto
    have eq : n = 315*347^(e+1)*v := by unfold n v; ring
    rw [eq] at excess
    obtain ⟨T,ht,h⟩ := small (by omega : z+1 < 1002) (excess_dvd eu cv excess)
    refine ⟨T, ht.trans ?_, h⟩
    rw [nk]
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) _) _,
      lt.trans_le ((Nat.le_mul_of_pos_right _ pl).trans ((Nat.le_mul_of_pos_right _ ql).trans
        ((Nat.le_mul_of_pos_right _ rl).trans (Nat.le_mul_of_pos_right _ kp))))⟩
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

end OMA.Tail381

open OMA.Tail381

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro xs ys hfit _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,l⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hpq, _, hq, _, hj, hqr, _, hr, _, hl, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨_, rfl, h₃⟩ := fixed_slot h₂
  obtain ⟨d, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨e, _, rfl, h₅⟩ := free_slot h₄
  obtain rfl := List.forall₂_nil_left_iff.mp h₅
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (i := i) (j := j) (l := l)
    hp hq hr hp₀ (by omega) (by omega)

