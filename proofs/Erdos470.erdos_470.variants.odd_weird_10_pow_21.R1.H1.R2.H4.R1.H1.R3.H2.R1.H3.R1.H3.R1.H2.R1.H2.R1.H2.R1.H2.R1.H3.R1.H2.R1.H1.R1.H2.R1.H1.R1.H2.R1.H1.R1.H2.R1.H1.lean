import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @para1lel

/-
Write n=3591·dmpqrst·k with d=29, m=31 and all the extra
powers collected in k. A proper-divisor interval starting at 46 covers
the excess by successively scaling by those primes, then by k. To adjust
the residue modulo k we need one unscaled subset avoiding multiples of k.
If k divides 3591 use a shifted interval, otherwise one of dm, dp, mp
keeps the interval disjoint from the multiples of k.

The ratio bound for the sum of divisors implies p < 435.
The seed includes 29+9+3+1=42. Two Bézout congruences rule out the
remaining uncovered small excesses. For a repeated least prime r in the
last triple, r³ divides its product or 1+r+r² divides its divisor sum.
For simple r, the remaining pair has even divisor sum or square product.
-/

namespace OMA.RepeatedThreeAt2931
open Finset

private abbrev M : ℕ := 27*7*19
private def first : List ℕ := [29]
private def second : List ℕ := [31]
private def third : List ℕ := [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433]
private def holes : List ℕ := [2,5,6,14,15,18,45]

/-- All sums in the interval from 46 to `n - 46` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 46 ≤ z → z + 46 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 91 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 46 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 92 ≤ m) (hp : 0 < p) (hw : 46 * p + 92 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-46) * p) := by
  intro z lo hi
  by_cases hz : z + 46 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-46)/p) (m-46)
  have yl : 46 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 46 := min_le_right _ _
  have ylo : y * p ≤ z - 46 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 46 ≤ n := by
    unfold y
    rcases le_total ((z-46)/p) (m-46) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-46) hp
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

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 91 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n k : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true)
    (small : ∀ d ∈ A, d < k) {z : ℕ} (lo : 46 ≤ z) (hi : z + 46 ≤ n + L.sum)
    (lim : z ≤ k+45) : ∃ T ⊆ A ∪ L.toFinset, (∀ d ∈ T, d < k) ∧ ∑ d ∈ T, d = z := by
  induction L generalizing A n with
  | nil =>
    obtain ⟨T,hT,e⟩ := base z lo (by simpa using hi)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : d < k
    · have step := base.adjoin (dis d (by simp)) ok.1
      have hdis : ∀ a ∈ L, a ∉ insert d A := by
        intro a ha ha'
        rcases mem_insert.mp ha' with rfl | h'
        · exact hd ha
        · exact dis a (List.mem_cons_of_mem _ ha) h'
      have hsm : ∀ a ∈ insert d A, a < k := by
        intro a ha
        rcases mem_insert.mp ha with rfl|h'
        · exact h
        exact small a h'
      simpa using ih step hn hdis ok.2 hsm (by simpa [add_assoc] using hi)
    obtain ⟨T,hT,e⟩ := base z lo (by omega)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩

private def base : List ℕ := [1,3,7,9,19,21,27,57,63,133,171,189,399,513,1197]
private def seed (d : ℕ) : List ℕ := base ++ [d,3*d,7*d,9*d,19*d]
private def more (d : ℕ) : List ℕ := [21*d,27*d,57*d,63*d,133*d,171*d,189*d,399*d,513*d,1197*d]

private theorem interval {L : List ℕ} {n : ℕ} (hn : L.Nodup)
    (ok : (mask L >>> 46) % 2^(n-91) = 2^(n-91)-1) : Covers L.toFinset n := by
  intro z lo hi
  have h := congrArg (fun a => Nat.testBit a (z-46)) ok
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show z-46 < n-91 by omega, decide_true, Bool.true_and] at h
  exact witness hn h

private theorem prefix_cover {d : ℕ} (hd : d ∈ first ++ second) :
    Covers (M*d).properDivisors (2700*d) := by
  have tab : ∀ i ∈ first ++ second,
      (seed i).Nodup ∧ (mask (seed i) >>> 46) % 2^((seed i).sum-91) = 2^((seed i).sum-91)-1 ∧
      (more i).Nodup ∧ (∀ v ∈ more i, v ∉ seed i) ∧ growth (seed i).sum (more i) = true ∧
      2700*i ≤ (seed i).sum + (more i).sum ∧
      ∀ v ∈ seed i ++ more i, v ∣ M*i ∧ v < M*i := by decide +kernel
  obtain ⟨hn,mask_ok,nd,dis,gr,lb,dvs⟩ := tab d hd
  intro z lo hi
  have small : ∀ v ∈ (seed d).toFinset, v < M*d := fun v hv =>
    (dvs v (List.mem_append_left _ (List.mem_toFinset.mp hv))).2
  have hd0 : 0 < d := (by decide : ∀ i ∈ first ++ second, 0 < i) d hd
  obtain ⟨T,hT,_,eT⟩ := extend_list (interval hn mask_ok) nd
    (by simpa only [List.mem_toFinset] using dis) gr small lo (hi.trans lb) (by unfold M; omega)
  refine ⟨T,?_,eT⟩
  intro v hv
  exact Nat.mem_properDivisors.mpr (dvs v (by simpa only [List.mem_append,List.mem_toFinset,mem_union] using hT hv))

private theorem tiny {n d z : ℕ} (hd : d ∈ first) (dv : M*d ∣ n) (np : 0 < n)
    (hu : z < 46) (miss : z ∉ holes) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  have tab : ∀ i ∈ first, (seed i).Nodup ∧ (∀ v ∈ seed i, v ∣ M*i ∧ v < M*i) ∧
      ∀ x ∈ List.range 46, x ∉ holes → (mask (seed i)).testBit x = true := by decide +kernel
  obtain ⟨hn,ds,bits⟩ := tab d hd
  obtain ⟨T,hT,e⟩ := witness hn (bits z (List.mem_range.mpr hu) miss)
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

private def forbidden : List ℕ := [21,27,57,63,133,171,189,399,513,1197,3591]
private def special (d k : ℕ) := (seed d).filter (fun i => decide (¬ k ∣ i))

private theorem special_cover {d k a w : ℕ} (hd : d ∈ first) (kl : 19 < k) (kb : k ∣ M)
    (dv : M*d ∣ a) (ap : 0 < a) (lo : 240 ≤ w) (hi : w ≤ k+239) :
    ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ k ∣ v) ∧ ∑ v ∈ T, v = w := by
  have hk : k ∈ forbidden := by
    have : M.divisors = ([1,3,7,9,19] ++ forbidden).toFinset := by decide +kernel
    have v := Nat.mem_divisors.mpr ⟨kb, (by decide : M ≠ 0)⟩
    rw [this,List.mem_toFinset,List.mem_append] at v
    exact v.resolve_left (by simp; omega)
  have tab : ∀ i ∈ first, ∀ j ∈ forbidden, (special i j).Nodup ∧
      (mask (special i j) >>> 240) % 2^j = 2^j-1 ∧
      ∀ v ∈ special i j, v ∣ M*i ∧ v < M*i ∧ ¬ j ∣ v := by decide +kernel
  obtain ⟨hn,bits,ds⟩ := tab d hd k hk
  have h := congrArg (fun x => Nat.testBit x (w-240)) bits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show w-240 < k by omega, decide_true, Bool.true_and] at h
  obtain ⟨T,hT,e⟩ := witness hn h
  refine ⟨T,?_,fun v hv => (ds v (List.mem_toFinset.mp (hT hv))).2.2,e⟩
  intro v hv
  obtain ⟨div,lt,_⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd ap dv)⟩

private theorem scaled_disjoint {A B : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (B.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 46*p + 92 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) (ha : 0 < a) (hh : a < 29) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) : M.Coprime p := by
  change Nat.Coprime (27*7*19) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem avoid_div {k x y n : ℕ} (hc : x.Coprime y)
    (dx : k ∣ n*x) (dy : k ∣ n*y) : k ∣ n := by
  have := Nat.dvd_gcd dx dy
  rwa [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at this

private theorem residue {d m p k w a : ℕ}
    (hd : d ∈ first) (hm : m ∈ second) (dl : 29 ≤ d) (dm : d < m) (mp : m < p)
    (dd : d.Prime) (pm : m.Prime) (pp : p.Prime) (mu : m < 139) (pu : p < 435)
    (dv : M*d*m*p ∣ a) (ap : 0 < a) (ku : k ≤ 1910000) (kl : 19 < k)
    (lo : 240 ≤ w) (hi : w ≤ k+239) :
    ∃ T ⊆ a.properDivisors, (∀ x ∈ T, ¬ k ∣ x) ∧ ∑ x ∈ T, x = w := by
  have use_block : ∀ {b n : ℕ}, b ∣ a → ¬ k ∣ b → Covers b.properDivisors n → w+46 ≤ n →
      ∃ T ⊆ a.properDivisors, (∀ x ∈ T, ¬ k ∣ x) ∧ ∑ x ∈ T, x = w := by
    intro b n bd skip cov hu
    obtain ⟨T,hT,e⟩ := cov w (by omega) hu
    refine ⟨T,?_,fun x hx kx => skip (kx.trans (Nat.mem_properDivisors.mp (hT hx)).1),e⟩
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hT hx)
    exact Nat.mem_properDivisors.mpr ⟨dv.trans bd,lt.trans_le (Nat.le_of_dvd ap bd)⟩
  have dm_dv : M*d*m ∣ a := dvd_trans (dvd_mul_right ..) dv
  by_cases h : k ∣ M
  · exact special_cover hd kl h (dvd_trans (dvd_mul_right ..) dm_dv) ap lo hi
  have two : ∀ x y : ℕ, x ∈ first ++ second → x.Prime → y.Prime → 29 ≤ x → x < y → y < 435 →
      M*x*y ∣ a → ¬ k ∣ M*x*y → ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ k ∣ v) ∧ ∑ v ∈ T, v = w := by
    intro x y hx xp yp xl xy yu da skip
    have start := prefix_cover hx
    have cov := extend_prime start yp ((coprime_base yp (by omega)).mul_left
      ((Nat.coprime_primes xp yp).mpr xy.ne)) (by omega)
    have := Nat.mul_le_mul (show 78300 ≤ 2700*x by omega) (show 30 ≤ y by omega)
    exact use_block da skip cov (by omega)
  have dm' := List.mem_append_left second hd
  by_cases h₁ : k ∣ M*d*m
  · by_cases h₂ : k ∣ M*d*p
    · have early := avoid_div ((Nat.coprime_primes pm pp).mpr mp.ne) h₁ h₂
      refine two m p (List.mem_append_right first hm) pm pp (by omega) mp pu
        (dvd_trans (mul_dvd_mul_right (mul_dvd_mul_right (dvd_mul_right ..) m) p) dv) ?_
      intro h₃
      rw [mul_assoc M m p] at h₃
      exact h (avoid_div (((Nat.coprime_primes dd pm).mpr dm.ne).mul_right
        ((Nat.coprime_primes dd pp).mpr (by omega))) early h₃)
    exact two d p dm' dd pp dl (by omega) pu (dvd_trans (mul_dvd_mul_right (dvd_mul_right ..) p) dv) h₂
  exact two d m dm' dd pm dl dm (by omega) dm_dv h₁

private theorem lift_blocks {k a b z : ℕ}
    (kp : 0 < k) (ku : k ≤ 1910000) (bl : 100000000 ≤ b)
    (block : Covers a.properDivisors (b*19+46))
    (res : ∀ w : ℕ, 19 < k → 240 ≤ w → w ≤ k+239 →
      ∃ T ⊆ a.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w)
    (lo : 46 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ d ∈ T, d = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases h : z ≤ b*19
  · exact (block.mono sub) z lo (by omega)
  have kl : 19 < k := by
    by_contra! h'
    have := hi.trans (Nat.mul_le_mul_left b h')
    omega
  let w := 240+(z-240)%k
  let y := (z-240)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (by omega : 240 ≤ z)]
  have wu : w < 240+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨T,hT,avoid,eT⟩ := res w kl (Nat.le_add_right ..) (by omega)
  have yl : 46 ≤ y := by
    by_contra! h'
    have := Nat.mul_le_mul_right k (show y ≤ 45 by omega)
    omega
  have yh : y ≤ b := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block y yl (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact avoid _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · exact hT.trans sub
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, eT]
  · rw [← sum_mul,eU,eq]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private theorem blocks {d m p q r s t : ℕ} (hd : d ∈ first) (dd : d.Prime) (dl : 29 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 31 ≤ m)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 31 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 53 ≤ t) (mu : m < 139) (pu : p < 435) (qu : q ≤ 2302)
    (ru : r ≤ 8814) (su : s ≤ 126200) (tu : t ≤ 339000000) :
    Covers (M*d*m*p*q*r*s*t).properDivisors (2*M*d*m*p*q*r*s*19+46) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := extend_prime (prefix_cover (List.mem_append_left second hd)) hm
    ((coprime_base hm (by omega)).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) (by omega)
  have lowm := Nat.mul_le_mul (show 78300 ≤ 2700*d by omega) ml
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*d*m).Coprime w := fun w hw mw =>
    ((coprime_base hw (by omega)).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul lowm hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 32 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 31 ≤ r)
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 31 ≤ s)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M*19+46 ≤ 2700*t := by change 2*3591*19+46 ≤ _; omega
  have dp := dd.pos
  have low : 0 < d*m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*d*m*p*q*r*s*19+46 ≤ (2*M*19+46)*(d*m*p*q*r*s) := by nlinarith only [low]
    _ ≤ (2700*t)*(d*m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 2700*d*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d h e f u v a : ℕ) := 3^h*7^e*19^f*d^u*m^v*p^a
private def core (m p d h e f u v a : ℕ) := 3^(h+3)*7^(e+1)*19^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d h e f u v a : ℕ) :=
  geom 3 (h+3)*geom 7 (e+1)*geom 19 (f+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))

private def clearTail (q n s x y : ℕ) : Bool :=
  decide (x ≤ q^3) || (List.range (min 8814 (3*n/(n-s))-q)).all fun i =>
    let r := i+(q+1)
    decide (¬ r ∣ x) || decide (x < r^3) || decide (¬ Nat.Coprime 223092870 r) ||
    decide (¬ (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∧ ¬ (r+1 ∣ y ∧ (2*(r+1) ∣ y ∨ (x/r)%7 ∈ [0,1,2,4])))

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      clearTail q n s x ((n*x+z)/s)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 2302 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (¬ Nat.Coprime 223092870 q) || (List.range 5).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

private def certified (m p d h e f u v a : ℕ) : Bool :=
  let s := sigma m p d h e f u v a
  let n := 2*core m p d h e f u v a
  decide (n ≤ s) ||
    (decide (46 ≤ n.gcd s) ||
      (decide (2 ∣ s) && [2,6,14,18].all (checkGap p n s)))

/-- At each prime, pass only the remaining quotient to the next check. -/
private def scan (cap b limit : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  (List.range limit).all fun i => decide (cap < b^i) || test (cap / b^i) i

private theorem scan_sound {cap b limit i tail : ℕ} {test : ℕ → ℕ → Bool}
    (ok : scan cap b limit test = true) (hb : 0 < b) (hi : i < limit)
    (ht : 0 < tail) (h : tail * b^i ≤ cap) :
    test (cap / b^i) i = true ∧ tail ≤ cap / b^i := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have lo := (Nat.le_mul_of_pos_left _ ht).trans h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  exact ⟨row.resolve_left (not_lt_of_ge lo), (Nat.le_div_iff_mul_le (pow_pos hb i)).mpr h⟩

private def checkPrime (d m p : ℕ) : Bool :=
  decide (¬ m < p) || decide (133*d*m*p ≤ 144*(d-1)*(m-1)*(p-5)) ||
    scan (min 1910000 ((10^21-1)/(M*d*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c d 5 fun c u =>
    scan c 19 6 fun c f =>
    scan c 7 9 fun c e =>
    scan c 3 14 fun _ h => certified m p d h e f u v a

set_option maxRecDepth 4096 in
private theorem table : (first.all fun d => second.all fun m =>
    decide (¬ d < m) || third.all (checkPrime d m)) = true := by
  decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : Nat.Coprime 223092870 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp pl (by decide) (by decide)

/-- The product and divisor sum have relative difference at most D/q
    measured against the larger quantity, if all D primes are at least q. -/
private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem Ratio.mul {q d e x y u v : ℕ} (a : Ratio q d x y) (b : Ratio q e u v) :
    Ratio q (d+e) (x*u) (y*v) := by
  refine ⟨Nat.mul_le_mul a.1 b.1, ?_⟩
  calc
    q*(y*v) ≤ (q*x+d*y)*v := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ a.2
    _ = (q*v)*x + d*(y*v) := by ring
    _ ≤ (q*u+e*v)*x + d*(y*v) := Nat.add_le_add_right (Nat.mul_le_mul_right _ b.2) _
    _ = q*(x*u)+d*(y*v)+(e*v)*x := by ring
    _ ≤ q*(x*u)+d*(y*v)+(e*v)*y := Nat.add_le_add_left (Nat.mul_le_mul_left _ a.1) _
    _ = q*(x*u)+(d+e)*(y*v) := by ring

private theorem Ratio.bound {p d x y n s z : ℕ} (rat : Ratio p d x y)
    (eq : s*y = n*x+z) (defic : s < n) (xp : 0 < x) :
    p ≤ d*n/(n-s) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defic)).mpr
  have low : p*n*y ≤ p*s*y + d*n*y := calc
    p*n*y = n*(p*y) := by ring
    _ ≤ n*(p*x + d*y) := Nat.mul_le_mul_left _ rat.2
    _ = p*(n*x) + d*n*y := by ring
    _ ≤ p*(s*y) + d*n*y := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = p*s*y + d*n*y := by ring
  rw [Nat.mul_sub]
  have := Nat.le_of_mul_le_mul_right (show p*n*y ≤ (p*s+d*n)*y by rw [add_mul]; exact low) (xp.trans_le rat.1)
  omega

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩

private theorem reject_sound {n s q r x y z : ℕ} (cert : reject q n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*x < 2*10^21) (he : s*y = n*x+z)
    (hl : 31 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 8814) (rat : Ratio r 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ (r+1 ∣ y ∧ (2*(r+1) ∣ y ∨ (x/r)%7 ∈ [0,1,2,4]))) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  have ey : (n*x+z)/s = y := by rw [← he,Nat.mul_div_cancel_left _ hs]
  simp only [Nat.sub_add_cancel hp, et, ey, clearTail, Bool.or_eq_true, decide_eq_true_eq] at row
  have lim := le_min ru (rat.bound he de xp)
  have test := List.all_eq_true.mp (row.resolve_left (not_le.mpr xl)) (r-(q+1))
    (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel qr, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨h₁,h₂⟩ := test.resolve_left (fun c => c.elim (fun h => h.elim
    (fun hd => hd rd) (not_lt_of_ge rx)) (fun h => h (wheel hr (by omega))))
  exact rd'.elim h₁ h₂

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (pl : 31 ≤ p) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 2302) (ru : r ≤ 8814) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ (r+1 ∣ y ∧ (2*(r+1) ∣ y ∨ (x/r)%7 ∈ [0,1,2,4]))) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 2302 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have test := List.all_eq_true.mp (row.resolve_left (not_not.mpr (wheel hq (by omega))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat rd rx rd'

private theorem mul_bound {d b y x a c v u : ℕ} (h : d*y ≤ b*x) (h' : a*v ≤ c*u) :
    d*a*(y*v) ≤ b*c*(x*u) := by
  rw [mul_mul_mul_comm d a y v, mul_mul_mul_comm b c x u]
  exact Nat.mul_le_mul h h'

private theorem restrict_first {m p d H e f u v a q j x y z : ℕ} (dl : 29 ≤ d) (dm : d < m)
    (ml : 31 ≤ m) (mp : m < p) (pq : p < q) (xp : 0 < x) (zp : 0 < z)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1) * x)+z)
    (rat : ∀ i ≤ p, Ratio i 3 x y) : m < 139 ∧ p < 435 ∧ 133*d*m*p > 144*(d-1)*(m-1)*(p-5) := by
  have h3 : 2*geom 3 (H+3) ≤ 3*3^(H+3) := by
    have := (ratio_one (le_refl 3) (H+3)).2; omega
  have h7 : 6*geom 7 (e+1) ≤ 7*7^(e+1) := by
    have := (ratio_one (le_refl 7) (e+1)).2; omega
  have h19 : 18*geom 19 (f+1) ≤ 19*19^(f+1) := by
    have := (ratio_one (le_refl 19) (f+1)).2; omega
  have hd : 28*geom d (u+1) ≤ 29*d^(u+1) := by
    have := (ratio_one dl (u+1)).2; omega
  have hm : 30*geom m (v+1) ≤ 31*m^(v+1) := by
    have := (ratio_one ml (v+1)).2; omega
  have pre : 72*(geom 3 (H+3) * geom 7 (e+1) * geom 19 (f+1)) ≤
      133*(3^(H+3) * 7^(e+1) * 19^(f+1)) := by
    have hh := mul_bound (mul_bound h3 h7) h19
    omega
  have pos : 0 < 3^(H+3)*7^(e+1)*19^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x := by
    have dp : 0 < d := by omega
    have mp' : 0 < m := by omega
    have pp : 0 < p := by omega
    have qp : 0 < q := by omega
    positivity
  unfold sigma core at eq
  simp only [mul_assoc] at pos eq
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    have tail := (((ratio_one hc (v+1)).mul (ratio_one (by omega : 139 ≤ p) (a+1))).mul
      (ratio_one (by omega : 139 ≤ q) (j+1))).mul (rat 139 (by omega))
    have post : 133*(geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        139*(m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound pre hd) post
    simp only [mul_assoc] at bad
    omega
  · by_contra! hc
    have tail := ((ratio_one hc (a+1)).mul (ratio_one (by omega : 435 ≤ q) (j+1))).mul
      (rat 435 (by omega))
    have post : 430*(geom p (a+1)*geom q (j+1)*y) ≤
        435*(p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound (mul_bound pre hd) hm) post
    simp only [mul_assoc] at bad
    omega
  · have hd' : (d-1)*geom d (u+1) ≤ d*d^(u+1) := by
      rw [Nat.sub_mul,one_mul]; exact Nat.sub_le_iff_le_add.mpr (by have := (ratio_one (le_refl d) (u+1)).2; omega)
    have hm' : (m-1)*geom m (v+1) ≤ m*m^(v+1) := by
      rw [Nat.sub_mul,one_mul]; exact Nat.sub_le_iff_le_add.mpr (by have := (ratio_one (le_refl m) (v+1)).2; omega)
    have post : (p-5)*(geom p (a+1)*geom q (j+1)*y) ≤ p*(p^(a+1)*q^(j+1)*x) := by
      have h := (((ratio_one (le_refl p) (a+1)).mul (ratio_one pq.le (j+1))).mul (rat p le_rfl)).2
      rw [Nat.sub_mul]; exact Nat.sub_le_iff_le_add.mpr (by omega)
    have bound := mul_bound (mul_bound (mul_bound pre hd') hm') post
    let A := 72*(d-1)*(m-1)*(p-5)
    have ap : 0 < A := by
      unfold A
      have : 0 < d - 1 := by omega
      have : 0 < m - 1 := by omega
      have : 0 < p - 5 := by omega
      positivity
    change A * _ ≤ 133*d*m*p * _ at bound
    simp only [mul_assoc] at bound
    rw [eq] at bound
    have raw : 2*A < 133*d*m*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := 3^(H+3)*(7^(e+1)*(19^(f+1)*(d^(u+1)*(m^(v+1)*(p^(a+1)*(q^(j+1)*x)))))))
      rw [mul_comm 2 A, mul_assoc A]
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right zp) ap) ?_
      simpa only [mul_assoc] using bound
    unfold A at raw
    simp only [←mul_assoc] at raw
    exact raw

private theorem gaps {m p d H e f u v a x y z q r j : ℕ} (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 29 ≤ d) (dm : d < m) (guard : 133*d*m*p > 144*(d-1)*(m-1)*(p-5)) (ml : 31 ≤ m)
    (mp : m < p) (pl : 31 ≤ p) (zp : 0 < z)
    (budget : factor m p d H e f u v a * (M*d*m*p^5) < 10^21)
    (ku : factor m p d H e f u v a ≤ 1910000) (size : core m p d H e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma m p d H e f u v a < 2*core m p d H e f u v a)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1) * x)+z)
    (deq : sigma m p d H e f u v a * geom q (j+1) < 2*(core m p d H e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 2302) (ru : r ≤ 8814) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ (r+1 ∣ y ∧ (2*(r+1) ∣ y ∨ (x/r)%7 ∈ [0,1,2,4]))) :
    z ∉ holes := by
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor m p d H e f u v a := by unfold factor; positivity
  have hu : H < 14 := by
    by_contra! h
    have dv : 3^14 ∣ factor m p d H e f u v a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : 19^6 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 5 := by
    by_contra! h
    have dv : d^5 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left dl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 5 := by
    by_contra! h
    have dv : m^5 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 31 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 5 := by
    by_contra! h
    have dv : p^5 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have row := List.all_eq_true.mp (List.all_eq_true.mp table d hd) m hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at row
  have tab := List.all_eq_true.mp (row.resolve_left (not_not.mpr dm)) p hp
  simp only [checkPrime,Bool.or_eq_true,decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (fun H => H.elim (not_not.mpr mp) (not_le.mpr guard))
  have rem : factor m p d H e f u v a ≤ (10^21-1)/(M*d*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < M*d*m*p^5)).mpr
    omega
  have rem := le_min ku rem
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mp0 vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 dp uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 (by decide) fu (by positivity) h3
  obtain ⟨t5,h5⟩ := scan_sound t4 (by decide) eu (by positivity) h4
  obtain ⟨cert,_⟩ := scan_sound t5 (by decide) hu Nat.one_pos (by simpa using h5 : 1 * 3^H ≤ _)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le.mpr defic)
  have hn : 0 < 2 * core m p d H e f u v a := by unfold core; positivity
  have hs : 0 < sigma m p d H e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core m p d H e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  intro hz
  have prop : ∀ i ∈ holes, i < 46 ∧ (2 ∣ i → i ∈ [2,6,14,18]) := by decide
  obtain ⟨small,exceptions⟩ := prop z hz
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_right (2*core m p d H e f u v a) (sigma m p d H e f u v a)) (geom q (j+1))) y
  rw [eq] at dv
  have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_left (2*core m p d H e f u v a) (sigma m p d H e f u v a)) (q^(j+1))) x)).mp dv
  rcases checks with cg|checks
  · exact (not_le.mpr small) (cg.trans (Nat.le_of_dvd zp add))
  have even := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left checks.1 (geom q (j+1))) y
  rw [eq] at even
  have hz := exceptions ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) x)).mp even)
  exact checkGap_sound (List.all_eq_true.mp checks.2 z hz) hs defic sz eq deq (by omega) pq qr hq hr qu ru ju
    rat ratq rd rx rd'

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {d m p : ℕ} (dd : d.Prime) (dl : 29 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (H e f u v a : ℕ) :
    ∑ x ∈ (core m p d H e f u v a).divisors, x = sigma m p d H e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*19^(f+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*19^(f+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*19^(f+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime dd dl (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)) (19^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 19), geom_eq dd,
    geom_eq hm, geom_eq pp]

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


/-- A pair of odd prime powers with odd divisor sum is a square. -/
private theorem pair_square {s t : ℕ} (hs : s.Prime) (s2 : 2 < s) (ht : t.Prime)
    (t2 : 2 < t) (b c : ℕ) :
    2 ∣ geom s b * geom t c ∨ (s^b*t^c)%7 ∈ [0,1,2,4] := by
  have parity : ∀ p : ℕ, p.Prime → 2 < p → ∀ i, geom p i % 2 = (i+1)%2 := by
    intro p hp hp2 i
    have ho : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [geom, Nat.add_mod, ih, Nat.pow_mod p, ho, one_pow]
      omega
  by_cases h : 2 ∣ geom s b * geom t c
  · exact .inl h
  right
  have ns : geom s b % 2 ≠ 0 := fun e => h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero e) _)
  have nt : geom t c % 2 ≠ 0 := fun e => h (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _)
  rw [parity s hs s2] at ns
  rw [parity t ht t2] at nt
  have he : s^b*t^c = (s^(b/2)*t^(c/2))^2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul,show b/2*2 = b by omega,show c/2*2 = c by omega]
  rw [he, Nat.pow_mod]
  have sq : ∀ i ∈ List.range 7, i^2%7 ∈ [0,1,2,4] := by decide
  exact sq _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

private theorem not_weird {m d H e f u v a p q r s t j l b c : ℕ}
    (ed : d = 29) (em : m = 31) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d H e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have dd : d.Prime := by rw [ed]; decide
  have ml : 31 ≤ m := by omega
  have dm : d < m := by omega
  have dl : 29 ≤ d := by omega
  have dpos := dd.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47),(48,53)], ∀ i ∈ List.range 53,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47),(48,53)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 53
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47),(48,53)], a.2 ≤ 53) a ha) (by omega)
  have hl : 37 ≤ p := advance (32,37) (by simp) p (by omega) pp
  have q47 : 41 ≤ q := advance (38,41) (by simp) q (by omega) hq
  have r53 : 43 ≤ r := advance (42,43) (by simp) r (by omega) hr
  have s59 : 47 ≤ s := advance (44,47) (by simp) s (by omega) hs
  have t61 : 53 ≤ t := advance (48,53) (by simp) t (by omega) ht
  let k := factor m p d H e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 H 3,pow_succ 7, pow_succ 19, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M dl) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) q47) r53) s59
  have ku : k ≤ 1910000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low t61)).trans_lt bound
    change 3591*29*31*37*41*43*47*53*k < 10^21 at this
    omega
  have tu : t ≤ 339000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 3591*29*31*37*41*43*47*t < 10^21 at this
    omega
  have qu : q ≤ 2302 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 2302 ≤ q)) (by omega : 2302 ≤ r))
      (by omega : 2302 ≤ s)) (by omega : 2302 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 8814 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q47) (by omega : 8814 ≤ r))
      (by omega : 8814 ≤ s)) (by omega : 8814 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 126200 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q47) r53) (by omega : 126200 ≤ s))
      (by omega : 126200 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*d*m*p^5 ≤ M*d*m*p*q*r*s*t := by
    rw [show M*d*m*p^5 = M*d*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d H e f u v a).Coprime w := by
    intro w hv pv
    have C := (((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes dd hv).mpr (by omega))).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^3*7*19*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have bounded : d ∈ first ∧ m ∈ second ∧ m < 139 ∧ p < 435 ∧ z+1 ∉ holes := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core m p d H e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core m p d H e f u v a*q^(j+1)).Coprime x := by
      unfold x
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _),
        Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨fc r hr (by omega),(Nat.coprime_primes hq hr).mpr qr.ne⟩,
        ⟨fc s hs (by omega),(Nat.coprime_primes hq hs).mpr (by omega)⟩⟩,
        ⟨fc t ht (by omega),(Nat.coprime_primes hq ht).mpr (by omega)⟩⟩
    have sx : ∑ i ∈ x.divisors, i = y := by
      have c₁ := (Nat.coprime_primes hr hs).mpr rs.ne
      have c₂ := (Nat.coprime_primes hr ht).mpr (show r ≠ t by omega)
      have c₃ := (Nat.coprime_primes hs ht).mpr st.ne
      unfold x y
      rw [(((c₂.pow_left _).mul_left (c₃.pow_left _)).pow_right _).sum_divisors_mul,
        ((c₁.pow_left _).pow_right _).sum_divisors_mul, geom_eq hr, geom_eq hs, geom_eq ht]
    rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum dd dl dm hm pp mp, geom_eq hq] at excess
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p d H e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core m p d H e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum dd dl dm hm pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum dd dl dm hm pp mp, geom_eq hq] at deq
    have dv : factor m p d H e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p d H e f u v a * (M*d*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 5 := by
      by_contra! h
      have d5 : q^5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left q47 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    obtain ⟨mu,pu,guard⟩ := restrict_first dl dm ml mp pq (by unfold x; positivity) (by omega) excess
      (fun i hi => ratio i (by omega))
    have md : d ∈ first := by rw [ed]; decide
    have mm : m ∈ second := by rw [em]; decide
    have pm := (by decide +kernel : ∀ i ∈ List.range 435, 37 ≤ i → Nat.Prime i → i ∈ third) p
      (List.mem_range.mpr pu) hl pp
    refine ⟨md,mm,by omega,by omega,?_⟩
    refine gaps md mm pm dl dm guard (by omega) mp (by omega) (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ru ju
      (ratio r le_rfl) (ratio q qr.le) rd rx ?_
    by_cases h : l = 0
    · right
      subst l
      have e : geom r (0+1) = r+1 := by simp [geom,add_comm]
      unfold x y
      rw [e, pow_one, mul_assoc r, Nat.mul_div_cancel_left _ rp, mul_assoc (r+1)]
      refine ⟨dvd_mul_right .., ?_⟩
      rcases pair_square hs (by omega) ht (by omega) (b+1) (c+1) with dv|sq
      · left
        rw [mul_comm 2]
        exact mul_dvd_mul_left _ dv
      exact .inr sq
    left
    have h2 : 2 ≤ l+1 := by omega
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h2) _) _, ?_, ?_⟩
    · rw [show r^4 = r^2*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right rp h2)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    by_cases h3 : 3 ≤ l+1
    · exact Or.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h3) _) _)
    right
    have hl1 : l = 1 := by omega
    subst l
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨md,mm,mu,pu,lo⟩ := bounded
  have hi : z+1 ≤ 2*M*d*m*p*q*r*s*k := by
    let pref := core m p d H e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : pref*t^(c+1) = M*d*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dv : M*d*m*p*q ∣ M*d*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bl : 100000000 ≤ 2*M*d*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks md dd dl dm hm (by omega) mp pp hq hr hs ht (by omega) pq qr rs st (by omega) mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 46 ≤ z+1
    · rw [nk]
      refine lift_blocks kp ku bl block ?_ large hi
      exact fun w kl => residue md mm dl dm mp dd hm pp mu pu (dvd_trans (dvd_mul_right ..) dv) (by unfold M; positivity) ku kl
    refine tiny md ?_ (by unfold n core; positivity) (by omega) lo
    rw [nk]
    exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) dv) _
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem free_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,false) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

end OMA.RepeatedThreeAt2931

open OMA.RepeatedThreeAt2931

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys h _
  obtain ⟨hx,hy,hlen⟩ := h
  obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨H, _, rfl, h₃⟩ := free_slot hx
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨u, _, rfl, h₇⟩ := free_slot h₅
  obtain ⟨v, _, rfl, h₈⟩ := free_slot h₇
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain rfl := List.forall₂_nil_left_iff.mp h₈
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := 29) (m := 31) (H := H) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    rfl rfl (by decide) (by omega) hp hq hr hs ht (by omega) (by omega) (by omega) (by omega)
