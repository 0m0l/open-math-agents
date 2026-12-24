import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1
-- Credit: @para1lel

/-
Let m,p,q,r,s,t be the six increasing primes after 31. Write
M = 3³·7·13·31 = 76167, n = M·mpqrst·k. For m≥53 we have k≤600000.
Proper divisor subset sums of M fill the interval [19,67000−19]. Extend
by scaled copies through the six primes. To pass to k times this block,
use an unscaled residue sum free of multiples of k. For large residues a
single prime among m,p can be used unless k divides M.

Deficiency of n/t bounds the excess σ(n)−2n by 2n/t. Representing the
excess gives a complementary subset summing to n. The small holes are
2,5,6,15,18. A common factor of twice a prefix and its divisor sum
must divide the excess. Check this first for the powers of 3,7,13,31,
then after m. For the survivors check the linear congruence for the
product and divisor sum after p and after q. The least remaining prime
must divide the product and either occur twice or contribute a factor
of the divisor sum.
-/
namespace OMA.UpperThirteenThirtyOne
open Finset

/-- All sums in the interval from 19 to `n - 19` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 19 ≤ z → z + 19 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 37 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 19 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 38 ≤ m) (hp : 0 < p) (hw : 19 * p + 38 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-19) * p) := by
  intro z lo hi
  by_cases hz : z + 19 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-19)/p) (m-19)
  have yl : 19 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 19 := min_le_right _ _
  have ylo : y * p ≤ z - 19 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 19 ≤ n := by
    unfold y
    rcases le_total ((z-19)/p) (m-19) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-19) hp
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
  | n, d :: L => decide (d + 37 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n k : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true)
    (small : ∀ d ∈ A, d < k) {z : ℕ} (lo : 19 ≤ z) (hi : z + 19 ≤ n + L.sum)
    (lim : z ≤ k+18) : ∃ T ⊆ A ∪ L.toFinset, (∀ d ∈ T, d < k) ∧ ∑ d ∈ T, d = z := by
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

private abbrev M : ℕ := 27*7*13*31
private def seed : List ℕ := [1,3,7,9,13,21,27,31,39]

private theorem seed_cover : Covers seed.toFinset 151 := by
  have cert : ∀ i ∈ List.range 152, 19 ≤ i → i+19 ≤ 151 → (mask seed).testBit i = true := by
    decide +kernel
  exact fun z lo hi => witness (by decide) (cert z (List.mem_range.mpr (by omega)) lo hi)

private def rest : List ℕ := [63,91,93,117,189,217,273,279,351,403,651,819,837,1209,1953,2457,2821,3627,5859,8463,10881,25389]

private def offset (k : ℕ) := if k ≤ 39 then 19+4*k else 19

private theorem shifted {k w : ℕ} (kl : 18 < k) (ku : k ≤ 39) (lo : offset k ≤ w)
    (hi : w < offset k+k) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  let L := fun b : ℕ => [1,3,7,9,13,21,27,31,39,63,91,93,117].filter (fun d => decide (¬ b ∣ d))
  have tab : ∀ b ∈ List.range 40, 18 < b → (L b).Nodup ∧
      (∀ x ∈ L b, x ∣ M ∧ x < M ∧ ¬ b ∣ x) ∧
      (mask (L b) >>> offset b) % 2^b = 2^b - 1 := by decide +kernel
  obtain ⟨hn,ds,bits⟩ := tab k (List.mem_range.mpr (by omega)) kl
  have h := congrArg (fun a => Nat.testBit a (w-offset k)) bits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.add_sub_of_le lo, show w-offset k < k by omega, decide_true, Bool.true_and] at h
  obtain ⟨T,hT,e⟩ := witness hn h
  refine ⟨T,?_,fun x hx => (ds x (List.mem_toFinset.mp (hT hx))).2.2,e⟩
  intro x hx
  obtain ⟨dv,lt,_⟩ := ds x (List.mem_toFinset.mp (hT hx))
  exact Nat.mem_properDivisors.mpr ⟨dv,lt⟩

set_option maxRecDepth 4096 in
private theorem residue_small {k w : ℕ} (kl : 39 < k)
    (lo : 19 ≤ w) (hi : w ≤ k+18) (hu : w+19 ≤ 67000) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have ds : ∀ d ∈ seed.toFinset ∪ rest.toFinset, d ∣ M ∧ d < M := by
    simp only [mem_union, List.mem_toFinset, ← List.mem_append]
    decide +kernel
  have sm : ∀ d ∈ seed.toFinset, d < k := fun d h =>
    lt_of_le_of_lt ((by decide : ∀ u ∈ seed.toFinset, u ≤ 39) d h) (by omega)
  have length_bound : 67000 ≤ 151 + rest.sum := by
    decide +kernel
  obtain ⟨T,hT,small,e⟩ := extend_list (L := rest) seed_cover
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) sm lo (hu.trans length_bound) hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (ds d (hT hd)), ?_, e⟩
  intro d hd div
  have pos : 0 < M := by decide
  have dp := Nat.pos_of_dvd_of_pos (ds d (hT hd)).1 pos
  exact (Nat.not_le_of_gt (small d hd)) (Nat.le_of_dvd dp div)

private theorem prefix_cover  :
    Covers M.properDivisors 67000 := by
  intro z lo hi
  obtain ⟨T,hT,_,e⟩ := residue_small (k := 67000) (by decide) lo (by omega) (by omega)
  exact ⟨T,hT,e⟩

private theorem scaled_disjoint {A B : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (B.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 19*p + 38 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 33 ≤ p) (ha : 0 < a) (hh : a < 33) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 33 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem blocks {m p q r s t : ℕ} (hm : m.Prime) (ml : 33 ≤ m)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 33 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 43 ≤ t) (mu : m < 495) (su : s ≤ 84000) (tu : t ≤ 148000000) (pu : p < 860) (qu : q ≤ 1880) (ru : r ≤ 6700) :
    Covers (M*m*p*q*r*s*t).properDivisors (2*M*m*p*q*r*s*18+19) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := extend_prime prefix_cover hm (coprime_base hm (by omega)) (by omega)
  have lowm := Nat.mul_le_mul_left 67000 ml
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*m).Coprime w := fun w hw mw =>
    (coprime_base hw (by omega)).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul lowm hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 30 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 33 ≤ r)
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 33 ≤ s)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M*18+19 ≤ 67000*t := by change 2*76167*18+19 ≤ _; omega
  have low : 0 < m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*m*p*q*r*s*18+19 ≤ (2*M*18+19)*(m*p*q*r*s) := by nlinarith only [low]
    _ ≤ (67000*t)*(m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 67000*m*p*q*r*s*t := by ring

private theorem residue {m p k w a : ℕ}
    (hm : m.Prime) (hp : p.Prime) (ml : 33 ≤ m) (mp : m < p)
    (pu : p < 860) (dm : M*m ∣ a) (dp : M*p ∣ a) (ap : 0 < a)
    (ku : k ≤ 600000) (kl : 18 < k) (lo' : offset k ≤ w) (hi' : w < offset k+k) :
    ∃ T ⊆ a.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have sub : ∀ v : ℕ, v ∣ a → v.properDivisors ⊆ a.properDivisors := by
    intro v hv d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dv.trans hv,lt.trans_le (Nat.le_of_dvd ap hv)⟩
  by_cases short : k ≤ 39
  · obtain ⟨T,hT,avoid,e⟩ := shifted kl short lo' hi'
    exact ⟨T,hT.trans (sub _ ((dvd_mul_right ..).trans dm)),avoid,e⟩
  simp only [offset, if_neg short] at lo' hi'
  have lo : 19 ≤ w := lo'
  have hi : w ≤ k+18 := by omega
  by_cases hu : w+19 ≤ 67000
  · obtain ⟨T,hT,avoid,eq⟩ := residue_small (by omega) lo hi hu
    exact ⟨T,hT.trans (sub _ ((dvd_mul_right ..).trans dm)),avoid,eq⟩
  by_cases km : k ∣ M
  · have kM : k = M := by
      obtain ⟨a,ha⟩ := km
      have h : a < 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left k h
        unfold M at ha
        omega
      have : a = 1 := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · simp [h0,M] at ha
        omega
      simpa [this] using ha.symm
    subst k
    let A := M.properDivisors
    have cov : Covers A 67000 := prefix_cover
    have pc := coprime_base hm ml
    have dv : ∀ x ∈ A, x ∣ M := fun d h => (Nat.mem_properDivisors.mp h).1
    have full := cov.scale cov (by decide) hm.pos (by omega) (scaled_disjoint dv hm pc)
    have wu : w ≤ 76167+18 := hi
    obtain ⟨T,hT,e⟩ := full w lo (by omega)
    have proper : ∀ x ∈ A, ¬ M ∣ x := by
      intro x hx h
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hx
      exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dvd (by decide)) h)
    have properties : ∀ d ∈ T, d ∈ a.properDivisors ∧ ¬ M ∣ d := by
      intro d hd
      rcases mem_union.mp (hT hd) with h | h
      · exact ⟨sub _ ((dvd_mul_right ..).trans dm) h,proper _ h⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hx
      refine ⟨sub _ dm (Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd m,
        Nat.mul_lt_mul_of_pos_right lt hm.pos⟩),fun d => proper x hx (pc.dvd_of_dvd_mul_right d)⟩
    exact ⟨T,fun d hd => (properties d hd).1,fun d hd => (properties d hd).2,e⟩
  have choose : ∃ v : ℕ, v.Prime ∧ 33 ≤ v ∧ v < 860 ∧ M*v ∣ a ∧ ¬ k ∣ M*v := by
    by_cases dv : k ∣ M*m
    · refine ⟨p,hp,by omega,pu,dp,?_⟩
      intro h
      have both := Nat.dvd_gcd dv h
      rw [Nat.gcd_mul_left, ((Nat.coprime_primes hm hp).mpr mp.ne).gcd_eq_one,mul_one] at both
      exact km both
    exact ⟨m,hm,ml,by omega,dm,dv⟩
  obtain ⟨v,hv,vl,vu,va,no⟩ := choose
  have cov := extend_prime prefix_cover hv (coprime_base hv vl) (by omega)
  obtain ⟨T,hT,e⟩ := cov w lo (by omega)
  exact ⟨T,hT.trans (sub _ va),fun d h div => no (div.trans (Nat.mem_properDivisors.mp (hT h)).1),e⟩

private theorem lift_blocks {k a b z : ℕ}
    (res : ∀ w : ℕ, 18 < k → offset k ≤ w → w < offset k+k →
      ∃ T ⊆ a.properDivisors, (∀ v ∈ T, ¬ k ∣ v) ∧ ∑ v ∈ T, v = w)
    (kp : 0 < k) (ku : k ≤ 600000)
    (bl : 2000000000 ≤ b) (block : Covers a.properDivisors (b*18+19))
    (lo : 19 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b*18
  · exact (block.mono sub) z lo (by omega)
  have kl : 18 < k := by
    by_contra! h
    exact hsmall (hi.trans (Nat.mul_le_mul_left _ h))
  have gap : offset k ≤ z := by unfold offset; split <;> omega
  let w := offset k+(z-offset k)%k
  let y := (z-offset k)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le gap]
  have wu : w < offset k+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨T,hT,avoid,eT⟩ := res w kl (Nat.le_add_right ..) wu
  have yl : 19 ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 18 by omega)
    unfold offset at wu
    split at wu <;> omega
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

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d e f u v a : ℕ) := 3^d*7^e*13^f*31^u*m^v*p^a
private def core (m p d e f u v a : ℕ) := 3^(d+3)*7^(e+1)*13^(f+1)*31^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d e f u v a : ℕ) :=
  geom 3 (d+3)*geom 7 (e+1)*geom 13 (f+1)*geom 31 (u+1)*geom m (v+1)*geom p (a+1)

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
  decide (x ≤ q^3) || (List.range (min 6700 (3*n/(n-s))-q)).all fun i =>
    let r := i+(q+1)
    decide (¬ r ∣ x) || decide (x < r^3) || decide (¬ Nat.Coprime 223092870 r) ||
    decide (¬ r^2 ∣ x ∧ ¬ r+1 ∣ y)

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      clearTail q n s x ((n*x+z)/s)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 1880 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (¬ Nat.Coprime 223092870 q) || (List.range 6).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

private def certified (m p d e f u v a : ℕ) : Bool :=
  let s := sigma m p d e f u v a
  let n := 2*core m p d e f u v a
  decide (n ≤ s) || (decide (19 ≤ n.gcd s) || (decide (2 ∣ s) && [2,6,18].all (checkGap p n s)))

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

private def options : List ℕ := (List.range 495).filter fun m => decide (53 ≤ m ∧ Nat.Coprime 223092870 m)

private def seconds : List ℕ :=
  (List.range 860).filter (fun p => decide (33 ≤ p ∧ Nat.Coprime 223092870 p))

private def pref (d e f u : ℕ) := 3^(d+3)*7^(e+1)*13^(f+1)*31^(u+1)
private def sig (d e f u : ℕ) := geom 3 (d+3)*geom 7 (e+1)*geom 13 (f+1)*geom 31 (u+1)
private def miss (n s : ℕ) : Bool := let g := Nat.gcd (2*n) s; decide (¬ g ∣ 18 ∧ ¬ g ∣ 15)
private def checkRow (d e f u : ℕ) : Bool :=
  let b := pref d e f u
  let h := sig d e f u
  miss b h || options.all fun m =>
    decide (10^21 ≤ b*m^6) ||
    scan ((10^21-1)/(b*m^6)) m 6 fun _ v =>
      let n := b*m^(v+1)
      let s := h*geom m (v+1)
      miss n s || seconds.all fun p =>
        decide (¬ m < p ∨ 10^21 ≤ n*p^5) ||
        scan ((10^21-1)/(n*p^5)) p 6 fun _ a => certified m p d e f u v a

set_option maxRecDepth 8192 in
private theorem table : (scan 600000 31 7 fun c u =>
    scan c 13 7 fun c f => scan c 7 10 fun c e =>
      scan c 3 17 fun _ d => checkRow d e f u) = true := by
  decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 33 ≤ p) : Nat.Coprime 223092870 p := by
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
    (hl : 33 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 6700) (rat : Ratio r 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) : False := by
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
    (deq : s*geom q (j+1) < n*q^(j+1)) (pl : 33 ≤ p) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 1880) (ru : r ≤ 6700) (ju : j < 6)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 1880 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have test := List.all_eq_true.mp (row.resolve_left (not_not.mpr (wheel hq (by omega))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat rd rx rd'

private theorem gaps {m p d e f u v a x y z q r j : ℕ} (choice : m ∈ options) (ml : 33 ≤ m)
    (mp : m < p) (hp : p.Prime) (pl : 33 ≤ p) (pu : p < 860) (zp : 0 < z)
    (budget : factor m p d e f u v a * (M*m*p^5) < 10^21)
    (ku : factor m p d e f u v a ≤ 600000) (size : core m p d e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma m p d e f u v a < 2*core m p d e f u v a)
    (eq : sigma m p d e f u v a * geom q (j+1)*y = 2*(core m p d e f u v a * q^(j+1) * x)+z)
    (deq : sigma m p d e f u v a * geom q (j+1) < 2*(core m p d e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 1880) (ru : r ≤ 6700) (ju : j < 6)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) :
    z ∉ [2,5,6,15,18] := by
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have fac : 0 < factor m p d e f u v a := by unfold factor; positivity
  have du : d < 17 := by
    by_contra! h
    have dv : 3^17 ∣ factor m p d e f u v a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 10 := by
    by_contra! h
    have dv : 7^10 ∣ factor m p d e f u v a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 7 := by
    by_contra! h
    have dv : 13^7 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 13 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 7 := by
    by_contra! h
    have dv : 31^7 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have vu : v < 6 := by
    by_contra! h
    have dv : m^6 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left ml 6).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 6 := by
    by_contra! h
    have dv : p^6 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 6).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  intro hole
  have prop : ∀ i ∈ [2,5,6,15,18], (i ∣ 18 ∨ i ∣ 15) ∧ i < 19 ∧ (2 ∣ i → i ∈ [2,6,18]) := by decide
  obtain ⟨alt,small,ev⟩ := prop z hole
  have relevant : ∀ n s : ℕ, n ∣ core m p d e f u v a → s ∣ sigma m p d e f u v a → ¬ miss n s = true := by
    intro n s hn hs hm
    simp only [miss,decide_eq_true_eq] at hm
    have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right (2*n) s).trans hs) (geom q (j+1))) y
    rw [eq] at dv
    have add := (Nat.dvd_add_right ((Nat.gcd_dvd_left (2*n) s).trans
      (mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)))).mp dv
    exact alt.elim (fun h => hm.1 (add.trans h)) (fun h => hm.2 (add.trans h))
  have smallk : 3^d*7^e*13^f*31^u ≤ 600000 := by
    refine (Nat.le_of_dvd fac ?_).trans ku
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨t₁,h₁⟩ := scan_sound table (by decide) uu (by positivity) smallk
  obtain ⟨t₂,h₂⟩ := scan_sound t₁ (by decide) fu (by positivity) h₁
  obtain ⟨t₃,h₃⟩ := scan_sound t₂ (by decide) eu (by positivity) h₂
  obtain ⟨row,_⟩ := scan_sound t₃ (by decide) du Nat.one_pos (by simpa using h₃ : 1 * 3^d ≤ _)
  have bp : 0 < pref d e f u := by unfold pref; positivity
  have after : (pref d e f u*m^(v+1)*p^5)*p^a < 10^21 := by
    refine lt_of_eq_of_lt ?_ budget
    unfold pref factor M
    rw [pow_add 3 d 3,pow_succ 7,pow_succ 13,pow_succ 31,pow_succ m]
    ring
  have clean := (Nat.le_mul_of_pos_right _ (pow_pos kp a)).trans_lt after
  have early : pref d e f u*m^6*m^v < 10^21 := by
    rw [show pref d e f u*m^6*m^v = pref d e f u*m^(v+1)*m^5 by ring]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mp.le 5)).trans_lt clean
  have first := (Nat.le_mul_of_pos_right _ (pow_pos mp0 v)).trans_lt early
  simp only [checkRow,Bool.or_eq_true] at row
  have ma := row.resolve_left (relevant (pref d e f u) (sig d e f u)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
  have mr := List.all_eq_true.mp ma m choice
  simp only [Bool.or_eq_true,decide_eq_true_eq] at mr
  have limit : 1*m^v ≤ (10^21-1)/(pref d e f u*m^6) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < pref d e f u*m^6)).mpr
    rw [one_mul,mul_comm]; omega
  obtain ⟨mr,_⟩ := scan_sound (mr.resolve_left (not_le.mpr first)) mp0 vu Nat.one_pos limit
  simp only [Bool.or_eq_true] at mr
  have pa := mr.resolve_left (relevant (pref d e f u*m^(v+1)) (sig d e f u*geom m (v+1))
    (dvd_mul_right ..) (dvd_mul_right ..))
  have second : p ∈ seconds := List.mem_filter.mpr
    ⟨List.mem_range.mpr pu,decide_eq_true ⟨pl,wheel hp pl⟩⟩
  have pr := List.all_eq_true.mp pa p second
  simp only [Bool.or_eq_true,decide_eq_true_eq] at pr
  have pr := pr.resolve_left (fun h => h.elim (fun bad => bad mp) (not_le.mpr clean))
  have limit' : 1*p^a ≤ (10^21-1)/(pref d e f u*m^(v+1)*p^5) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < pref d e f u*m^(v+1)*p^5)).mpr
    rw [one_mul,mul_comm]; omega
  obtain ⟨cert,_⟩ := scan_sound pr kp au Nat.one_pos limit'
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le.mpr defic)
  have hn : 0 < 2 * core m p d e f u v a := by unfold core; positivity
  have hs : 0 < sigma m p d e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core m p d e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  rcases checks with cg | checks
  · have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_right (2*core m p d e f u v a) (sigma m p d e f u v a)) (geom q (j+1))) y
    rw [eq] at dv
    have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*core m p d e f u v a) (sigma m p d e f u v a)) (q^(j+1))) x)).mp dv
    exact small.not_ge (cg.trans (Nat.le_of_dvd zp add))
  have even : 2 ∣ z := by
    have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left checks.1 (geom q (j+1))) y
    rw [eq] at dv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) x)).mp dv
  exact checkGap_sound (List.all_eq_true.mp checks.2 z (ev even)) hs defic sz eq deq (by omega) pq qr hq hr qu ru ju
    rat ratq rd rx rd'

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {m p : ℕ} (hm : m.Prime) (ml : 33 ≤ m) (pp : p.Prime) (mp : m < p) (d e f u v a : ℕ) :
    ∑ x ∈ (core m p d e f u v a).divisors, x = sigma m p d e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*13^(f+1)*31^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*13^(f+1)*31^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*13^(f+1)) (31^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)) (13^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 31),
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


private theorem not_weird {m d e f u v a p q r s t j l b c : ℕ}
    (first : 53 ≤ m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have ml : 53 ≤ m := first
  have hl : 53 ≤ p := by omega
  have ql : 53 ≤ q := by omega
  have rl : 53 ≤ r := by omega
  have sl : 53 ≤ s := by omega
  have tl : 53 ≤ t := by omega
  let k := factor m p d e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 d 3, pow_succ 7, pow_succ 13, pow_succ 31, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have mu : m < 495 := by
    by_contra! bad
    have low := Nat.mul_le_mul_left M bad
    have low := Nat.mul_le_mul low (by omega : 495 ≤ p)
    have low := Nat.mul_le_mul low (by omega : 495 ≤ q)
    have low := Nat.mul_le_mul low (by omega : 495 ≤ r)
    have low := Nat.mul_le_mul low (by omega : 495 ≤ s)
    have low := Nat.mul_le_mul low (by omega : 495 ≤ t)
    exact absurd (low.trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)) (by decide)
  have choice : m ∈ options := List.mem_filter.mpr ⟨List.mem_range.mpr mu,decide_eq_true ⟨ml,wheel hm (by omega)⟩⟩
  have base := Nat.mul_le_mul_left M ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) ql) rl) sl
  have ku : k ≤ 600000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low tl)).trans_lt bound
    change 76167*53*53*53*53*53*53*k < 10^21 at this
    omega
  have tu : t ≤ 148000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 76167*53*53*53*53*53*t < 10^21 at this
    omega
  have qu : q ≤ 1880 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 1880 ≤ q)) (by omega : 1880 ≤ r))
      (by omega : 1880 ≤ s)) (by omega : 1880 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 6700 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) ql) (by omega : 6700 ≤ r))
      (by omega : 6700 ≤ s)) (by omega : 6700 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 84000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) ql) rl) (by omega : 84000 ≤ s))
      (by omega : 84000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*m*p^5 ≤ M*m*p*q*r*s*t := by
    rw [show M*m*p^5 = M*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d e f u v a).Coprime w := by
    intro w hv pv
    have C := ((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^3*7*13*31*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have bounded : p < 860 ∧ z+1 ∉ [2,5,6,15,18] := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core m p d e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core m p d e f u v a*q^(j+1)).Coprime x := by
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
    rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum hm (by omega) pp mp, geom_eq hq] at excess
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p d e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core m p d e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum hm (by omega) pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum hm (by omega) pp mp, geom_eq hq] at deq
    have dv : factor m p d e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p d e f u v a * (M*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 6 := by
      by_contra! h
      have d5 : q^6 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left ql 6).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    have pu : p < 860 := by
      by_contra! h
      have hi := (Nat.mul_le_mul base (Nat.pow_le_pow_left h 5)).trans_lt
        (p5.trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound))
      exact absurd hi (by decide)
    refine ⟨pu, ?_⟩
    refine gaps choice (by omega) mp pp (by omega) pu (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ru ju
      (ratio r le_rfl) (ratio q qr.le) rd rx ?_
    by_cases h : l = 0
    · right
      subst l
      have e : geom r (0+1) = r+1 := by simp [geom,add_comm]
      unfold y
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    left
    have h2 : 2 ≤ l+1 := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h2) _) _
  obtain ⟨pu,lo⟩ := bounded
  have hi : z+1 ≤ 2*M*m*p*q*r*s*k := by
    let pref := core m p d e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : pref*t^(c+1) = M*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dm : M*m ∣ M*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have dp : M*p ∣ M*m*p*q*r*s*t := by
    rw [mul_right_comm M m p]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have bl : 2000000000 ≤ 2*M*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks hm (by omega) mp pp hq hr hs ht (by omega) pq qr rs st (by omega) mu su tu pu qu ru
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 19 ≤ z+1
    · rw [nk]
      exact lift_blocks (fun w => residue hm pp (by omega) mp pu dm dp (by unfold M; positivity) ku)
        kp ku bl block large hi
    have small : ∀ i ∈ List.range 19, i ∉ [2,5,6,15,18] → (mask seed).testBit i = true := by
      decide +kernel
    have cert := small (z+1) (List.mem_range.mpr (by omega)) lo
    obtain ⟨T,hT,eT⟩ := witness (by decide : seed.Nodup) cert
    refine ⟨T, ?_, eT⟩
    intro u hu
    have ds : ∀ d ∈ seed.toFinset, d ∣ M ∧ d < M := by decide
    obtain ⟨dvd,lt⟩ := ds u (hT hu)
    have mn : M ∣ n := by rw [nk]; exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right ..) dm) _
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans mn,
      lt.trans_le (Nat.le_of_dvd (by unfold n core; positivity) mn)⟩
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem slot {fixed : Bool} {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,fixed) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

end OMA.UpperThirteenThirtyOne

open OMA.UpperThirteenThirtyOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  constructor
  · intro xs ys h _
    obtain ⟨hx,hy,len₆⟩ := h
    obtain ⟨d, _, rfl, h₃⟩ := slot hx
    obtain ⟨e, _, rfl, h₄⟩ := slot h₃
    obtain ⟨f, _, rfl, h₅⟩ := slot h₄
    obtain ⟨u, _, rfl, h₆⟩ := slot h₅
    obtain rfl := List.forall₂_nil_left_iff.mp h₆
    obtain ⟨⟨m,i⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
    simp only [List.foldr_cons] at hy
    obtain ⟨ml,_,hm,_,hmv,hy⟩ := hy
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmv.ne'
    obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
    obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
    obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc]
    exact not_weird (m := m) (d := d) (e := e+1) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
      (by omega) hm (by omega) hp hq hr hs ht (by omega) (by omega) (by omega) (by omega)
  · intro xs ys h _
    obtain ⟨hx,hy,len₅⟩ := h
    obtain ⟨d, _, rfl, h₃⟩ := slot hx
    obtain ⟨e, _, rfl, h₄⟩ := slot h₃
    obtain ⟨f, _, rfl, h₅⟩ := slot h₄
    obtain ⟨u, _, rfl, h₆⟩ := slot h₅
    obtain ⟨v, _, rfl, h₇⟩ := slot h₆
    obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
    obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
    obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain rfl := List.forall₂_nil_left_iff.mp h₇
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc]
    apply not_weird (d := d) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    all_goals first | assumption | decide | omega
