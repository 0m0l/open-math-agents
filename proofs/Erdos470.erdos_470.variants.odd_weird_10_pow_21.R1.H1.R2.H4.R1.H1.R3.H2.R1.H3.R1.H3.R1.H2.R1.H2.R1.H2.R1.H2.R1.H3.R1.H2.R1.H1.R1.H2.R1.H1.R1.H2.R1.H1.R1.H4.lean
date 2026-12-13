import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @para1lel

/-
Use the common base M = 3³*7²*19*29. For m = 61, 67 or 71, extend
its divisor-sum interval by m and five further primes p < q < r < s < t.
The possible positive even gaps below 19 are 2, 6, 14 and 18. Write C for
the full prefix through p, x for the remaining factor and y for its divisor
sum. Each gap z gives σ(C)*y = 2*C*x+z and a short progression for x.
It must be coprime to C, and the least remaining prime q has q⁴ ≤ x.
If q occurs once then q+1 divides y, otherwise q² divides x and q⁵ ≤ x.
-/

namespace OMA.Tail616771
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

private abbrev M : ℕ := 27*49*19*29
private def seed : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]

private theorem seed_cover : Covers seed.toFinset 116 := by
  have cert : (List.range 79).all (fun i => possible seed (i+19)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-19) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

set_option maxRecDepth 4096 in
private theorem residue {k w : ℕ} (kl : 29 < k) (lo : 19 ≤ w) (hi : w ≤ k+18)
    (hu : w+19 ≤ 639027) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  let L := [49, 57, 63, 87, 133, 147, 171, 189, 203, 261,
    399, 441, 513, 551, 609, 783, 931, 1197, 1323, 1421,
    1653, 1827, 2793, 3591, 3857, 4263, 4959, 5481, 8379, 11571,
    12789, 14877, 25137, 26999, 34713, 38367, 80997, 104139, 242991]
  have ds : ∀ d ∈ seed.toFinset ∪ L.toFinset, d ∣ M ∧ d < M := by
    simp only [mem_union, List.mem_toFinset, ← List.mem_append]
    decide +kernel
  have sm : ∀ d ∈ seed.toFinset, d < k := fun d h =>
    lt_of_le_of_lt ((by decide : ∀ u ∈ seed.toFinset, u ≤ 29) d h) kl
  obtain ⟨T,hT,small,e⟩ := extend_list (L := L) seed_cover (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sm lo (by rw [show 116 + L.sum = 639027 by decide +kernel]; exact hu) hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (ds d (hT hd)), ?_, e⟩
  intro d hd div
  have dp := Nat.pos_of_dvd_of_pos (ds d (hT hd)).1 (by decide : 0 < M)
  exact (Nat.not_le_of_gt (small d hd)) (Nat.le_of_dvd dp div)

private theorem prefix_cover : Covers M.properDivisors 639000 := by
  intro z lo hi
  obtain ⟨T,hT,_,e⟩ := residue (k := 639000) (by decide) lo (by omega) (by omega)
  exact ⟨T,hT,e⟩

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 53 ≤ p) (ha : 0 < a) (hh : a < 53) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 53 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem blocks {m p q r s t : ℕ} (hm : m.Prime) (ml : 61 ≤ m) (mu : m ≤ 71)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 63 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 67 ≤ t) (tu : t ≤ 3000000) (pu : p < 510) (qu : q ≤ 900) :
    Covers (M*m*p*q*r*s*t).properDivisors (2*M*m*p*q*r*s*29+19) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := extend_prime prefix_cover hm (coprime_base hm (by omega)) (by omega)
  have more : 639000*61 ≤ 639000*m := Nat.mul_le_mul_left _ ml
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*m).Coprime w := fun w hw mw =>
    (coprime_base hw (by omega)).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul more hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 53 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := l2.trans (Nat.le_mul_of_pos_right _ rl)
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := l3.trans (Nat.le_mul_of_pos_right _ sl)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M*29+19 ≤ 639000*t := by change 2*728973*29+19 ≤ _; omega
  have low : 0 < m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*m*p*q*r*s*29+19 ≤ (2*M*29+19)*(m*p*q*r*s) := by nlinarith only [low]
    _ ≤ (639000*t)*(m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 639000*m*p*q*r*s*t := by ring

private theorem lift_blocks {k a b z : ℕ} (kp : 0 < k) (ku : k ≤ 23000)
    (dv : M ∣ a) (ap : 0 < a) (bl : 1000000 ≤ b) (block : Covers a.properDivisors (b*29+19))
    (lo : 19 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b*29
  · exact (block.mono sub) z lo (by omega)
  have kl : 29 < k := by
    by_contra! h
    exact hsmall (hi.trans (Nat.mul_le_mul_left _ h))
  let w := 19+(z-19)%k
  let y := (z-19)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w ≤ k+18 := by unfold w; have := Nat.mod_lt (z-19) kp; omega
  obtain ⟨T,hT,avoid,eT⟩ := residue kl (by unfold w; omega) wu (by omega)
  have yl : 19 ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 18 by omega)
    omega
  have yh : y ≤ b := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block y yl (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact avoid _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dvd.trans dv,lt.trans_le (Nat.le_of_dvd ap dv)⟩)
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

private def factor (m p d e f u v a : ℕ) := 3^d*7^e*19^f*29^u*m^v*p^a
private def core (m p d e f u v a : ℕ) := 3^(d+3)*7^(e+2)*19^(f+1)*29^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d e f u v a : ℕ) :=
  geom 3 (d+3)*geom 7 (e+2)*geom 19 (f+1)*geom 29 (u+1)*geom m (v+1)*geom p (a+1)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def clearTail (p x y : ℕ) : Bool :=
  (List.range (900-(p+1))).all fun i =>
    let q := i+(p+1)
    decide (¬ q ∣ x) || decide (x < q^4) ||
      decide (¬ (q^2 ∣ x ∧ q^5 ≤ x) ∧ ¬ q+1 ∣ y)

/-- Multiply s*y = n*x+z by u with u*n ≡ gcd(n,s) modulo s.
    The size bound then leaves a short range for the quotient h. -/
private def reject (p n s z : ℕ) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) && (List.range ((g*L+w)/s+1)).all fun h =>
    let x := (h*s-w)/g
    decide (x = 0) || decide (¬ Nat.Coprime (n/2) x) || (decide (x < 900^4) && clearTail p x ((n*x+z)/s)))

private theorem reject_sound {p n s t y z q : ℕ} (cert : reject p n s z = true)
    (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (sz : n*t < 2*10^21)
    (he : s*y = n*t+z) (ql : p+1 ≤ q) (qc : Nat.Coprime (n/2) t) (qd : q ∣ t) (qu : q^4 ≤ t)
    (qd' : (q^2 ∣ t ∧ q^5 ≤ t) ∨ q+1 ∣ y) : False := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold reject at cert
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
  have ey : (n*t+z)/s = y := by rw [← he, Nat.mul_div_cancel_left _ hs]
  have hrow := List.all_eq_true.mp tab h (List.mem_range.mpr (Nat.lt_succ_of_le hlim))
  change (decide ((h*s-u*z%s)/g = 0) || decide (¬ Nat.Coprime (n/2) ((h*s-u*z%s)/g)) ||
    (decide ((h*s-u*z%s)/g < 900^4) &&
    clearTail p ((h*s-u*z%s)/g) ((n*((h*s-u*z%s)/g)+z)/s))) = true at hrow
  simp only [et, ey, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ht.ne', false_or] at hrow
  have hrow := hrow.resolve_left (not_not.mpr qc)
  have qb : q < 900 := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 4).trans qu)) hrow.1
  have hq := List.all_eq_true.mp hrow.2 (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel ql, Bool.or_eq_true, decide_eq_true_eq] at hq
  obtain ⟨h₁,h₂⟩ := hq.resolve_left (fun h => h.elim (fun hn => hn qd) (not_lt_of_ge qu))
  exact qd'.elim h₁ h₂

private def certified (m p d e f u v a : ℕ) : Bool :=
  let s := sigma m p d e f u v a
  let n := 2*core m p d e f u v a
  decide (n ≤ s) || (decide (2 ∣ s) && [2,6,14,18].all (reject p n s))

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

private def checkPrime (m p : ℕ) : Bool :=
  decide (¬ Nat.Coprime 223092870 p) ||
    scan ((10^21-1)/(M*m*p^5)) p 3 fun c a =>
    scan c m 3 fun c v =>
    scan c 29 4 fun c u =>
    scan c 19 4 fun c f =>
    scan c 7 6 fun c e =>
    scan c 3 10 fun _ d => certified m p d e f u v a

set_option maxRecDepth 4096 in
private theorem table : ([61,67,71].all fun m =>
    (List.range (510-(m+2))).all fun j => checkPrime m (j+(m+2))) = true := by
  decide +kernel

private theorem gaps {m p d e f u v a x y z q : ℕ} (picked : m ∈ [61,67,71])
    (ml : 61 ≤ m) (mp : m+2 ≤ p) (hp : p.Prime) (pl : 63 ≤ p) (pu : p < 510)
    (budget : factor m p d e f u v a * (M*m*p^5) < 10^21)
    (ku : factor m p d e f u v a ≤ 23000) (size : core m p d e f u v a * x < 10^21)
    (defic : sigma m p d e f u v a < 2*core m p d e f u v a)
    (eq : sigma m p d e f u v a * y = 2*(core m p d e f u v a * x)+z)
    (ql : p+1 ≤ q) (qc : Nat.Coprime (core m p d e f u v a) x) (qd : q ∣ x) (qu : q^4 ≤ x) (qd' : (q^2 ∣ x ∧ q^5 ≤ x) ∨ q+1 ∣ y) :
    2 ∣ z ∧ z ∉ [2,6,14,18] := by
  have mpos : 0 < m := by omega
  have kp : 0 < p := by omega
  have fac : 0 < factor m p d e f u v a := by unfold factor; positivity
  have du : d < 10 := by
    by_contra! h
    have dv : 3^10 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 6 := by
    by_contra! h
    have dv : 7^6 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 4 := by
    by_contra! h
    have dv : 19^4 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 4 := by
    by_contra! h
    have dv : 29^4 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 29 h) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have vu : v < 3 := by
    by_contra! h
    have dv : m^3 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left ml 3).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 3 := by
    by_contra! h
    have dv : p^3 ∣ factor m p d e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 3).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have tab := List.all_eq_true.mp (List.all_eq_true.mp table m picked) (p-(m+2))
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel mp] at tab
  have cop : Nat.Coprime 223092870 p := by
    change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    all_goals exact small_coprime hp (by omega) (by decide) (by decide)
  simp only [checkPrime, Bool.or_eq_true, decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (not_not.mpr cop)
  have rem : factor m p d e f u v a ≤ (10^21-1)/(M*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < M*m*p^5)).mpr
    omega
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mpos vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 (by decide) uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 (by decide) fu (by positivity) h3
  obtain ⟨t5,h5⟩ := scan_sound t4 (by decide) eu (by positivity) h4
  obtain ⟨cert,_⟩ := scan_sound t5 (by decide) du Nat.one_pos (by simpa using h5 : 1 * 3^d ≤ _)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le_of_gt defic)
  have hn : 0 < 2 * core m p d e f u v a := by unfold core; positivity
  have hs : 0 < sigma m p d e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  have hx : 0 < x := lt_of_lt_of_le (pow_pos (by omega : 0 < q) 4) qu
  rw [← mul_assoc] at eq
  have sz : 2*core m p d e f u v a*x < 2*10^21 := by rw [mul_assoc]; omega
  constructor
  · have dv := dvd_mul_of_dvd_left checks.1 y
    rw [eq] at dv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right ..) x)).mp dv
  intro hz
  exact reject_sound (List.all_eq_true.mp checks.2 z hz) hn hs hx sz eq ql
    (by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; exact qc) qd qu qd'

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {m p : ℕ} (hm : m.Prime) (ml : 61 ≤ m) (pp : p.Prime) (mp : m < p) (d e f u v a : ℕ) :
    ∑ x ∈ (core m p d e f u v a).divisors, x = sigma m p d e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+2)*19^(f+1)*29^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+2)*19^(f+1)*29^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+2)*19^(f+1)) (29^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+2)) (19^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)) (7^(e+2)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 19), geom_eq (by decide : Nat.Prime 29),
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
    (picked : m ∈ [61,67,71]) (hm : m.Prime) (ml : 61 ≤ m) (mu : m ≤ 71)
    (mp : m+2 ≤ p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (ql : 63 ≤ q) (tl : 67 ≤ t) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have hl : 63 ≤ p := by omega
  let k := factor m p d e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 d 3, pow_add 7 e 2, pow_succ 19, pow_succ 29, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have mlow := Nat.mul_le_mul_left M ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    mlow hl) ql) (by omega : 63 ≤ r)) (by omega : 63 ≤ s)
  have ku : k ≤ 23000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low (by omega : 63 ≤ t))).trans_lt bound
    change 44467353*63*63*63*63*63*k < 10^21 at this
    omega
  have tu : t ≤ 3000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 44467353*63*63*63*63*t < 10^21 at this
    omega
  have qu : q ≤ 900 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul mlow hl) (by omega : 900 ≤ q)) (by omega : 900 ≤ r))
      (by omega : 900 ≤ s)) (by omega : 900 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*m*p^5 ≤ M*m*p*q*r*s*t := by
    rw [show M*m*p^5 = M*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have pu : p < 510 := by
    by_contra! h
    have := ((Nat.mul_le_mul mlow (Nat.pow_le_pow_left h 5)).trans p5).trans_lt
      ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d e f u v a).Coprime w := by
    intro w hv pv
    have C := ((coprime_base hv (by omega)).mul_left
      ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^3*7^2*19*29*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have lo : 2 ∣ z+1 ∧ z+1 ∉ [2,6,14,18] := by
    let x := q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    have split : n = core m p d e f u v a*x := by unfold n x; simp only [mul_assoc]
    have cp : (core m p d e f u v a).Coprime x := by
      unfold x
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨fc q hq pq, fc r hr (by omega)⟩, fc s hs (by omega)⟩,fc t ht (by omega)⟩
    have dv : factor m p d e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    rw [split, cp.sum_divisors_mul,core_sum hm ml pp (by omega)] at excess
    have xp : 1 < x := by
      have qpow := one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j)
      exact qpow.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos rp _)).trans
        ((Nat.le_mul_of_pos_right _ (pow_pos sp _)).trans (Nat.le_mul_of_pos_right _ (pow_pos tp _))))
    have defic : sigma m p d e f u v a < 2*core m p d e f u v a := by
      rw [← core_sum hm ml pp (by omega)]
      have lt := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p d e f u v a) xp
      rw [split] at hd
      exact sigma_lt hd (dvd_mul_right ..) lt
    have qd : q ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self q (Nat.succ_ne_zero j)) _) _) _
    have qu4 : q^4 ≤ x := by
      rw [show q^4 = q*q*q*q by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.le_self_pow (Nat.succ_ne_zero _) q)
        (qr.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) r)))
        ((by omega : q ≤ s).trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : q ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p d e f u v a * (M*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    refine gaps picked ml mp pp hl pu budget (fk.trans ku) (split ▸ sz) defic excess pq
      cp qd qu4 ?_
    by_cases h : j = 0
    · right
      subst j
      have cqr := (Nat.coprime_primes hq hr).mpr qr.ne
      have cqs := (Nat.coprime_primes hq hs).mpr (show q ≠ s by omega)
      have cqt := (Nat.coprime_primes hq ht).mpr (show q ≠ t by omega)
      have sumq : ∑ d ∈ q.divisors, d = q+1 := by
        simpa [geom, add_comm] using geom_eq hq 1
      unfold x
      rw [pow_one, mul_assoc q, mul_assoc q,
        ((cqr.pow_right _).mul_right (cqs.pow_right _) |>.mul_right (cqt.pow_right _)).sum_divisors_mul,
        sumq]
      exact dvd_mul_right ..
    left
    have h2 : 2 ≤ j+1 := by omega
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow q h2) _) _) _, ?_⟩
    rw [show q^5 = q^2*q*q*q by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right qp h2)
      (qr.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) r)))
      ((by omega : q ≤ s).trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
      ((by omega : q ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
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
  have dm : M ∣ M*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _
  have bl : 1000000 ≤ 2*M*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks hm ml mu (by omega) pp hq hr hs ht hl pq qr rs st tl tu pu qu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 19 ≤ z+1
    · rw [nk]
      exact lift_blocks kp ku dm (by unfold M; positivity) bl block large hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at lo
    have small : z+1 = 4 ∨ z+1 = 8 ∨ z+1 = 10 ∨ z+1 = 12 ∨ z+1 = 16 := by omega
    have cert : possible seed (z+1) = true := by
      rcases small with h|h|h|h|h <;> rw [h] <;> decide
    obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) cert
    refine ⟨T, ?_, eT⟩
    intro u hu
    have ds : ∀ d ∈ seed.toFinset, d ∣ M ∧ d < M := by decide
    obtain ⟨dvd,lt⟩ := ds u (hT hu)
    have mn : M ∣ n := by rw [nk]; exact dvd_mul_of_dvd_left dm _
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

private theorem free_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,false) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private theorem closes {m : ℕ} (picked : m ∈ [61,67,71])
    (hm : m.Prime) (ml : 61 ≤ m) (mu : m ≤ 71)
    (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ Fits [(3,3,false),(7,2,false),(19,1,false),(29,1,false),(m,1,false)] xs)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) (m+2)) (hlen : ys.length = 5) :
    let n := ((xs ++ ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨p,i⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨d, _, rfl, h₃⟩ := free_slot hx
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨u, _, rfl, h₇⟩ := free_slot h₅
  obtain ⟨v, _, rfl, h₆⟩ := free_slot h₇
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain rfl := List.forall₂_nil_left_iff.mp h₆
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    picked hm ml mu mp hp hq hr hs ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end OMA.Tail616771

open OMA.Tail616771

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys hfit _
    exact closes (m := 61) (by decide) (by decide) (by decide) (by decide)
      xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (m := 67) (by decide) (by decide) (by decide) (by decide)
      xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (m := 71) (by decide) (by decide) (by decide) (by decide)
      xs ys hfit.1 hfit.2.1 hfit.2.2