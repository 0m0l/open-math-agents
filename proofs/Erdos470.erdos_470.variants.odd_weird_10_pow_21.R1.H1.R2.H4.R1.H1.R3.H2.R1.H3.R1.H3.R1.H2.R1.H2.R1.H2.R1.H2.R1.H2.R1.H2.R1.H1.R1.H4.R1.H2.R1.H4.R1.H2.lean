import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 3, false), (7, 1, true), (17, 2, true), (23, 1, false), (31, 1, false), (59, 1, false)] 61 4 (10 ^ 21)

/-
Write n = D·pqrst·k with D = 3³·7·17·23·31. The five
new primes start at 59, so the extra powers have product k ≤ 730000.
Seven small divisors of D cover [16,65] by subset sums. Extend this to
[16,2000000−16] using proper divisors of D, then through the five primes.
The resulting interval already suffices for k ≤ 23. Otherwise interpolate
between multiples of k using proper divisors of D smaller than k.

Deficiency gives the bound 2n/t for the excess. To rule out the small gaps
2,6,14, solve the divisor-sum congruence at the prefix ending in 59.
The least positive residue already exceeds the size bound.
-/

namespace OMA.PrefixAt59
open Finset

/-- All sums in the interval from 16 to `n - 16` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 16 ≤ z → z + 16 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 31 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 16 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 32 ≤ m) (hp : 0 < p) (hw : 16 * p + 32 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-16) * p) := by
  intro z lo hi
  by_cases hz : z + 16 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-16)/p) (m-16)
  have yl : 16 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 16 := min_le_right _ _
  have ylo : y * p ≤ z - 16 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 16 ≤ n := by
    unfold y
    rcases le_total ((z-16)/p) (m-16) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-16) hp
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
  | n, d :: L => decide (d + 31 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n k : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true)
    (small : ∀ d ∈ A, d < k) {z : ℕ} (lo : 16 ≤ z) (hi : z + 16 ≤ n + L.sum)
    (lim : z ≤ k+15) : ∃ T ⊆ A ∪ L.toFinset, (∀ d ∈ T, d < k) ∧ ∑ d ∈ T, d = z := by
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

private abbrev M : ℕ := 27*7*17*23
private def seed : List ℕ := [1, 3, 7, 9, 17, 21, 23]

private theorem seed_cover : Covers seed.toFinset 81 := by
  have cert : (List.range 50).all (fun i => possible seed (i+16)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-16) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private def rest : List ℕ :=
  [31, 69, 119, 217, 483, 837, 1581, 3213, 6417, 12121,
    24633, 33201, 36363, 44919, 73899, 84847, 99603, 109089, 134757, 254541,
    327267, 763623]

set_option maxRecDepth 4096 in
private theorem residue_small {m k w : ℕ} (choice : m = 31) (kl : 23 < k)
    (lo : 16 ≤ w) (hi : w ≤ k+15) (hu : w+16 ≤ 2000000) :
    ∃ T ⊆ (M*m).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have ds : ∀ d ∈ seed.toFinset ∪ rest.toFinset, d ∣ M*m ∧ d < M*m := by
    simp only [mem_union, List.mem_toFinset, ← List.mem_append]
    subst m; decide +kernel
  have sm : ∀ d ∈ seed.toFinset, d < k := fun d h =>
    lt_of_le_of_lt ((by decide : ∀ u ∈ seed.toFinset, u ≤ 23) d h) (by omega)
  have length_bound : 2000000 ≤ 81 + rest.sum := by
    subst m; decide +kernel
  obtain ⟨T,hT,small,e⟩ := extend_list (L := rest) seed_cover
    (by subst m; decide +kernel)
    (by subst m; decide +kernel)
    (by subst m; decide +kernel) sm lo (hu.trans length_bound) hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (ds d (hT hd)), ?_, e⟩
  intro d hd div
  have pos : 0 < M*m := by unfold M; omega
  have dp := Nat.pos_of_dvd_of_pos (ds d (hT hd)).1 pos
  exact (Nat.not_le_of_gt (small d hd)) (Nat.le_of_dvd dp div)

private theorem prefix_cover {m : ℕ} (choice : m = 31) :
    Covers (M*m).properDivisors 2000000 := by
  intro z lo hi
  obtain ⟨T,hT,_,e⟩ := residue_small (k := 2000000) choice (by decide) lo (by omega) (by omega)
  exact ⟨T,hT,e⟩

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 16*p + 32 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)
private theorem blocks {m p q r s t : ℕ} (hm : m.Prime) (choice : m = 31)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 47 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 67 ≤ t) (tu : t ≤ 84000000) (pu : p < 850) (qu : q ≤ 1750) (ru : r ≤ 6000) :
    Covers (M*m*p*q*r*s*t).properDivisors (2*M*m*p*q*r*s*23+16) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := prefix_cover choice
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*m).Coprime w := fun w hw mw =>
    (coprime_base hw (by omega)).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul_left 2000000 hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 41 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 41 ≤ r)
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
  have big : 2*M*m*23+16 ≤ 2000000*t := by change 2*73899*m*23+16 ≤ _; omega
  have low : 0 < p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*m*p*q*r*s*23+16 ≤ (2*M*m*23+16)*(p*q*r*s) := by nlinarith only [low]
    _ ≤ (2000000*t)*(p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 2000000*p*q*r*s*t := by ring

private theorem lift_blocks {m k a b z : ℕ} (choice : m = 31)
    (kp : 0 < k) (ku : k ≤ 730000)
    (dv : M*m ∣ a) (ap : 0 < a) (bl : 3000000 ≤ b) (block : Covers a.properDivisors (b*23+16))
    (lo : 16 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b*23
  · exact (block.mono sub) z lo (by omega)
  have kl : 23 < k := by
    by_contra! h
    exact hsmall (hi.trans (Nat.mul_le_mul_left _ h))
  let w := 16+(z-16)%k
  let y := (z-16)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w ≤ k+15 := by unfold w; have := Nat.mod_lt (z-16) kp; omega
  obtain ⟨T,hT,avoid,eT⟩ := residue_small choice kl (by unfold w; omega) wu (by omega)
  have yl : 16 ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 15 by omega)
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



private def factor (m p d e f u v a : ℕ) := 3^d*7^e*17^f*23^u*m^v*p^a
private def core (m p d e f u v a : ℕ) := 3^(d+3)*7^(e+1)*17^(f+1)*23^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d e f u v a : ℕ) :=
  geom 3 (d+3)*geom 7 (e+1)*geom 17 (f+1)*geom 23 (u+1)*geom m (v+1)*geom p (a+1)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    decide (g*((2*10^21-1)/n)+u*z%s < s))

private theorem rule_sound {n s t y z : ℕ}
    (cert : rule n s z = true) (hn : 0 < n) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) : False := by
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
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have pos : 0 < g*t+u*z%s := Nat.add_pos_left (Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht) _
  exact (not_lt_of_ge ((Nat.le_of_dvd pos dd).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _))) tab

private def admissible (d u v a : ℕ) : Bool :=
  let n := 2 * core 31 59 d 0 1 u v a
  let s := sigma 31 59 d 0 1 u v a
  decide (730000 < factor 31 59 d 0 1 u v a) ||
    (decide (2 ∣ s) && [2,6,14].all (rule n s))

private theorem table : ((List.range 10).all fun d => (List.range 4).all fun u =>
    (List.range 4).all fun v => (List.range 3).all (admissible d u v)) = true := by
  decide +kernel

private theorem gaps {d u v a x y z : ℕ}
    (ku : factor 31 59 d 0 1 u v a ≤ 730000)
    (xp : 0 < x) (size : core 31 59 d 0 1 u v a * x < 10^21)
    (eq : sigma 31 59 d 0 1 u v a * y = 2 * (core 31 59 d 0 1 u v a * x) + z) :
    2 ∣ z ∧ z ∉ [2,6,14] := by
  have cap : 3^d*17*23^u*31^v*59^a ≤ 730000 := by simpa only [factor,pow_zero,pow_one,mul_one] using ku
  have du : d < 10 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right 17 (Nat.pow_le_pow_right (by decide : 0 < 3) h))
      (by positivity : 0 < 23^u)) (by positivity : 0 < 31^v)) (by positivity : 0 < 59^a)
    exact absurd (this.trans cap) (by decide)
  have uu : u < 4 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right 17 (by positivity : 0 < 3^d))
      (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 31^v)) (by positivity : 0 < 59^a)
    exact absurd (this.trans cap) (by decide)
  have vu : v < 4 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right 17 (by positivity : 0 < 3^d))
      (by positivity : 0 < 23^u)) (Nat.pow_le_pow_right (by decide : 0 < 31) h)) (by positivity : 0 < 59^a)
    exact absurd (this.trans cap) (by decide)
  have au : a < 3 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right 17 (by positivity : 0 < 3^d))
      (by positivity : 0 < 23^u)) (by positivity : 0 < 31^v)) (Nat.pow_le_pow_right (by decide : 0 < 59) h)
    exact absurd (this.trans cap) (by decide)
  have t1 := List.all_eq_true.mp table d (List.mem_range.mpr du)
  have t2 := List.all_eq_true.mp t1 u (List.mem_range.mpr uu)
  have t3 := List.all_eq_true.mp t2 v (List.mem_range.mpr vu)
  have tab := List.all_eq_true.mp t3 a (List.mem_range.mpr au)
  simp only [admissible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  obtain ⟨even, cert⟩ := tab.resolve_left (not_lt_of_ge ku)
  rw [← mul_assoc 2] at eq
  constructor
  · have h := dvd_mul_of_dvd_left even y
    rw [eq] at h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right ..) x)).mp h
  intro hz
  exact rule_sound (List.all_eq_true.mp cert z hz) (by unfold core; positivity) xp
    (by rw [mul_assoc]; omega) eq

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {m p : ℕ} (hm : m.Prime) (ml : 29 ≤ m) (pp : p.Prime) (mp : m < p) (d e f u v a : ℕ) :
    ∑ x ∈ (core m p d e f u v a).divisors, x = sigma m p d e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*17^(f+1)*23^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*17^(f+1)*23^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*17^(f+1)) (23^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)) (17^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 17), geom_eq (by decide : Nat.Prime 23),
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
    (choice : m = 31) (ep : p = 59) (ee : e = 0) (ff : f = 1) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hl : 47 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have ml : 31 ≤ m := by omega
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(48,53),(54,59),(60,61),(62,67)], ∀ i ∈ List.range 67,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(48,53),(54,59),(60,61),(62,67)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 67
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(48,53),(54,59),(60,61),(62,67)], a.2 ≤ 67) a ha) (by omega)
  have q53 : 53 ≤ q := advance (48,53) (by simp) q (by omega) hq
  have r59 : 59 ≤ r := advance (54,59) (by simp) r (by omega) hr
  have s61 : 61 ≤ s := advance (60,61) (by simp) s (by omega) hs
  have t67 : 67 ≤ t := advance (62,67) (by simp) t (by omega) ht
  let k := factor m p d e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 d 3, pow_succ 7, pow_succ 17, pow_succ 23, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul_left M ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) q53) r59) s61
  have ku : k ≤ 730000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low t67)).trans_lt bound
    change 2290869*47*53*59*61*67*k < 10^21 at this
    omega
  have tu : t ≤ 84000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 2290869*47*53*59*61*t < 10^21 at this
    omega
  have qu : q ≤ 1750 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 1750 ≤ q)) (by omega : 1750 ≤ r))
      (by omega : 1750 ≤ s)) (by omega : 1750 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 6000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q53) (by omega : 6000 ≤ r))
      (by omega : 6000 ≤ s)) (by omega : 6000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have pu : p < 850 := by omega
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d e f u v a).Coprime w := by
    intro w hv pv
    have C := ((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^3*7*17*23*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have lo : 2 ∣ z+1 ∧ z+1 ∉ [2,6,14] := by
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
    have dv : factor m p d e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := (Nat.le_of_dvd kp dv).trans ku
    have sx : core m p d e f u v a*q^(j+1)*x < 10^21 := split ▸ sz
    rw [mul_assoc (core m p d e f u v a)] at sx
    rw [mul_assoc (sigma m p d e f u v a),mul_assoc (core m p d e f u v a)] at excess
    subst m p e f
    exact gaps fk (by unfold x; positivity) sx excess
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
  have bl : 3000000 ≤ 2*M*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks hm choice mp pp hq hr hs ht hl pq qr rs st t67 tu pu qu ru
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 16 ≤ z+1
    · rw [nk]
      exact lift_blocks choice kp ku dm (by unfold M; positivity) bl block large hi
    have small : ∀ i ∈ List.range 16, 0 < i → 2 ∣ i → i ∉ [2,6,14] → possible seed i = true := by
      decide +kernel
    have cert := small (z+1) (List.mem_range.mpr (by omega)) (Nat.succ_pos _) lo.1 lo.2
    obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) cert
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

private theorem free_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,false) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private theorem exact_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,true) :: L) xs) :
    ∃ ys, xs = (p,v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys,by rw [show p = q from hf.2.1,show v = i from hf.2.2.2 rfl],hr⟩

end OMA.PrefixAt59

open OMA.PrefixAt59

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro xs ys h _
  obtain ⟨hx, hy, hlen⟩ := h
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨d, _, rfl, h₃⟩ := free_slot (p := 3) (v := 3)
    (L := [(7,1,true),(17,2,true),(23,1,false),(31,1,false),(59,1,false)]) hx
  obtain ⟨_, rfl, h₄⟩ := exact_slot h₃
  obtain ⟨_, rfl, h₅⟩ := exact_slot h₄
  obtain ⟨u, _, rfl, h₇⟩ := free_slot h₅
  obtain ⟨v, _, rfl, h₆⟩ := free_slot h₇
  obtain ⟨a, _, rfl, hnil⟩ := free_slot h₆
  obtain rfl := List.forall₂_nil_left_iff.mp hnil
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (m := 31) (p := 59) (d := d) (e := 0) (f := 1) (u := u) (v := v) (a := a)
    (j := j) (l := l) (b := b) (c := c) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) hq hr hs ht (by decide) (by omega) (by omega) (by omega) (by omega)

