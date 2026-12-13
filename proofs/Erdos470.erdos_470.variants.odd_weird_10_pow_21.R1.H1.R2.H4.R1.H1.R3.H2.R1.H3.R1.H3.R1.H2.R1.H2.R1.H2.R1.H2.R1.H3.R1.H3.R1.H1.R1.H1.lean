import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (47, 1, false)] 49 4 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, true), (19, 1, false), (23, 1, false), (31, 1, false)] 53 5 (10 ^ 21) ∧     closes [(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false)] 55 4 (10 ^ 21) ∧     closes [(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false)] 61 4 (10 ^ 21) ∧     closes [(3, 2, true), (7, 2, false), (19, 1, false), (23, 1, false), (31, 1, false)] 69 5 (10 ^ 21)) →   closes [(3, 2, true), (7, 1, false), (19, 1, false), (23, 1, false), (31, 1, false)] 33 5 (10 ^ 21)

/-
Take M = 3²·7·19·23 and m = 31. Proper divisors of M·m cover
all sums from 19 through 743000−19. Extend through p,q,r,s,t and use
a disjoint unscaled residue to account for higher powers. If the extra
factor k does not divide M·m, one of M·m·p and M·m·q is not divisible
by k. Otherwise k divides 7·19·23·31 and the shorter seed suffices.
For the missing cases p = 37, 61 or 67, the fully raised prefix A has
either even divisor sum or gcd(σ(A),2A) ≥ 19. In the latter case, the
positive excess already reaches the interval. The only positive even gaps in the proper-divisor sum interval
are 2, 6, 14 and 18. If a prime ℓ is the least of D remaining primes,
their product x (including powers) and divisor sum y satisfy
ℓ*y ≤ ℓ*x + D*y. This bounds ℓ once the preceding factors are fixed.

For each gap, apply a Bézout congruence to the prefix through p, then
adjoin q with its actual exponent and apply the congruence once more.
The remaining product must have a factor r satisfying the bound and
r³ ≤ x. When q ≥ 43 this product is coprime to 7·43. If r occurs once or
twice its corresponding geometric sum divides y. Otherwise r³ divides x.
-/

namespace OMA.Tail2337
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

private abbrev M : ℕ := 9*7*19*23
private def seed : List ℕ := [1, 3, 7, 9, 19, 21, 23, 57]

private theorem seed_cover : Covers seed.toFinset 140 := by
  have cert : (List.range 103).all (fun i => possible seed (i+19)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-19) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private def rest : List ℕ :=
  [31, 63, 69, 93, 133, 161, 171, 207, 217, 279,
    399, 437, 483, 589, 651, 713, 1197, 1311, 1449, 1767,
    1953, 2139, 3059, 3933, 4123, 4991, 5301, 6417, 9177, 12369,
    13547, 14973, 27531, 37107, 40641, 44919, 94829, 121923, 284487]

set_option maxRecDepth 4096 in
private theorem residue_small {m k w : ℕ} (choice : m = 31) (kl : 23 < k)
    (kc : Nat.Coprime 3 k) (lo : 19 ≤ w) (hi : w ≤ k+18) (hu : w+19 ≤ 743000) :
    ∃ T ⊆ (M*m).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have ds : ∀ d ∈ seed.toFinset ∪ rest.toFinset, d ∣ M*m ∧ d < M*m := by
    simp only [mem_union, List.mem_toFinset, ← List.mem_append]
    subst m; decide +kernel
  by_cases short : k ≤ 57
  · obtain ⟨T,hT,e⟩ := seed_cover w lo (by omega)
    have check : ∀ i ∈ List.range 58, 23 < i → Nat.Coprime 3 i →
        ∀ d ∈ seed.toFinset, ¬ i ∣ d := by decide +kernel
    exact ⟨T, fun d hd => Nat.mem_properDivisors.mpr (ds d (mem_union_left _ (hT hd))),
      fun d hd => check k (List.mem_range.mpr (by omega)) kl kc d (hT hd), e⟩
  have sm : ∀ d ∈ seed.toFinset, d < k := fun d h =>
    lt_of_le_of_lt ((by decide : ∀ u ∈ seed.toFinset, u ≤ 57) d h) (by omega)
  have length_bound : 743000 ≤ 140 + rest.sum := by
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
    Covers (M*m).properDivisors 743000 := by
  intro z lo hi
  obtain ⟨T,hT,_,e⟩ := residue_small (k := 743000) choice (by decide) (by decide) lo (by omega) (by omega)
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) (ha : 0 < a) (hh : a < 31) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem blocks {m p q r s t : ℕ} (hm : m.Prime) (choice : m = 31)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 37 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 53 ≤ t) (tu : t ≤ 383000000) (pu : p < 1040) (qu : q ≤ 2400) (ru : r ≤ 9200) :
    Covers (M*m*p*q*r*s*t).properDivisors (2*M*m*p*q*r*s*23+19) := by
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := prefix_cover choice
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*m).Coprime w := fun w hw mw =>
    (coprime_base hw (by omega)).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul_left 743000 hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 37 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 37 ≤ r)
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
  have big : 2*M*m*23+19 ≤ 743000*t := by change 2*27531*m*23+19 ≤ _; omega
  have low : 0 < p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*m*p*q*r*s*23+19 ≤ (2*M*m*23+19)*(p*q*r*s) := by nlinarith only [low]
    _ ≤ (743000*t)*(p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 743000*p*q*r*s*t := by ring

private theorem residue {m p q k w a : ℕ} (choice : m = 31) (hm : m.Prime)
    (pp : p.Prime) (hq : q.Prime) (hl : 37 ≤ p) (pq : p < q) (qu : q ≤ 2400)
    (dp : M*m*p ∣ a) (dq : M*m*q ∣ a) (ap : 0 < a) (kc : Nat.Coprime 3 k)
    (ku : k ≤ 7211000) (kl : 23 < k) (lo : 19 ≤ w) (hi : w ≤ k+18) :
    ∃ T ⊆ a.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have sub : ∀ v : ℕ, v ∣ a → v.properDivisors ⊆ a.properDivisors := by
    intro v hv d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dv.trans hv,lt.trans_le (Nat.le_of_dvd ap hv)⟩
  by_cases km : k ∣ M*m
  · have kd : k ∣ 94829 := by
      subst m
      exact (kc.symm.pow_right 2).dvd_of_dvd_mul_left (show k ∣ 3^2*94829 from km)
    have := Nat.le_of_dvd (by decide) kd
    obtain ⟨T,hT,avoid,eq⟩ := residue_small choice kl kc lo hi (by omega)
    exact ⟨T,hT.trans (sub _ ((dvd_mul_right ..).trans dp)),avoid,eq⟩
  have choose : ∃ v : ℕ, v.Prime ∧ 37 ≤ v ∧ v ≤ 2400 ∧ M*m*v ∣ a ∧ ¬ k ∣ M*m*v := by
    by_cases dv : k ∣ M*m*p
    · refine ⟨q,hq,by omega,qu,dq,?_⟩
      intro h
      have both := Nat.dvd_gcd dv h
      rw [Nat.gcd_mul_left, ((Nat.coprime_primes pp hq).mpr pq.ne).gcd_eq_one,mul_one] at both
      exact km both
    exact ⟨p,pp,hl,by omega,dp,dv⟩
  obtain ⟨v,hv,vl,vu,va,no⟩ := choose
  have cv := (coprime_base hv (by omega)).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))
  have cov := extend_prime (prefix_cover choice) hv cv (by omega)
  obtain ⟨T,hT,e⟩ := cov w lo (by omega)
  exact ⟨T,hT.trans (sub _ va),fun d h div => no (div.trans (Nat.mem_properDivisors.mp (hT h)).1),e⟩

private theorem lift_blocks {m p q k a b z : ℕ} (choice : m = 31) (hm : m.Prime)
    (pp : p.Prime) (hq : q.Prime) (hl : 37 ≤ p) (pq : p < q) (qu : q ≤ 2400)
    (dp : M*m*p ∣ a) (dq : M*m*q ∣ a)
    (kc : Nat.Coprime 3 k) (kp : 0 < k) (ku : k ≤ 7211000)
    (ap : 0 < a) (bl : 10000000 ≤ b) (block : Covers a.properDivisors (b*23+19))
    (lo : 19 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b*23
  · exact (block.mono sub) z lo (by omega)
  have kl : 23 < k := by
    by_contra! h
    exact hsmall (hi.trans (Nat.mul_le_mul_left _ h))
  let w := 19+(z-19)%k
  let y := (z-19)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w ≤ k+18 := by unfold w; have := Nat.mod_lt (z-19) kp; omega
  obtain ⟨T,hT,avoid,eT⟩ := residue choice hm pp hq hl pq qu dp dq ap kc ku kl (by unfold w; omega) wu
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

private def factor (m p e f u v a : ℕ) := 7^e*19^f*23^u*m^v*p^a
private def core (m p e f u v a : ℕ) := 3^(2)*7^(e+1)*19^(f+1)*23^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p e f u v a : ℕ) :=
  geom 3 (2)*geom 7 (e+1)*geom 19 (f+1)*geom 23 (u+1)*geom m (v+1)*geom p (a+1)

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
  decide (¬ Nat.Coprime (if 43 ≤ q then 7*43 else 7) x) || decide (x ≤ q^3) || (List.range (min 9200 (3*n/(n-s))-q)).all fun i =>
    let r := i+(q+1)
    decide (¬ r ∣ x) || decide (x < r^3) || decide (¬ Nat.Coprime 223092870 r) ||
    decide (¬ (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∧ ¬ r+1 ∣ y)

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      clearTail q n s x ((n*x+z)/s)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 2400 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (¬ Nat.Coprime 223092870 q) || (List.range 5).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

private def certified (m p e f u v a : ℕ) : Bool :=
  let s := sigma m p e f u v a
  let n := 2*core m p e f u v a
  decide (n ≤ s) || (decide (19 ≤ n.gcd s) || (decide (2 ∣ s) && [2,6,14,18].all (checkGap p n s)))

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
  decide (¬ m < p) || decide (¬ Nat.Coprime 223092870 p) ||
    scan (min 7211000 ((10^21-1)/(M*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c 23 6 fun c u =>
    scan c 19 6 fun c f =>
    scan c 7 9 fun _ e => certified m p e f u v a

set_option maxRecDepth 4096 in
private theorem table : ([37,61,67].all (checkPrime 31)) = true := by
  decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 31 ≤ p) : Nat.Coprime 223092870 p := by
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
    (hl : 31 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 9200) (rat : Ratio r 3 x y)
    (xc : Nat.Coprime (if 43 ≤ q then 7*43 else 7) x) (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ r+1 ∣ y) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  have ey : (n*x+z)/s = y := by rw [← he,Nat.mul_div_cancel_left _ hs]
  simp only [Nat.sub_add_cancel hp, et, ey, clearTail, Bool.or_eq_true, decide_eq_true_eq] at row
  have lim := le_min ru (rat.bound he de xp)
  have test := List.all_eq_true.mp (row.resolve_left (fun h => h.elim (fun nc => nc xc) (not_le.mpr xl))) (r-(q+1))
    (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel qr, Bool.or_eq_true, decide_eq_true_eq] at test
  obtain ⟨h₁,h₂⟩ := test.resolve_left (fun c => c.elim (fun h => h.elim
    (fun hd => hd rd) (not_lt_of_ge rx)) (fun h => h (wheel hr (by omega))))
  exact rd'.elim h₁ h₂

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (pl : 31 ≤ p) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 2400) (ru : r ≤ 9200) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (xc : Nat.Coprime (if 43 ≤ q then 7*43 else 7) x) (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ r+1 ∣ y) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 2400 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have test := List.all_eq_true.mp (row.resolve_left (not_not.mpr (wheel hq (by omega))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat xc rd rx rd'

private theorem gaps {m p e f u v a x y z q r j : ℕ} (choice : m = 31)
    (mp : m < p) (hp : p.Prime) (pl : 37 ≤ p) (pc : p ∈ [37,61,67]) (zp : 0 < z)
    (budget : factor m p e f u v a * (M*m*p^5) < 10^21)
    (ku : factor m p e f u v a ≤ 7211000) (size : core m p e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma m p e f u v a < 2*core m p e f u v a)
    (eq : sigma m p e f u v a * geom q (j+1)*y = 2*(core m p e f u v a * q^(j+1) * x)+z)
    (deq : sigma m p e f u v a * geom q (j+1) < 2*(core m p e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 2400) (ru : r ≤ 9200) (ju : j < 5)
    (rat : Ratio r 3 x y) (ratq : Ratio q 3 x y)
    (xc : Nat.Coprime (if 43 ≤ q then 7*43 else 7) x) (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ r^4 ≤ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ r+1 ∣ y) :
    19 ≤ z ∨ 2 ∣ z ∧ z ∉ [2,6,14,18] := by
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have fac : 0 < factor m p e f u v a := by unfold factor; positivity
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor m p e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 7 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : 19^6 ∣ factor m p e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 6 := by
    by_contra! h
    have dv : 23^6 ∣ factor m p e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have vu : v < 5 := by
    by_contra! h
    have dv : m^5 ∣ factor m p e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 31 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 5 := by
    by_contra! h
    have dv : p^5 ∣ factor m p e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have tab := List.all_eq_true.mp table p pc
  rw [← choice] at tab
  have cop := wheel hp (by omega)
  simp only [checkPrime, Bool.or_eq_true, decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (fun h => h.elim (fun h => h mp) (fun h => h cop))
  have rem : factor m p e f u v a ≤ (10^21-1)/(M*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < M*m*p^5)).mpr
    omega
  have rem := le_min ku rem
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mp0 vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 (by decide) uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 (by decide) fu (by positivity) h3
  obtain ⟨cert,_⟩ := scan_sound t4 (by decide) eu Nat.one_pos (by simpa using h4 : 1 * 7^e ≤ _)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le.mpr defic)
  have hn : 0 < 2 * core m p e f u v a := by unfold core; positivity
  have hs : 0 < sigma m p e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core m p e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  rcases checks with cg | checks
  · left
    have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_right (2*core m p e f u v a) (sigma m p e f u v a)) (geom q (j+1))) y
    rw [eq] at dv
    have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*core m p e f u v a) (sigma m p e f u v a)) (q^(j+1))) x)).mp dv
    exact cg.trans (Nat.le_of_dvd zp add)
  right
  constructor
  · have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left checks.1 (geom q (j+1))) y
    rw [eq] at dv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) x)).mp dv
  intro hz
  exact checkGap_sound (List.all_eq_true.mp checks.2 z hz) hs defic sz eq deq (by omega) pq qr hq hr qu ru ju
    rat ratq xc rd rx rd'

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {m p : ℕ} (hm : m.Prime) (ml : 31 ≤ m) (pp : p.Prime) (mp : m < p) (e f u v a : ℕ) :
    ∑ x ∈ (core m p e f u v a).divisors, x = sigma m p e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(2)*7^(e+1)*19^(f+1)*23^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(2)*7^(e+1)*19^(f+1)*23^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(2)*7^(e+1)*19^(f+1)) (23^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(2)*7^(e+1)) (19^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(2)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 19), geom_eq (by decide : Nat.Prime 23),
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

private theorem not_weird {m e f u v a p q r s t j l b c : ℕ}
    (choice : m = 31) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pc : p ∈ [37,61,67]) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have ml : 31 ≤ m := by omega
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have hl : 37 ≤ p := by simp at pc; omega
  have step : ∀ a ∈ [(38,41),(42,43),(44,47),(48,53)], ∀ i ∈ List.range 53,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(38,41),(42,43),(44,47),(48,53)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 53
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(38,41),(42,43),(44,47),(48,53)], a.2 ≤ 53) a ha) (by omega)
  have q41 : 41 ≤ q := advance (38,41) (by simp) q (by omega) hq
  have r43 : 43 ≤ r := advance (42,43) (by simp) r (by omega) hr
  have s47 : 47 ≤ s := advance (44,47) (by simp) s (by omega) hs
  have t53 : 53 ≤ t := advance (48,53) (by simp) t (by omega) ht
  let k := factor m p e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_succ 7, pow_succ 19, pow_succ 23, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have kc : Nat.Coprime 3 k := by
    unfold k factor
    simp only [Nat.coprime_mul_iff_right]
    repeat' apply And.intro
    all_goals apply Nat.Coprime.pow_right
    all_goals first | decide | exact small_coprime hm ml (by decide) (by decide)
                    | exact small_coprime pp (by omega) (by decide) (by decide)
                    | exact small_coprime hq (by omega) (by decide) (by decide)
                    | exact small_coprime hr (by omega) (by decide) (by decide)
                    | exact small_coprime hs (by omega) (by decide) (by decide)
                    | exact small_coprime ht (by omega) (by decide) (by decide)
  have base := Nat.mul_le_mul_left M ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) q41) r43) s47
  have ku : k ≤ 7211000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low t53)).trans_lt bound
    change 853461*37*41*43*47*53*k < 10^21 at this
    omega
  have tu : t ≤ 383000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 853461*37*41*43*47*t < 10^21 at this
    omega
  have qu : q ≤ 2400 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 2400 ≤ q)) (by omega : 2400 ≤ r))
      (by omega : 2400 ≤ s)) (by omega : 2400 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 9200 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q41) (by omega : 9200 ≤ r))
      (by omega : 9200 ≤ s)) (by omega : 9200 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*m*p^5 ≤ M*m*p*q*r*s*t := by
    rw [show M*m*p^5 = M*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have pu : p < 1040 := by simp at pc; omega
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p e f u v a).Coprime w := by
    intro w hv pv
    have C := ((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^2*7*19*23*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have lo : 19 ≤ z+1 ∨ 2 ∣ z+1 ∧ z+1 ∉ [2,6,14,18] := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core m p e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core m p e f u v a*q^(j+1)).Coprime x := by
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
    rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum hm ml pp mp, geom_eq hq] at excess
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core m p e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core m p e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum hm ml pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum hm ml pp mp, geom_eq hq] at deq
    have dv : factor m p e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor m p e f u v a * (M*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 5 := by
      by_contra! h
      have d5 : q^5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left q41 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    have xc : Nat.Coprime (if 43 ≤ q then 7*43 else 7) x := by
      have cp : ∀ w : ℕ, w.Prime → q < w → Nat.Coprime (if 43 ≤ q then 7*43 else 7) w := by
        intro w hw wl
        have c7 := small_coprime hw (by omega) (by decide : 0 < 7) (by decide)
        split
        · exact c7.mul_left ((Nat.coprime_primes (by decide : Nat.Prime 43) hw).mpr (by omega))
        exact c7
      unfold x
      rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      exact ⟨⟨(cp r hr (by omega)).pow_right _, (cp s hs (by omega)).pow_right _⟩,
        (cp t ht (by omega)).pow_right _⟩
    refine gaps choice mp pp hl pc (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ru ju
      (ratio r le_rfl) (ratio q qr.le) xc rd rx ?_
    by_cases h : l = 0
    · right
      subst l
      have e : geom r (0+1) = r+1 := by simp [geom,add_comm]
      unfold y
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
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
  have hi : z+1 ≤ 2*M*m*p*q*r*s*k := by
    let pref := core m p e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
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
  have dp : M*m*p ∣ M*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have dq : M*m*q ∣ M*m*p*q*r*s*t := by
    rw [mul_right_comm (M*m) p q]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have bl : 10000000 ≤ 2*M*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks hm choice mp pp hq hr hs ht hl pq qr rs st t53 tu pu qu ru
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 19 ≤ z+1
    · rw [nk]
      exact lift_blocks choice hm pp hq hl pq qu dp dq kc kp ku (by unfold M; positivity) bl block large hi
    have small : ∀ i ∈ List.range 19, 0 < i → 2 ∣ i → i ∉ [2,6,14,18] → possible seed i = true := by
      decide +kernel
    have lo := lo.resolve_left large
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

private theorem closes {m p jp : ℕ} (choice : m = 31)
    (hm : m.Prime) (pc : p ∈ [37,61,67]) (hp : p.Prime) (hi : 0 < jp)
    (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ Fits [(3,2,true),(7,1,false),(19,1,false),(23,1,false),(m,1,false)] xs)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) (p+2)) (hlen : ys.length = 4) :
    let n := ((xs ++ (p,jp)::ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨⟨w,d⟩,_,hf,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  have hw : 3 = w := hf.2.1
  have hd : 2 = d := hf.2.2.2 rfl
  subst w d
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
  have mp : m < p := by simp at pc; omega
  exact not_weird (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    choice hm mp hp hq hr hs ht pc (by omega) (by omega) (by omega) (by omega)

private theorem append_prime {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)} {p i : ℕ}
    (h : List.Forall₂ Fits L xs) (hp : p.Prime) (hi : 0 < i) :
    List.Forall₂ Fits (L ++ [(p,1,false)]) (xs ++ [(p,i)]) := by
  induction h with
  | nil => exact .cons ⟨hp,rfl,hi,by simp⟩ .nil
  | cons hf _ ih => exact .cons hf ih

/-- Either the 7-slot is exact or its minimum exponent can be raised to two. -/
private theorem seven {xs : List (ℕ × ℕ)}
    (hx : List.Forall₂ Fits [(3,2,true),(7,1,false),(19,1,false),(23,1,false),(31,1,false)] xs) :
    List.Forall₂ Fits [(3,2,true),(7,1,true),(19,1,false),(23,1,false),(31,1,false)] xs ∨
    List.Forall₂ Fits [(3,2,true),(7,2,false),(19,1,false),(23,1,false),(31,1,false)] xs := by
  obtain ⟨a,ys,h₃,h,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨p,j⟩,zs,h₇,hz,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have lo : 1 ≤ j := h₇.2.2.1
  by_cases hj : j = 1
  · exact Or.inl (.cons h₃ (.cons ⟨h₇.1,h₇.2.1,lo,fun _ => hj.symm⟩ hz))
  exact Or.inr (.cons h₃ (.cons ⟨h₇.1,h₇.2.1,(by omega : 2 ≤ j),by simp⟩ hz))

private theorem primes {p : ℕ} (hp : p.Prime) (pl : 33 ≤ p) :
    p ∈ [37,61,67] ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ 69 ≤ p := by
  by_cases pu : p < 69
  · have h : ∀ i ∈ List.range 69, Nat.Prime i → 33 ≤ i →
        i ∈ [37,61,67] ∨ i = 41 ∨ i = 43 ∨ i = 47 ∨ i = 53 ∨ i = 59 ∨ 69 ≤ i := by decide +kernel
    exact h p (List.mem_range.mpr pu) hp pl
  simp only [not_lt] at pu
  exact .inr (.inr (.inr (.inr (.inr (.inr pu)))))

end OMA.Tail2337

open OMA.Tail2337

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro hsplit xs ys fit proper n sz hw hd
  obtain ⟨h41,h43,h47,h7,h53,h59,h69⟩ := hsplit
  obtain ⟨hx,hy,len⟩ := fit
  obtain ⟨⟨p,i⟩,tail,rfl,len'⟩ := List.length_eq_succ_iff.mp len
  simp only [List.foldr_cons] at hy
  obtain ⟨pl,gt,hp,odd,hi,rest⟩ := hy
  have hx' : List.Forall₂ Fits [(3,2,true),(7,1,false),(19,1,false),(23,1,false),(31,1,false)] xs := hx
  have eq : xs ++ (p,i)::tail = (xs ++ [(p,i)]) ++ tail := by simp
  have moved := append_prime hx' hp hi
  rcases primes hp pl with pc | rfl | rfl | rfl | high
  · exact closes rfl (by decide : Nat.Prime 31) pc hp hi xs tail hx' rest len' sz hw hd
  · unfold n at sz hw hd
    rw [eq] at proper sz hw hd
    exact h41 _ _ ⟨moved,rest,len'⟩ proper sz hw hd
  · unfold n at sz hw hd
    rw [eq] at proper sz hw hd
    exact h43 _ _ ⟨moved,rest,len'⟩ proper sz hw hd
  · unfold n at sz hw hd
    rw [eq] at proper sz hw hd
    exact h47 _ _ ⟨moved,rest,len'⟩ proper sz hw hd
  rcases seven hx' with fixed | raised
  · exact h7 xs ((p,i)::tail) ⟨fixed,⟨by omega,gt,hp,odd,hi,rest⟩,len⟩ proper sz hw hd
  have moved' := append_prime raised hp hi
  rcases high with rfl | rfl | high
  · unfold n at sz hw hd
    rw [eq] at proper sz hw hd
    exact h53 _ _ ⟨moved',rest,len'⟩ proper sz hw hd
  · unfold n at sz hw hd
    rw [eq] at proper sz hw hd
    exact h59 _ _ ⟨moved',rest,len'⟩ proper sz hw hd
  exact h69 xs ((p,i)::tail) ⟨raised,⟨high,gt,hp,odd,hi,rest⟩,len⟩ proper sz hw hd

