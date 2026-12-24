import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, false), (7, 1, false), (13, 1, false)] 15 7 (10 ^ 21) ∧     closes [(3, 2, false), (7, 1, false), (17, 1, false)] 19 7 (10 ^ 21) ∧     closes [(3, 2, false), (7, 1, false), (19, 1, false)] 21 7 (10 ^ 21) ∧     closes [(3, 2, false), (7, 1, false), (23, 1, false)] 25 7 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, false), (29, 1, false), (31, 1, false)] 33 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false)] 31 8 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (29, 1, false), (31, 1, false)] 33 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (29, 1, false), (37, 1, false)] 39 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (29, 1, false)] 43 7 (10 ^ 21)) →     ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 10 → 9 ∣ n → ¬ 4782969 ∣ n → ¬ 5 ∣ n →     7 ∣ n → ¬ 11 ∣ n → n.Pseudoperfect

/- Sort the ten prime factors and apply the supplied hypotheses at the
specified cutoffs. If the exponent of 3 is at least three the only
remaining pair after 3,7 is 29,41. With two factors of 3 the ratio bound
leaves the four pairs in {29,31} × {37,41}.

For each pair the proper-divisor subset sums form a long interval with
few small exceptions. Extend that interval through the six remaining
primes and scale by the extra powers. Any summands divisible by that
factor in the residue witness can be transferred to the scaled part.
The small gaps are excluded by two product congruences and a divisor
sum test on the least of the final three primes. -/

namespace OMA.OddSevenTenFactors
open Finset

private abbrev M (D : ℕ) := 9*7*D
private def first : List ℕ := [37,41]
private def second : List ℕ := [41,43,47,53,59,61,67,71,73,79,83]
private def third : List ℕ := [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
private def holes (D d : ℕ) : List ℕ :=
  if D = 29 then if d = 37 then [2,5,6,14,15,18,23,26,27,35,43,52,55,81,89]
    else [2,5,6,14,15,18,23,26,27,35,43,47,55,56,68]
  else if d = 37 then [2,5,6,14,15,18,23,26,27,36,86]
    else [2,5,6,14,15,18,23,26,27,36,46,77,86,90,99]


/-- Every sum from c through n−c has a witness. -/
def Covers (c : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, c ≤ z → z + c ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {c : ℕ} {A B : Finset ℕ} {n : ℕ} (h : Covers c A n) (ab : A ⊆ B) : Covers c B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {c : ℕ} {A : Finset ℕ} {n d : ℕ} (h : Covers c A n) (hd : d ∉ A)
    (gap : d + 2*c ≤ n) : Covers c (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {c : ℕ} {A B : Finset ℕ} {n m p : ℕ} (ha : Covers c A n) (hb : Covers c B m)
    (cp : 0 < c) (hm : 2*c ≤ m) (hp : 0 < p) (hw : c * p + 2*c ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers c (A ∪ B.image (· * p)) (n + (m-c) * p) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-c)/p) (m-c)
  have yl : c ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - c := min_le_right _ _
  have ylo : y * p ≤ z - c := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + c ≤ n := by
    unfold y
    rcases le_total ((z-c)/p) (m-c) with h | h
    · rw [min_eq_left h]
      have pl := Nat.le_mul_of_pos_left p cp
      have := Nat.lt_div_mul_add (a := z-c) hp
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
  | n, d :: L => decide (d + 200 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 100) :
    Covers c (A ∪ L.toFinset) (n+L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) (by have := ok.1; omega)
    have hdis : ∀ v ∈ L, v ∉ insert d A := by
      intro v hv h
      rcases mem_insert.mp h with rfl|h
      · exact hd hv
      exact dis v (List.mem_cons_of_mem _ hv) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def seed (D d : ℕ) : List ℕ := [1,3,7,9,21,D,d,63,3*D,3*d,7*D,7*d]
private def rest (D d : ℕ) : List ℕ :=
  [9*D,9*d,21*D,21*d,D*d,63*D,63*d,3*D*d,7*D*d,9*D*d,21*D*d]

set_option maxRecDepth 4096 in
private theorem seeds {D d : ℕ} (hD : D ∈ [29,31]) (hd : d ∈ first) :
    (seed D d).Nodup ∧ (∀ x ∈ seed D d, x ∣ (M D)*d ∧ x < (M D)*d) ∧
      (∀ i ∈ List.range 800, i ∉ holes D d → i + 100 ≤ 800 → (mask (seed D d)).testBit i = true) ∧
      (∀ z ∈ holes D d, z < 100) := by
  exact (by decide +kernel : ∀ D ∈ [29,31], ∀ d ∈ first, (seed D d).Nodup ∧ (∀ x ∈ seed D d, x ∣ (M D)*d ∧ x < (M D)*d) ∧
      (∀ i ∈ List.range 800, i ∉ holes D d → i + 100 ≤ 800 → (mask (seed D d)).testBit i = true) ∧
      (∀ z ∈ holes D d, z < 100)) D hD d hd

private theorem tiny {n D d z : ℕ} (hD : D ∈ [29,31]) (hd : d ∈ first) (dv : (M D)*d ∣ n) (np : 0 < n)
    (hu : z < 100) (miss : z ∉ holes D d) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨hn,ds,bits,_⟩ := seeds hD hd
  obtain ⟨T,hT,e⟩ := witness hn (bits z (List.mem_range.mpr (by omega)) miss (by omega))
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

private theorem start {D d : ℕ} (hD : D ∈ [29,31]) (hd : d ∈ first) : Covers (100) ((M D)*d).properDivisors 50000 := by
  obtain ⟨hn,ds,bits,exceptions⟩ := seeds hD hd
  have ha : Covers (100) (seed D d).toFinset 800 := by
    intro z lo hi
    exact witness hn (bits z (List.mem_range.mpr (by omega)) (fun h => lo.not_gt (exceptions _ h)) hi)
  have tab : ∀ D ∈ [29,31], ∀ d ∈ first, (rest D d).Nodup ∧ (∀ v ∈ rest D d, v ∉ (seed D d).toFinset ∧ v ∣ (M D)*d ∧ v < (M D)*d) ∧
      growth 800 (rest D d) = true ∧ 50000 ≤ 800 + (rest D d).sum := by decide +kernel
  obtain ⟨nod,dis,ok,lim⟩ := tab D hD d hd
  have cov := extend_list ha nod (fun v h => (dis v h).1) ok le_rfl
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans lim)
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact Nat.mem_properDivisors.mpr (ds v (List.mem_toFinset.mp h))
  exact Nat.mem_properDivisors.mpr (dis v (List.mem_toFinset.mp h)).2

private theorem scaled_disjoint {A B : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (B.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p c : ℕ} (h : Covers c a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (cp : 0 < c) (hsize : c*p + 2*c ≤ v) : Covers c (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h cp (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 37 ≤ p) (ha : 0 < a) (hh : a < 37) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p D : ℕ} (hD : D ≤ 31) (hp : p.Prime) (hl : 37 ≤ p) (pos : 0 < D) : (M D).Coprime p := by
  change Nat.Coprime (9*7*D) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by omega) (by omega)

private theorem lift_blocks {k a b z c : ℕ} (kp : 0 < k) (ku : k ≤ 936000) (cl : c ≤ 100)
    (bl : 10000000000 ≤ b) (block : Covers c a.properDivisors (b+c))
    (lo : c ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b
  · exact (block.mono sub) z lo (by omega)
  let w := c+(z-c)%k
  let y := (z-c)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w < c+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨V,hV,eV⟩ := block w (Nat.le_add_right ..) (by omega)
  have yl : c ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 100 by omega)
    omega
  let T := V.filter fun v => ¬ k ∣ v
  have sk : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  obtain ⟨u,hu⟩ := sk
  have sw : (∑ x ∈ T, x) + (y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x) + (∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul, mul_comm u k]; omega
  have yh : y+u ≤ b := Nat.le_of_mul_le_mul_right (by omega : (y+u)*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block (y+u) (by omega) (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hd).2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · exact (filter_subset _ _).trans (hV.trans sub)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image]
  · rw [← sum_mul,eU,sw]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e
private theorem blocks {D d m p q r s t : ℕ} (hD : D ∈ [29,31]) (hd : d ∈ first) (dd : d.Prime) (_dl : 37 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 41 ≤ m) (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 43 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (ql : 29 ≤ q) (rl : 31 ≤ r) (sl : 37 ≤ s)
    (mu : m < 88) (pu : p < 111) (qu : q ≤ 1710)
    (ru : r ≤ 5700) (su : s ≤ 59000) (tu : t ≤ 58000000) :
    Covers 100 ((M D)*d*m*p*q*r*s*t).properDivisors (2*(M D)*d*m*p*q*r*s+100) := by
  have DL := (by decide : ∀ i ∈ [29,31], 0 < i ∧ i ≤ 31) D hD
  have mpos := hm.pos
  have pl := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have dp := dd.pos
  have cp : 0 < (100:ℕ) := by decide
  have init : 100*m+2*100 ≤ 50000 := by omega
  have base := extend_prime (start hD hd) hm
    ((coprime_base DL.2 hm (by omega) DL.1).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) cp init
  have cop : ∀ w : ℕ, w.Prime → m < w → ((M D)*d*m).Coprime w := fun w hw mw =>
    ((coprime_base DL.2 hw (by omega) DL.1).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) cp (by omega)
  have l1 := Nat.mul_le_mul (Nat.mul_le_mul_left 50000 ml) hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) cp (by omega)
  have l2 := Nat.mul_le_mul l1 ql
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) cp (by omega)
  have l3 := Nat.mul_le_mul l2 rl
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) cp (by omega)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) cp (by
      have := Nat.mul_le_mul l3 sl
      omega)
  have up := (by decide : ∀ i ∈ first, i ≤ 73) d hd
  have big : 2*(M D)*d+100 ≤ 50000*t := by 
    have h := Nat.mul_le_mul DL.2 up
    unfold M
    simp only [mul_assoc]
    omega
  have low : 0 < m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*(M D)*d*m*p*q*r*s+100 ≤ (2*(M D)*d+100)*(m*p*q*r*s) := by
      rw [add_mul]; have := Nat.le_mul_of_pos_right (100) low; simp only [mul_assoc] at *; omega
    _ ≤ (50000*t)*(m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 50000*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (D m p d h e f u v a : ℕ) := 3^h*7^e*D^f*d^u*m^v*p^a
private def core (D m p d h e f u v a : ℕ) := 3^(h+2)*7^(e+1)*D^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (D m p d h e f u v a : ℕ) :=
  geom 3 (h+2)*geom 7 (e+1)*geom D (f+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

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
  decide (x ≤ q^3) || (List.range (min 5700 (3*n/(n-s))-q)).all fun i =>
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
    (List.range (min 1710 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (2*10^21 ≤ n*q^4) || decide (¬ Nat.Coprime 223092870 q) || (List.range 6).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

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

private def certified (D m p d h e f u v a : ℕ) : Bool :=
  let s := sigma D m p d h e f u v a
  let n := 2*core D m p d h e f u v a
  decide (n ≤ s) || decide (4*n/(n-s) < p) || decide (100 ≤ n.gcd s) ||
      (holes D d).all (checkGap p n s)

private def checkPrime (D d m p : ℕ) : Bool :=
  decide (¬ m < p) || decide (7511*m*p ≤ 8064*(m-1)*(p-5)) ||
    scan (min 936000 ((10^21-1)/((M D)*d*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c d 5 fun c u =>
    scan c D 6 fun c f =>
    scan c 7 9 fun c e =>
    scan c 3 13 fun _ h => certified D m p d h e f u v a

set_option maxRecDepth 4096 in
private theorem table : ([29,31].all fun D => first.all fun d => second.all fun m =>
    decide (¬ d < m) || third.all (checkPrime D d m)) = true := by
  decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : Nat.Coprime 223092870 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := Nat.le_of_dvd (by decide) d
    omega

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
    (hl : 29 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 5700) (rat : Ratio r 3 x y)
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
    (deq : s*geom q (j+1) < n*q^(j+1)) (ql : 29 ≤ q) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 1710) (ru : r ≤ 5700) (ju : j < 6) (rat : Ratio r 3 x y)
    (rd : r ∣ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y)
    (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 1710 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have cap : n*q^4 < 2*10^21 := by
    rw [pow_succ',← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.le_self_pow (Nat.succ_ne_zero j) q))
      ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have test := List.all_eq_true.mp (row.resolve_left (fun h => h.elim (not_le.mpr cap) (not_not.mpr (wheel hq (by omega)))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat rd rx rd'

private theorem mul_bound {d b y x a c v u : ℕ} (h : d*y ≤ b*x) (h' : a*v ≤ c*u) :
    d*a*(y*v) ≤ b*c*(x*u) := by
  rw [mul_mul_mul_comm d a y v, mul_mul_mul_comm b c x u]
  exact Nat.mul_le_mul h h'
private theorem restrict_first {D m p d H e f u v a q j x y z : ℕ} (Dl : 29 ≤ D) (dl : 37 ≤ d) (_dm : d < m)
    (ml : 41 ≤ m) (mp : m < p) (pq : p < q) (xp : 0 < x) (zp : 0 < z)
    (eq : sigma D m p d H e f u v a * geom q (j+1)*y = 2*(core D m p d H e f u v a * q^(j+1) * x)+z)
    (rat : ∀ i ≤ p, Ratio i 3 x y) : m < 88 ∧ p < 111 ∧ 7511*m*p > 8064*(m-1)*(p-5) := by
  have h3 : 2*geom 3 (H+2) ≤ 3*3^(H+2) := by
    have := (ratio_one (le_refl 3) (H+2)).2; omega
  have h7 : 6*geom 7 (e+1) ≤ 7*7^(e+1) := by
    have := (ratio_one (le_refl 7) (e+1)).2; omega
  have hD : 28*geom D (f+1) ≤ 29*D^(f+1) := by
    have := (ratio_one Dl (f+1)).2; omega
  have hd : 36*geom d (u+1) ≤ 37*d^(u+1) := by
    have := (ratio_one dl (u+1)).2; omega
  have hm : 40*geom m (v+1) ≤ 41*m^(v+1) := by
    have := (ratio_one ml (v+1)).2; omega
  have pre : 4032*(geom 3 (H+2)*geom 7 (e+1)*geom D (f+1)*geom d (u+1)) ≤
      7511*(3^(H+2)*7^(e+1)*D^(f+1)*d^(u+1)) := by
    have hh := mul_bound (mul_bound (mul_bound h3 h7) hD) hd
    omega
  have pos : 0 < 3^(H+2)*7^(e+1)*D^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x := by
    have Dp : 0 < D := by omega
    have dp : 0 < d := by omega
    have mp' : 0 < m := by omega
    have pp : 0 < p := by omega
    have qp : 0 < q := by omega
    positivity
  unfold sigma core at eq
  simp only [mul_assoc] at pos eq
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    have tail := (((ratio_one hc (v+1)).mul (ratio_one (by omega : 88 ≤ p) (a+1))).mul
      (ratio_one (by omega : 88 ≤ q) (j+1))).mul (rat 88 (by omega))
    have post : 82*(geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        88*(m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound pre post
    simp only [mul_assoc] at bad
    omega
  · by_contra! hc
    have tail := ((ratio_one hc (a+1)).mul (ratio_one (by omega : 111 ≤ q) (j+1))).mul (rat 111 hc)
    have post : 106*(geom p (a+1)*geom q (j+1)*y) ≤
        111*(p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound pre hm) post
    simp only [mul_assoc] at bad
    omega
  · have hm' : (m-1)*geom m (v+1) ≤ m*m^(v+1) := by
      rw [Nat.sub_mul,one_mul]; exact Nat.sub_le_iff_le_add.mpr (by have := (ratio_one (le_refl m) (v+1)).2; omega)
    have post : (p-5)*(geom p (a+1)*geom q (j+1)*y) ≤ p*(p^(a+1)*q^(j+1)*x) := by
      have h := (((ratio_one (le_refl p) (a+1)).mul (ratio_one pq.le (j+1))).mul (rat p le_rfl)).2
      rw [Nat.sub_mul]; exact Nat.sub_le_iff_le_add.mpr (by omega)
    have bound := mul_bound (mul_bound pre hm') post
    let A := 4032*(m-1)*(p-5)
    have ap : 0 < A := by
      unfold A
      have : 0 < d - 1 := by omega
      have : 0 < m - 1 := by omega
      have : 0 < p - 5 := by omega
      positivity
    change A * _ ≤ 7511*m*p * _ at bound
    simp only [mul_assoc] at bound
    rw [eq] at bound
    have raw : 2*A < 7511*m*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := 3^(H+2)*(7^(e+1)*(D^(f+1)*(d^(u+1)*(m^(v+1)*(p^(a+1)*(q^(j+1)*x)))))))
      rw [mul_comm 2 A, mul_assoc A]
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right zp) ap) ?_
      simpa only [mul_assoc] using bound
    unfold A at raw
    simp only [←mul_assoc] at raw
    exact raw

private theorem gaps {D m p d H e f u v a x y z q r j : ℕ} (hD : D ∈ [29,31]) (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 37 ≤ d) (dm : d < m) (guard : 7511*m*p > 8064*(m-1)*(p-5)) (ml : 41 ≤ m)
    (mp : m < p) (pl : 43 ≤ p) (zp : 0 < z)
    (budget : factor D m p d H e f u v a * ((M D)*d*m*p^5) < 10^21)
    (ku : factor D m p d H e f u v a ≤ 936000) (size : core D m p d H e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma D m p d H e f u v a < 2*core D m p d H e f u v a)
    (eq : sigma D m p d H e f u v a * geom q (j+1)*y = 2*(core D m p d H e f u v a * q^(j+1) * x)+z)
    (deq : sigma D m p d H e f u v a * geom q (j+1) < 2*(core D m p d H e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 1710) (ru : r ≤ 5700) (ju : j < 6) (rat : Ratio r 3 x y)
    (rd : r ∣ x) (rd' : r^2 ∣ x ∨ r+1 ∣ y) (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) :
    z ∉ holes D d := by
  intro missing
  have Dl := (by decide : ∀ i ∈ [29,31], 29 ≤ i) D hD
  have Dp : 0 < D := by omega
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor D m p d H e f u v a := by unfold factor; positivity
  have hu : H < 13 := by
    by_contra! h
    have dv : 3^13 ∣ factor D m p d H e f u v a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor D m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : D^6 ∣ factor D m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow D h) _) _) _) _)
    exact absurd ((Nat.pow_le_pow_left Dl 6).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have uu : u < 5 := by
    by_contra! h
    have dv : d^5 ∣ factor D m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left dl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 5 := by
    by_contra! h
    have dv : m^5 ∣ factor D m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 41 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 5 := by
    by_contra! h
    have dv : p^5 ∣ factor D m p d H e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table D hD) d hd) m hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at row
  have tab := List.all_eq_true.mp (row.resolve_left (not_not.mpr dm)) p hp
  simp only [checkPrime,Bool.or_eq_true,decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (fun H => H.elim (not_not.mpr mp) (not_le.mpr guard))
  have rem : factor D m p d H e f u v a ≤ (10^21-1)/((M D)*d*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < (M D)*d*m*p^5)).mpr
    omega
  have rem := le_min ku rem
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mp0 vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 dp uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 Dp fu (by positivity) h3
  obtain ⟨t5,h5⟩ := scan_sound t4 (by decide) eu (by positivity) h4
  obtain ⟨cert,_⟩ := scan_sound t5 (by decide) hu Nat.one_pos (by simpa using h5 : 1 * 3^H ≤ _)
  simp only [certified, Bool.or_eq_true, decide_eq_true_eq] at cert
  have hs : 0 < sigma D m p d H e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core D m p d H e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  have small := (seeds hD hd).2.2.2 z missing
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_right (2*core D m p d H e f u v a) (sigma D m p d H e f u v a)) (geom q (j+1))) y
  rw [eq] at dv
  have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_left (2*core D m p d H e f u v a) (sigma D m p d H e f u v a)) (q^(j+1))) x)).mp dv
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have lim := full.bound (n := 2*core D m p d H e f u v a) (z := z+0) (by
    rw [Nat.add_zero,← mul_assoc,← mul_assoc (2*core D m p d H e f u v a)]; exact eq)
    defic (Nat.mul_pos (pow_pos hq.pos _) ((pow_pos hr.pos 3).trans_le rx))
  have rows := cert.resolve_left (fun h => h.elim (fun h => h.elim (not_le.mpr defic)
    (not_lt.mpr (pq.le.trans lim))) (not_le.mpr ((Nat.le_of_dvd zp add).trans_lt small)))
  exact checkGap_sound (List.all_eq_true.mp rows z missing) hs defic sz eq deq (by omega) pq qr hq hr qu ru ju rat rd rd' ratq rx

private theorem scale_geometric {p w : ℕ} (h : w ≤ p) (i : ℕ) : (w-1)*geom p i ≤ w*p^i := by
  rw [Nat.sub_mul,one_mul]; exact Nat.sub_le_iff_le_add.mpr (by have := (ratio_one h i).2; omega)

private theorem pair {D m p d H e f u v a q j r l s b t c : ℕ} (hD : Nat.Prime D) (Dl : 29 ≤ D)
    (Dd : D < d) (dmin : 37 ≤ d) (dd : Nat.Prime d) (dm : d < m) (hm : Nat.Prime m)
    (mp : m < p) (pp : Nat.Prime p) (pq : p < q) (hq : Nat.Prime q) (qr : q < r)
    (hr : Nat.Prime r) (rs : r < s) (hs : Nat.Prime s) (st : s < t) (ht : Nat.Prime t)
    (rem : 0 < H → D = 29 ∧ d = 41)
    (eq : 2*(core D m p d H e f u v a * q^(j+1)*(r^(l+1)*s^(b+1)*t^(c+1))) <
      sigma D m p d H e f u v a * geom q (j+1)*(geom r (l+1)*geom s (b+1)*geom t (c+1))) :
    D ∈ [29,31] ∧ d ∈ first := by
  by_cases hp : 0 < H
  · obtain ⟨rfl,rfl⟩ := rem hp; decide
  have hH : H = 0 := by omega
  have hs₁ : D < 37 := by
    by_contra! large
    subst H
    have step : ∀ a ∈ [(30,31),(32,37),(38,41),(42,43),(44,47),(48,53),(54,59),(60,61),(62,67),(68,71)], ∀ i ∈ List.range 71,
        a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
    have advance : ∀ a ∈ [(30,31),(32,37),(38,41),(42,43),(44,47),(48,53),(54,59),(60,61),(62,67),(68,71)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
      intro a ha i h hp
      by_cases lt : i < 71
      · exact step a ha i (List.mem_range.mpr lt) h hp
      exact le_trans ((by decide : ∀ a ∈ [(30,31),(32,37),(38,41),(42,43),(44,47),(48,53),(54,59),(60,61),(62,67),(68,71)], a.2 ≤ 71) a ha) (by omega)
    have l0 : 37 ≤ D := by omega
    have l1 : 41 ≤ d := advance (38,41) (by simp) d (by omega) dd
    have l2 : 43 ≤ m := advance (42,43) (by simp) m (by omega) hm
    have l3 : 47 ≤ p := advance (44,47) (by simp) p (by omega) pp
    have l4 : 53 ≤ q := advance (48,53) (by simp) q (by omega) hq
    have l5 : 59 ≤ r := advance (54,59) (by simp) r (by omega) hr
    have l6 : 61 ≤ s := advance (60,61) (by simp) s (by omega) hs
    have l7 : 67 ≤ t := advance (62,67) (by simp) t (by omega) ht
    have h3 : 9 * geom 3 (0+2) ≤ 13 * 3^(0+2) := by decide
    have h7 : 6 * geom 7 (e+1) ≤ 7 * 7^(e+1) := by
      have := (ratio_one (le_refl 7) (e+1)).2; omega
    have bound := mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound h3 h7) (scale_geometric l0 (f+1))) (scale_geometric l1 (u+1))) (scale_geometric l2 (v+1))) (scale_geometric l3 (a+1))) (scale_geometric l4 (j+1))) (scale_geometric l5 (l+1))) (scale_geometric l6 (b+1))) (scale_geometric l7 (c+1))
    unfold sigma core at eq
    simp only [mul_assoc] at bound eq
    have pos : 0 < 3^(0+2)*(7^(e+1)*(D^(f+1)*(d^(u+1)*(m^(v+1)*(p^(a+1)*(q^(j+1)*(r^(l+1)*(s^(b+1)*t^(c+1))))))))) := by
      have := hD.pos; have := dd.pos; have := hm.pos; have := pp.pos; have := hq.pos
      have := hr.pos; have := hs.pos; have := ht.pos; positivity
    omega
  have hs₂ : d < 43 := by
    by_contra! large
    subst H
    have step : ∀ a ∈ [(30,31),(32,37),(38,41),(42,43),(44,47),(48,53),(54,59),(60,61),(62,67),(68,71)], ∀ i ∈ List.range 71,
        a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
    have advance : ∀ a ∈ [(30,31),(32,37),(38,41),(42,43),(44,47),(48,53),(54,59),(60,61),(62,67),(68,71)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
      intro a ha i h hp
      by_cases lt : i < 71
      · exact step a ha i (List.mem_range.mpr lt) h hp
      exact le_trans ((by decide : ∀ a ∈ [(30,31),(32,37),(38,41),(42,43),(44,47),(48,53),(54,59),(60,61),(62,67),(68,71)], a.2 ≤ 71) a ha) (by omega)
    have l0 : 29 ≤ D := by omega
    have l1 : 43 ≤ d := by omega
    have l2 : 47 ≤ m := advance (44,47) (by simp) m (by omega) hm
    have l3 : 53 ≤ p := advance (48,53) (by simp) p (by omega) pp
    have l4 : 59 ≤ q := advance (54,59) (by simp) q (by omega) hq
    have l5 : 61 ≤ r := advance (60,61) (by simp) r (by omega) hr
    have l6 : 67 ≤ s := advance (62,67) (by simp) s (by omega) hs
    have l7 : 71 ≤ t := advance (68,71) (by simp) t (by omega) ht
    have h3 : 9 * geom 3 (0+2) ≤ 13 * 3^(0+2) := by decide
    have h7 : 6 * geom 7 (e+1) ≤ 7 * 7^(e+1) := by
      have := (ratio_one (le_refl 7) (e+1)).2; omega
    have bound := mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound (mul_bound h3 h7) (scale_geometric l0 (f+1))) (scale_geometric l1 (u+1))) (scale_geometric l2 (v+1))) (scale_geometric l3 (a+1))) (scale_geometric l4 (j+1))) (scale_geometric l5 (l+1))) (scale_geometric l6 (b+1))) (scale_geometric l7 (c+1))
    unfold sigma core at eq
    simp only [mul_assoc] at bound eq
    have pos : 0 < 3^(0+2)*(7^(e+1)*(D^(f+1)*(d^(u+1)*(m^(v+1)*(p^(a+1)*(q^(j+1)*(r^(l+1)*(s^(b+1)*t^(c+1))))))))) := by
      have := hD.pos; have := dd.pos; have := hm.pos; have := pp.pos; have := hq.pos
      have := hr.pos; have := hs.pos; have := ht.pos; positivity
    omega
  constructor
  · exact (by decide +kernel : ∀ i ∈ List.range 37, 29 ≤ i → Nat.Prime i → i ∈ [29,31]) D (List.mem_range.mpr hs₁) Dl hD
  exact (by decide +kernel : ∀ i ∈ List.range 43, 37 ≤ i → Nat.Prime i → i ∈ first) d (List.mem_range.mpr hs₂) dmin dd

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {D d m p : ℕ} (hD : D.Prime) (Dl : 29 ≤ D) (Dd : D < d) (dd : d.Prime) (dl : 37 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (H e f u v a : ℕ) :
    ∑ x ∈ (core D m p d H e f u v a).divisors, x = sigma D m p d H e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)*D^(f+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact (Nat.coprime_primes hD pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)*D^(f+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact (Nat.coprime_primes hD hm).mpr (by omega)
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)*D^(f+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hD dd).mpr Dd.ne
                    | exact small_coprime dd dl (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)) (D^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    exact ⟨(Nat.coprime_primes (by decide : Nat.Prime 3) hD).mpr (by omega),
      (Nat.coprime_primes (by decide : Nat.Prime 7) hD).mpr (by omega)⟩)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq hD, geom_eq dd,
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


private theorem not_weird {D m p d H e f u v a q j r l s b t c : ℕ} (hD : Nat.Prime D) (Dl : 29 ≤ D)
    (Dd : D < d) (dmin : 37 ≤ d) (dd : Nat.Prime d) (dm : d < m) (hm : Nat.Prime m)
    (mp : m < p) (pp : Nat.Prime p) (pq : p < q) (hq : Nat.Prime q) (qr : q < r)
    (hr : Nat.Prime r) (rs : r < s) (hs : Nat.Prime s) (st : s < t) (ht : Nat.Prime t)
    (ml : 41 ≤ m) (rem : 0 < H → D = 29 ∧ d = 41) :
    let n := core D m p d H e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have Dp := hD.pos
  have dl : 37 ≤ d := by omega
  have dpos := dd.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(42,43),(44,47),(48,53),(54,59),(60,61)], ∀ i ∈ List.range 61,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(42,43),(44,47),(48,53),(54,59),(60,61)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 61
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(42,43),(44,47),(48,53),(54,59),(60,61)], a.2 ≤ 61) a ha) (by omega)
  have hl : 43 ≤ p := advance (42,43) (by simp) p (by omega) pp
  have qmin : 47 ≤ q := advance (44,47) (by simp) q (by omega) hq
  have rmin : 53 ≤ r := advance (48,53) (by simp) r (by omega) hr
  have smin : 59 ≤ s := advance (54,59) (by simp) s (by omega) hs
  have tmin : 61 ≤ t := advance (60,61) (by simp) t (by omega) ht
  let k := factor D m p d H e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = (M D)*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 H 2,pow_succ 7, pow_succ D, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9*7) Dl) dmin) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) qmin) rmin) smin
  have ku : k ≤ 936000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low tmin)).trans_lt bound
    change 1827*37*41*43*47*53*59*61*k < 10^21 at this
    omega
  have tu : t ≤ 58000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 1827*37*41*43*47*53*59*t < 10^21 at this
    omega
  have qu : q ≤ 1710 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 1710 ≤ q)) (by omega : 1710 ≤ r))
      (by omega : 1710 ≤ s)) (by omega : 1710 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 5700 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) (by omega : 5700 ≤ r))
      (by omega : 5700 ≤ s)) (by omega : 5700 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 59000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) rmin) (by omega : 59000 ≤ s))
      (by omega : 59000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : (M D)*d*m*p^5 ≤ (M D)*d*m*p*q*r*s*t := by
    rw [show (M D)*d*m*p^5 = (M D)*d*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core D m p d H e f u v a).Coprime w := by
    intro w hv pv
    have b : (M D).Coprime w := by
      change (9*7*D).Coprime w
      exact ((small_coprime hv (by omega) (by decide : 0 < 9) (by decide)).mul_left
        (small_coprime hv (by omega) (by decide : 0 < 7) (by decide))).mul_left
        ((Nat.coprime_primes hD hv).mpr (by omega))
    have C := ((b.mul_left ((Nat.coprime_primes dd hv).mpr (by omega))).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^2*7*D*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have bounded : D ∈ [29,31] ∧ d ∈ first ∧ m < 88 ∧ p < 111 ∧ z+1 ∉ holes D d := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core D m p d H e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core D m p d H e f u v a*q^(j+1)).Coprime x := by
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
    rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum hD Dl Dd dd dl dm hm pp mp, geom_eq hq] at excess
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core D m p d H e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core D m p d H e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum hD Dl Dd dd dl dm hm pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum hD Dl Dd dd dl dm hm pp mp, geom_eq hq] at deq
    have dv : factor D m p d H e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor D m p d H e f u v a * ((M D)*d*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 5 := by
      by_contra! h
      have d5 : q^5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left qmin 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    obtain ⟨memD,md⟩ := pair (H := H) (e := e) (f := f) (u := u) (v := v) (a := a)
      (j := j) (l := l) (b := b) (c := c) hD Dl Dd dmin dd dm hm mp pp pq hq qr hr rs hs st ht rem
      (show _ < sigma D m p d H e f u v a * geom q (j+1)*y from by rw [excess]; exact Nat.lt_add_of_pos_right (Nat.succ_pos z))
    obtain ⟨mu,pu,guard⟩ := restrict_first Dl dmin dm ml mp pq (by unfold x; positivity) (by omega) excess
      (fun i hi => ratio i (by omega))
    have mm := (by decide +kernel : ∀ i ∈ List.range 88, 41 ≤ i → Nat.Prime i → i ∈ second) m
      (List.mem_range.mpr mu) ml hm
    have pm := (by decide +kernel : ∀ i ∈ List.range 111, 43 ≤ i → Nat.Prime i → i ∈ third) p
      (List.mem_range.mpr pu) hl pp
    refine ⟨memD,md,mu,pu,?_⟩
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    refine gaps memD md mm pm dmin dm guard ml mp hl (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ru (by omega)
      (ratio r le_rfl) rd ?_ (ratio q qr.le) rx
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
  obtain ⟨memD,md,mu,pu,lo⟩ := bounded
  have hi : z+1 ≤ 2*(M D)*d*m*p*q*r*s*k := by
    let pref := core D m p d H e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : pref*t^(c+1) = (M D)*d*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dv : (M D)*d*m*p*q ∣ (M D)*d*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bl : 10000000000 ≤ 2*(M D)*d*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    unfold M
    simp only [← mul_assoc] at this ⊢
    exact le_trans (by decide) this
  have block := blocks memD md dd dmin dm hm ml mp pp hq hr hs ht hl pq qr rs st (by omega) (by omega) (by omega) mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 100 ≤ z+1
    · rw [nk]
      exact lift_blocks kp ku le_rfl bl block large hi
    refine tiny memD md ?_ (by unfold n core; positivity) (by omega) lo
    rw [nk]
    exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) dv) _
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private abbrev Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise fun x y => x.1 < y.1

private abbrev Power (n : ℕ) (x : ℕ × ℕ) : Prop :=
  2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ x.2 = n.factorization x.1 ∧ x.1 ∣ n

private abbrev Tail (xs : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
    0 < x.2 ∧ rest (x.1+2)) (fun _ : ℕ => True) k

private theorem tail {n : ℕ} {xs : List (ℕ × ℕ)} (ok : ∀ x ∈ xs, Power n x)
    (ord : xs.Pairwise fun x y => x.1 < y.1) {k : ℕ} (lo : ∀ x ∈ xs, k ≤ x.1) : Tail xs k := by
  induction xs generalizing k with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨xlt,pw⟩ := List.pairwise_cons.mp ord
    obtain ⟨pos,pr,odd,exp,_⟩ := ok x (by simp)
    refine ⟨lo x (by simp),pos,pr,odd,exp,ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) pw ?_⟩
    intro y hy
    have h := xlt y hy
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := (ok y (List.mem_cons_of_mem _ hy)).2.2.1
    omega

private theorem ordered {n : ℕ} (hn : n ≠ 0) (odd : Odd n) (card : n.primeFactors.card = 10) :
    ∃ xs : List (ℕ × ℕ), xs.length = 10 ∧ Valid xs ∧ (∀ x ∈ xs, Power n x) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → (p, n.factorization p) ∈ xs) ∧
      (xs.map fun (p,e) => p^e).prod = n := by
  let ps := n.primeFactors.sort (· ≤ ·)
  let F : ℕ → ℕ × ℕ := fun p => (p,n.factorization p)
  have nd : ps.Nodup := Finset.sort_nodup ..
  have lt : ps.Pairwise (· < ·) := by
    have ne : ps.Pairwise (· ≠ ·) := nd
    have le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort ..
    exact (List.pairwise_and_iff.mpr ⟨le,ne⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have mem : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := by
    intro p
    rw [← List.mem_toFinset, show ps.toFinset = n.primeFactors from Finset.sort_toFinset ..]
  have ok : ∀ x ∈ ps.map F, Power n x := by
    refine List.forall_mem_map.mpr ?_
    intro p hp
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp ((mem p).mp hp)
    have np : p ≠ 2 := by
      intro eq
      subst p
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dv)
    have pos : 1 ≤ n.factorization p := (prime.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using dv)
    exact ⟨lt_of_le_of_ne prime.two_le np.symm,prime,prime.odd_of_ne_two np,pos,rfl,dv⟩
  refine ⟨ps.map F,by simp [ps,card],⟨fun x hx => (ok x hx).2.1,List.pairwise_map.mpr lt⟩,ok,?_,?_⟩
  · intro p hp dv
    exact List.mem_map_of_mem (f := F) ((mem p).mpr (Nat.mem_primeFactors.mpr ⟨hp,dv,hn⟩))
  rw [List.map_map]
  change (ps.map fun p => p^n.factorization p).prod = n
  rw [← List.prod_toFinset _ nd,show ps.toFinset = n.primeFactors from Finset.sort_toFinset ..]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem primes {n : ℕ} (hn : n ≠ 0) (odd : Odd n) (card : n.primeFactors.card = 10)
    (d3 : 3 ∣ n) (d9 : 9 ∣ n) (d7 : 7 ∣ n) (n5 : ¬ 5 ∣ n) (n11 : ¬ 11 ∣ n) :
    ∃ H e D f d u : ℕ, ∃ ys : List (ℕ × ℕ),
      let xs := [(3,H+2),(7,e+1),(D,f+1),(d,u+1)] ++ ys
      ys.length = 6 ∧ Valid xs ∧ 13 ≤ D ∧ Tail ((D,f+1)::(d,u+1)::ys) 13 ∧
      (xs.map fun (p,e) => p^e).prod = n := by
  obtain ⟨xs,len,val,ok,mem,prod⟩ := ordered hn odd card
  obtain ⟨⟨a,i⟩,xs₉,rfl,l₉⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨b,j⟩,xs₈,rfl,l₈⟩ := List.length_eq_succ_iff.mp l₉
  obtain ⟨⟨D,f⟩,xs₇,rfl,l₇⟩ := List.length_eq_succ_iff.mp l₈
  obtain ⟨⟨d,u⟩,ys,rfl,l₆⟩ := List.length_eq_succ_iff.mp l₇
  obtain ⟨alt,pa⟩ := List.pairwise_cons.mp val.2
  obtain ⟨blt,pb⟩ := List.pairwise_cons.mp pa
  obtain ⟨Dlt,_⟩ := List.pairwise_cons.mp pb
  have ha : Power n (a,i) := ok _ (by simp)
  have hb : Power n (b,j) := ok _ (by simp)
  have hD : Power n (D,f) := ok _ (by simp)
  have hd : Power n (d,u) := ok _ (by simp)
  have ha3 : a = 3 := by
    rcases List.mem_cons.mp (mem 3 (by decide) d3) with eq|h
    · exact (congrArg Prod.fst eq).symm
    exact absurd (alt _ h) (not_lt_of_ge (show 3 ≤ a from ha.1))
  subst a
  have hb7 : b = 7 := by
    have ub : b ≤ 7 := by
      rcases List.mem_cons.mp (mem 7 (by decide) d7) with eq|h
      · exact absurd (congrArg Prod.fst eq) (by decide : (7:ℕ) ≠ 3)
      rcases List.mem_cons.mp h with eq|h
      · exact le_of_eq (congrArg Prod.fst eq).symm
      exact le_of_lt (blt _ h)
    have lb : 3 < b := alt (b,j) (by simp)
    have pr : b.Prime := hb.2.1
    have nx : b ≠ 5 := fun eq => n5 (eq ▸ (show b ∣ n from hb.2.2.2.2.2))
    exact (by decide : ∀ i ∈ List.range 8, 3 < i → Nat.Prime i → i ≠ 5 → i = 7) b
      (List.mem_range.mpr (by omega)) lb pr nx
  subst b
  have Dl : 13 ≤ D := by
    by_contra! h
    have lb : 7 < D := blt (D,f) (by simp)
    have pr : D.Prime := hD.2.1
    have nx : D ≠ 11 := fun eq => n11 (eq ▸ (show D ∣ n from hD.2.2.2.2.2))
    exact (by decide : ∀ i ∈ List.range 13, 7 < i → Nat.Prime i → i ≠ 11 → False)
      D (List.mem_range.mpr h) lb pr nx
  have hh : 2 ≤ i := by
    rw [show i = n.factorization 3 from ha.2.2.2.2.1]
    exact ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn).mp d9
  obtain ⟨H,rfl⟩ := Nat.exists_eq_add_of_le' hh
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < j from hb.2.2.2.1).ne'
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < f from hD.2.2.2.1).ne'
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < u from hd.2.2.2.1).ne'
  refine ⟨H,e,D,f,d,u,ys,l₆,val,Dl,tail (n := n) ?_ pb ?_,prod⟩
  · exact fun x hx => ok x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact Dl
  exact Dl.trans (le_of_lt (Dlt x hx))

private theorem residual {H e D f d u : ℕ} {ys : List (ℕ × ℕ)}
    (hD : D.Prime) (Dl : 29 ≤ D) (Dd : D < d) (dmin : 37 ≤ d) (dd : d.Prime)
    (rem : 0 < H → D = 29 ∧ d = 41) (len : ys.length = 6) (hy : Tail ys (d+2)) :
    let n := (([(3,H+2),(7,e+1),(D,f+1),(d,u+1)] ++ ys).map fun (p,e) => p^e).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨m,iv⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [Tail,List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨dm, _, hm, _, iv0, mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  have ml : 41 ≤ m := by
    by_contra! lt
    exact (by decide : ∀ i ∈ List.range 41, 39 ≤ i → ¬ Nat.Prime i) m (List.mem_range.mpr lt) (by omega) hm
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iv0.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (H := H) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    hD Dl Dd dmin dd (by omega) hm (by omega) hp (by omega) hq (by omega) hr (by omega) hs (by omega) ht ml rem

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

end OMA.OddSevenTenFactors

open OMA.OddSevenTenFactors

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro cases n sz odd ab defic d3 card d9 _ n5 d7 n11
  obtain ⟨h13,h17,h19,h23,small31,cut31,big31,big37,big43⟩ := cases
  have hn : n ≠ 0 := by rintro rfl; simp at odd
  obtain ⟨H,e,D,f,d,u,ys,len,valid,dlow,hy,prod⟩ := primes hn odd card d3 d9 d7 n5 n11
  by_contra np
  have hw : n.Weird := ⟨ab,np⟩
  rw [← prod] at sz hw defic
  obtain ⟨_,Dpos,hD,Dodd,Df,dl,dpos,dd,dodd,du,hy⟩ := hy
  have len7 : ((d,u+1)::ys).length = 7 := by simp [len]
  have s3 : Fits (3,2,false) (3,H+2) := ⟨by dsimp; decide,rfl,by dsimp; omega,by simp⟩
  have s7 : Fits (7,1,false) (7,e+1) := ⟨by dsimp; decide,rfl,by dsimp; omega,by simp⟩
  have sD : Fits (D,1,false) (D,f+1) := ⟨hD,rfl,Df,by simp⟩
  have sd : Fits (d,1,false) (d,u+1) := ⟨dd,rfl,du,by simp⟩
  by_cases at13 : D = 13
  · subst D
    exact h13 [(3,H+2),(7,e+1),(13,f+1)] ((d,u+1)::ys)
      ⟨.cons s3 (.cons s7 (.cons sD .nil)),⟨dl,dpos,dd,dodd,du,hy⟩,len7⟩ valid sz hw defic
  by_cases at17 : D = 17
  · subst D
    exact h17 [(3,H+2),(7,e+1),(17,f+1)] ((d,u+1)::ys)
      ⟨.cons s3 (.cons s7 (.cons sD .nil)),⟨dl,dpos,dd,dodd,du,hy⟩,len7⟩ valid sz hw defic
  by_cases at19 : D = 19
  · subst D
    exact h19 [(3,H+2),(7,e+1),(19,f+1)] ((d,u+1)::ys)
      ⟨.cons s3 (.cons s7 (.cons sD .nil)),⟨dl,dpos,dd,dodd,du,hy⟩,len7⟩ valid sz hw defic
  by_cases at23 : D = 23
  · subst D
    exact h23 [(3,H+2),(7,e+1),(23,f+1)] ((d,u+1)::ys)
      ⟨.cons s3 (.cons s7 (.cons sD .nil)),⟨dl,dpos,dd,dodd,du,hy⟩,len7⟩ valid sz hw defic
  have Dl : 29 ≤ D := by
    by_contra! h
    exact (by decide : ∀ i ∈ List.range 29, 13 ≤ i → Nat.Prime i → i ≠ 13 → i ≠ 17 →
      i ≠ 19 → i ≠ 23 → False) D (List.mem_range.mpr h) dlow hD at13 at17 at19 at23
  have s3big : 0 < H → Fits (3,3,false) (3,H+2) := fun h => ⟨by dsimp; decide,rfl,by dsimp; omega,by simp⟩
  by_cases at31 : d = 31
  · subst d
    have eq : D = 29 := by omega
    subst D
    by_cases hi : 0 < H
    · exact big31 [(3,H+2),(7,e+1),(29,f+1),(31,u+1)] ys
        ⟨.cons (s3big hi) (.cons s7 (.cons sD (.cons sd .nil))),hy,len⟩ valid sz hw defic
    have eq : H = 0 := by omega
    subst H
    have small : Fits (3,2,true) (3,2) := ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
    exact small31 [(3,2),(7,e+1),(29,f+1),(31,u+1)] ys
      ⟨.cons small (.cons s7 (.cons sD (.cons sd .nil))),hy,len⟩ valid sz hw defic
  have dmin : 37 ≤ d := by
    by_contra! h
    exact (by decide : ∀ i ∈ List.range 37, 31 ≤ i → Nat.Prime i → i ≠ 31 → False)
      d (List.mem_range.mpr h) (by omega) dd at31
  have rem : 0 < H → D = 29 ∧ d = 41 := by
    intro hi
    by_cases hc : 31 ≤ D
    · exfalso
      exact cut31 [(3,H+2),(7,e+1)] ((D,f+1)::(d,u+1)::ys)
        ⟨.cons (s3big hi) (.cons s7 .nil),⟨hc,Dpos,hD,Dodd,Df,dl,dpos,dd,dodd,du,hy⟩,by simp [len]⟩ valid sz hw defic
    have eq : D = 29 := by
      have h : D ≠ 30 := fun h => absurd (h ▸ hD) (by decide : ¬ Nat.Prime 30)
      omega
    subst D
    by_cases big : 43 ≤ d
    · exfalso
      exact big43 [(3,H+2),(7,e+1),(29,f+1)] ((d,u+1)::ys)
        ⟨.cons (s3big hi) (.cons s7 (.cons sD .nil)),⟨big,dpos,dd,dodd,du,hy⟩,len7⟩ valid sz hw defic
    by_cases at37 : d = 37
    · subst d
      exfalso
      exact big37 [(3,H+2),(7,e+1),(29,f+1),(37,u+1)] ys
        ⟨.cons (s3big hi) (.cons s7 (.cons sD (.cons sd .nil))),hy,len⟩ valid sz hw defic
    exact ⟨rfl,(by decide : ∀ i ∈ List.range 43, 37 ≤ i → Nat.Prime i → i ≠ 37 → i = 41)
      d (List.mem_range.mpr (by omega)) dmin dd at37⟩
  exact residual (H := H) (f := f) (e := e) (u := u) hD Dl (by omega) dmin dd rem len hy sz hw defic

