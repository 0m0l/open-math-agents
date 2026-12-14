import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @para1lel
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 3, false), (7, 1, false), (31, 1, false)] 39 7 (10 ^ 21)

/- Use the proper divisors of 5859·d, for d the first prime from 39.
Their subset sums cover an interval from 82. Enlarge it prime by prime,
then scale by all the remaining prime powers at once, moving multiples
of that scale factor out of the residue witness and into the scaled part.
For the small gaps use the relative divisor sum bound to restrict the first
three free primes, then two successive congruences on the tail product. -/

namespace OMA.SevenThirtyOneTail
open Finset

private abbrev M : ℕ := 27*7*31
private def first : List ℕ := [41,43,47,53,59,61,67,71,73]
private def second : List ℕ := [43,47,53,59,61,67,71,73,79]
private def third : List ℕ := [47,53,59,61,67,71,73,79,83,89,97]
private def holes (d : ℕ) : List ℕ :=
  if d ≤ 53 then [2,5,6,14,15,18,23,26,45] else [2,5,6,14,15,18,23,26,45,54,81]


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
  | n, d :: L => decide (d + 164 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 82) :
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

private def seed (d : ℕ) : List ℕ := [1,3,7,9,21,27,31,63,93,189,217,279,d,3*d]
private def rest (d : ℕ) : List ℕ :=
  [7*d,9*d,651,837,21*d,27*d,31*d,1953,63*d,93*d,5859,189*d,217*d,279*d,651*d,837*d,1953*d]

set_option maxRecDepth 4096 in
private theorem seeds {d : ℕ} (hd : d ∈ first) :
    (seed d).Nodup ∧ (∀ x ∈ seed d, x ∣ M*d ∧ x < M*d) ∧
      (∀ i ∈ List.range 1100, i ∉ holes d → i + 82 ≤ 1100 → (mask (seed d)).testBit i = true) ∧
      (∀ z ∈ holes d, z < 82) := by
  exact (by decide +kernel : ∀ d ∈ first, (seed d).Nodup ∧ (∀ x ∈ seed d, x ∣ M*d ∧ x < M*d) ∧
      (∀ i ∈ List.range 1100, i ∉ holes d → i + 82 ≤ 1100 → (mask (seed d)).testBit i = true) ∧
      (∀ z ∈ holes d, z < 82)) d hd

private theorem tiny {n d z : ℕ} (hd : d ∈ first) (dv : M*d ∣ n) (np : 0 < n)
    (hu : z < 82) (miss : z ∉ holes d) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨hn,ds,bits,_⟩ := seeds hd
  obtain ⟨T,hT,e⟩ := witness hn (bits z (List.mem_range.mpr (by omega)) miss (by omega))
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

private theorem start {d : ℕ} (hd : d ∈ first) : Covers (82) (M*d).properDivisors 180000 := by
  obtain ⟨hn,ds,bits,exceptions⟩ := seeds hd
  have ha : Covers (82) (seed d).toFinset 1100 := by
    intro z lo hi
    exact witness hn (bits z (List.mem_range.mpr (by omega)) (fun h => lo.not_gt (exceptions _ h)) hi)
  have tab : ∀ d ∈ first, (rest d).Nodup ∧ (∀ v ∈ rest d, v ∉ (seed d).toFinset ∧ v ∣ M*d ∧ v < M*d) ∧
      growth 1100 (rest d) = true ∧ 180000 ≤ 1100 + (rest d).sum := by decide +kernel
  obtain ⟨nod,dis,ok,lim⟩ := tab d hd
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) (ha : 0 < a) (hh : a < 41) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) : M.Coprime p := by
  change Nat.Coprime (27*7*31) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem lift_blocks {k a b z c : ℕ} (kp : 0 < k) (ku : k ≤ 161200) (cl : c ≤ 82)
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
    have := Nat.mul_le_mul_right k (show y ≤ 82 by omega)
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

private theorem blocks {d m p q r s t : ℕ} (hd : d ∈ first) (dd : d.Prime) (dl : 41 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 43 ≤ m) (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 47 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (ql : 29 ≤ q) (rl : 31 ≤ r) (sl : 37 ≤ s)
    (mu : m < 82) (pu : p < 98) (qu : q ≤ 1198)
    (ru : r ≤ 4600) (su : s ≤ 26000) (tu : t ≤ 11000000) :
    Covers 82 (M*d*m*p*q*r*s*t).properDivisors (2*M*d*m*p*q*r*s+82) := by
  have mpos := hm.pos
  have pl := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have dp := dd.pos
  have cp : 0 < (82:ℕ) := by decide
  have init : 82*m+2*82 ≤ 180000 := by omega
  have base := extend_prime (start hd) hm
    ((coprime_base hm (by omega)).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) cp init
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*d*m).Coprime w := fun w hw mw =>
    ((coprime_base hw (by omega)).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) cp (by omega)
  have l1 := Nat.mul_le_mul (Nat.mul_le_mul_left 180000 ml) hl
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
  have big : 2*M*d+82 ≤ 180000*t := by change 2*5859*d+_ ≤ _; omega
  have low : 0 < m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*d*m*p*q*r*s+82 ≤ (2*M*d+82)*(m*p*q*r*s) := by
      rw [add_mul]; have := Nat.le_mul_of_pos_right (82) low; simp only [mul_assoc] at *; omega
    _ ≤ (180000*t)*(m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 180000*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d h e f u v a : ℕ) := 3^h*7^e*31^f*d^u*m^v*p^a
private def core (m p d h e f u v a : ℕ) := 3^(h+3)*7^(e+1)*31^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d h e f u v a : ℕ) :=
  geom 3 (h+3)*geom 7 (e+1)*geom 31 (f+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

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

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i => decide (((i+1)*s-w)/g ≤ q^3)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 1198 (4*n/(n-s))-p)).all fun i =>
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

private def certified (m p d h e f u v a : ℕ) : Bool :=
  let s := sigma m p d h e f u v a
  let n := 2*core m p d h e f u v a
  decide (n ≤ s) || decide (4*n/(n-s) < p) || decide (82 ≤ n.gcd s) ||
      (holes d).all (checkGap p n s)

private def checkPrime (d m p : ℕ) : Bool :=
  decide (¬ m < p) || decide (217*d*m*p ≤ 240*(d-1)*(m-1)*(p-5)) ||
    scan (min 161200 ((10^21-1)/(M*d*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c d 5 fun c u =>
    scan c 31 6 fun c f =>
    scan c 7 9 fun c e =>
    scan c 3 12 fun _ h => certified m p d h e f u v a

set_option maxRecDepth 4096 in
private theorem table : (first.all fun d => second.all fun m =>
    decide (¬ d < m) || third.all (checkPrime d m)) = true := by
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
    (qr : q < r) (rx : r^3 ≤ x) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hp, et, decide_eq_true_eq] at row
  exact xl.not_ge row
private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (ql : 29 ≤ q) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 1198) (ju : j < 6)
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
  have lim : q ≤ min 1198 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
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
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he qr rx

private theorem mul_bound {d b y x a c v u : ℕ} (h : d*y ≤ b*x) (h' : a*v ≤ c*u) :
    d*a*(y*v) ≤ b*c*(x*u) := by
  rw [mul_mul_mul_comm d a y v, mul_mul_mul_comm b c x u]
  exact Nat.mul_le_mul h h'
private theorem restrict_first {m p d H e f u v a q j x y z : ℕ} (dl : 41 ≤ d) (dm : d < m)
    (ml : 43 ≤ m) (mp : m < p) (pq : p < q) (xp : 0 < x) (zp : 0 < z)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1) * x)+z)
    (rat : ∀ i ≤ p, Ratio i 3 x y) : d < 74 ∧ m < 82 ∧ p < 98 ∧ 217*d*m*p > 240*(d-1)*(m-1)*(p-5) := by
  have h3 : 2*geom 3 (H+3) ≤ 3*3^(H+3) := by
    have := (ratio_one (le_refl 3) (H+3)).2; omega
  have h7 : 6*geom 7 (e+1) ≤ 7*7^(e+1) := by
    have := (ratio_one (le_refl 7) (e+1)).2; omega
  have h31 : 30*geom 31 (f+1) ≤ 31*31^(f+1) := by
    have := (ratio_one (le_refl 31) (f+1)).2; omega
  have hd : 40*geom d (u+1) ≤ 41*d^(u+1) := by
    have := (ratio_one dl (u+1)).2; omega
  have hm : 42*geom m (v+1) ≤ 43*m^(v+1) := by
    have := (ratio_one ml (v+1)).2; omega
  have pre : 120*(geom 3 (H+3) * geom 7 (e+1) * geom 31 (f+1)) ≤
      217*(3^(H+3) * 7^(e+1) * 31^(f+1)) := by
    have hh := mul_bound (mul_bound h3 h7) h31
    omega
  have pos : 0 < 3^(H+3)*7^(e+1)*31^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x := by
    have dp : 0 < d := by omega
    have mp' : 0 < m := by omega
    have pp : 0 < p := by omega
    have qp : 0 < q := by omega
    positivity
  unfold sigma core at eq
  simp only [mul_assoc] at pos eq
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hc
    have tail := ((((ratio_one hc (u+1)).mul (ratio_one (by omega : 74 ≤ m) (v+1))).mul
      (ratio_one (by omega : 74 ≤ p) (a+1))).mul (ratio_one (by omega : 74 ≤ q) (j+1))).mul
      (rat 74 (by omega))
    have post : 67*(geom d (u+1)*geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        74*(d^(u+1)*m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound pre post
    simp only [mul_assoc] at bad
    omega
  · by_contra! hc
    have tail := (((ratio_one hc (v+1)).mul (ratio_one (by omega : 82 ≤ p) (a+1))).mul
      (ratio_one (by omega : 82 ≤ q) (j+1))).mul (rat 82 (by omega))
    have post : 76*(geom m (v+1)*geom p (a+1)*geom q (j+1)*y) ≤
        82*(m^(v+1)*p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
    have bad := mul_bound (mul_bound pre hd) post
    simp only [mul_assoc] at bad
    omega
  · by_contra! hc
    have tail := ((ratio_one hc (a+1)).mul (ratio_one (by omega : 98 ≤ q) (j+1))).mul (rat 98 hc)
    have post : 93*(geom p (a+1)*geom q (j+1)*y) ≤
        98*(p^(a+1)*q^(j+1)*x) := by have := tail.2; omega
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
    let A := 120*(d-1)*(m-1)*(p-5)
    have ap : 0 < A := by
      unfold A
      have : 0 < d - 1 := by omega
      have : 0 < m - 1 := by omega
      have : 0 < p - 5 := by omega
      positivity
    change A * _ ≤ 217*d*m*p * _ at bound
    simp only [mul_assoc] at bound
    rw [eq] at bound
    have raw : 2*A < 217*d*m*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := 3^(H+3)*(7^(e+1)*(31^(f+1)*(d^(u+1)*(m^(v+1)*(p^(a+1)*(q^(j+1)*x)))))))
      rw [mul_comm 2 A, mul_assoc A]
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right zp) ap) ?_
      simpa only [mul_assoc] using bound
    unfold A at raw
    simp only [←mul_assoc] at raw
    exact raw

private theorem gaps {m p d H e f u v a x y z q r j : ℕ} (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 41 ≤ d) (dm : d < m) (guard : 217*d*m*p > 240*(d-1)*(m-1)*(p-5)) (ml : 43 ≤ m)
    (mp : m < p) (pl : 47 ≤ p) (zp : 0 < z)
    (budget : factor m p d H e f u v a * (M*d*m*p^5) < 10^21)
    (ku : factor m p d H e f u v a ≤ 161200) (size : core m p d H e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma m p d H e f u v a < 2*core m p d H e f u v a)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1) * x)+z)
    (deq : sigma m p d H e f u v a * geom q (j+1) < 2*(core m p d H e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 1198) (ju : j < 6) (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) :
    z ∉ holes d := by
  intro missing
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor m p d H e f u v a := by unfold factor; positivity
  have hu : H < 12 := by
    by_contra! h
    have dv : 3^12 ∣ factor m p d H e f u v a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : 31^6 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _) _)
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
    exact absurd ((Nat.pow_le_pow_left (by omega : 43 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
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
  simp only [certified, Bool.or_eq_true, decide_eq_true_eq] at cert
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
  have small := (seeds hd).2.2.2 z missing
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_right (2*core m p d H e f u v a) (sigma m p d H e f u v a)) (geom q (j+1))) y
  rw [eq] at dv
  have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_left (2*core m p d H e f u v a) (sigma m p d H e f u v a)) (q^(j+1))) x)).mp dv
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have lim := full.bound (n := 2*core m p d H e f u v a) (z := z+0) (by
    rw [Nat.add_zero,← mul_assoc,← mul_assoc (2*core m p d H e f u v a)]; exact eq)
    defic (Nat.mul_pos (pow_pos hq.pos _) ((pow_pos hr.pos 3).trans_le rx))
  have rows := cert.resolve_left (fun h => h.elim (fun h => h.elim (not_le.mpr defic)
    (not_lt.mpr (pq.le.trans lim))) (not_le.mpr ((Nat.le_of_dvd zp add).trans_lt small)))
  exact checkGap_sound (List.all_eq_true.mp rows z missing) hs defic sz eq deq (by omega) pq qr hq hr qu ju ratq rx

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {d m p : ℕ} (dd : d.Prime) (dl : 41 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (H e f u v a : ℕ) :
    ∑ x ∈ (core m p d H e f u v a).divisors, x = sigma m p d H e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*31^(f+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*31^(f+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)*31^(f+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime dd dl (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)*7^(e+1)) (31^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+3)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 31), geom_eq dd,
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


private theorem not_weird {m d H e f u v a p q r s t j l b c : ℕ}
    (dmin : 41 ≤ d) (ml : 43 ≤ m) (dd : d.Prime) (dm : d < m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d H e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have dl : 41 ≤ d := by omega
  have dpos := dd.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(44,47),(48,53),(54,59),(60,61),(62,67)], ∀ i ∈ List.range 67,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(44,47),(48,53),(54,59),(60,61),(62,67)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 67
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(44,47),(48,53),(54,59),(60,61),(62,67)], a.2 ≤ 67) a ha) (by omega)
  have hl : 47 ≤ p := advance (44,47) (by simp) p (by omega) pp
  have qmin : 53 ≤ q := advance (48,53) (by simp) q (by omega) hq
  have rmin : 59 ≤ r := advance (54,59) (by simp) r (by omega) hr
  have smin : 61 ≤ s := advance (60,61) (by simp) s (by omega) hs
  have tmin : 67 ≤ t := advance (62,67) (by simp) t (by omega) ht
  let k := factor m p d H e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 H 3,pow_succ 7, pow_succ 31, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M dmin) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) qmin) rmin) smin
  have ku : k ≤ 161200 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low tmin)).trans_lt bound
    change 5859*41*43*47*53*59*61*67*k < 10^21 at this
    omega
  have tu : t ≤ 11000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 5859*41*43*47*53*59*61*t < 10^21 at this
    omega
  have qu : q ≤ 1198 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 1198 ≤ q)) (by omega : 1198 ≤ r))
      (by omega : 1198 ≤ s)) (by omega : 1198 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 4600 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) (by omega : 4600 ≤ r))
      (by omega : 4600 ≤ s)) (by omega : 4600 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 26000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) rmin) (by omega : 26000 ≤ s))
      (by omega : 26000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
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
    change Nat.Coprime (3^3*7*31*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have bounded : d ∈ first ∧ m < 82 ∧ p < 98 ∧ z+1 ∉ holes d := by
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
      exact absurd ((Nat.pow_le_pow_left qmin 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    obtain ⟨du,mu,pu,guard⟩ := restrict_first dmin dm ml mp pq (by unfold x; positivity) (by omega) excess
      (fun i hi => ratio i (by omega))
    have md := (by decide +kernel : ∀ i ∈ List.range 74, 41 ≤ i → Nat.Prime i → i ∈ first) d
      (List.mem_range.mpr du) dmin dd
    have mm := (by decide +kernel : ∀ i ∈ List.range 82, 43 ≤ i → Nat.Prime i → i ∈ second) m
      (List.mem_range.mpr mu) ml hm
    have pm := (by decide +kernel : ∀ i ∈ List.range 98, 47 ≤ i → Nat.Prime i → i ∈ third) p
      (List.mem_range.mpr pu) hl pp
    refine ⟨md,mu,pu,?_⟩
    exact gaps md mm pm dmin dm guard ml mp hl (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu (by omega)
      (ratio q qr.le) rx
  obtain ⟨md,mu,pu,lo⟩ := bounded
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
  have bl : 10000000000 ≤ 2*M*d*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks md dd dmin dm hm ml mp pp hq hr hs ht hl pq qr rs st (by omega) (by omega) (by omega) mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 82 ≤ z+1
    · rw [nk]
      exact lift_blocks kp ku le_rfl bl block large hi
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

end OMA.SevenThirtyOneTail

open OMA.SevenThirtyOneTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro xs ys h _
  obtain ⟨hx,hy,hlen⟩ := h
  obtain ⟨H,xs₂,rfl,h₂⟩ := free_slot hx
  obtain ⟨e,xs₁,rfl,h₁⟩ := free_slot h₂
  obtain ⟨f,xs₀,rfl,h₀⟩ := free_slot h₁
  obtain rfl := List.forall₂_nil_left_iff.mp h₀
  change ys.length = 7 at hlen
  obtain ⟨⟨d,iu⟩,ys₆,rfl,len₆⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨m,iv⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
  obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨dl, _, dd, _, iu0, dm, _, hm, _, iv0, mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iu0.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iv0.ne'
  have dmin : 41 ≤ d := by
    by_contra! lt
    exact (by decide : ∀ i ∈ List.range 41, 39 ≤ i → ¬ Nat.Prime i) d (List.mem_range.mpr lt) dl dd
  have ml : 43 ≤ m := by
    by_contra! lt
    have sm := (by decide +kernel : ∀ i ∈ List.range 43, 39 ≤ i → Nat.Prime i → i = 41)
    have := sm d (List.mem_range.mpr (by omega)) dl dd
    have := sm m (List.mem_range.mpr lt) (by omega) hm
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := d) (H := H) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    dmin ml dd (by omega) hm (by omega) hp hq hr hs ht (by omega) (by omega) (by omega) (by omega)

