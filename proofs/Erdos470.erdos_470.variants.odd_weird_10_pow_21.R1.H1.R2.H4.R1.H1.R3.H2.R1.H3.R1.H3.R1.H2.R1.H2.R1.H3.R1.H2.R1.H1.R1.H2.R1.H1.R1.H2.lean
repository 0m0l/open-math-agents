import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @para1lel

/- The two cases have a common base 9·7·11·19, whose proper divisors
represent sums from 7 through 11786. Extend through the six remaining
primes and lift by the extra prime powers. The three exceptional sums
are excluded by two congruences. For the final triple, a prime occurring
twice forces its quadratic geometric sum to divide the divisor sum. -/

namespace OMA.ElevenNineteenHigh
open Finset

private abbrev M : ℕ := 9*7*11
private def holes : List ℕ := [2,5,6]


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
  | n, d :: L => decide (d + 14 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 7) :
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

private def seed : List ℕ := [1,3,7,9,11,19,21]
private def rest : List ℕ := [33,57,63,77,99,133,171,209,231,399,627,693,1197,1463,1881,4389]

private theorem seeds : seed.Nodup ∧ (∀ x ∈ seed, x ∣ (M*19) ∧ x < (M*19)) ∧
    (∀ i ∈ List.range 71, i ∉ holes → i + 7 ≤ 71 → (mask seed).testBit i = true) ∧
    (∀ z ∈ holes, z < 7) := by decide +kernel

private theorem tiny {n z : ℕ} (dv : (M*19) ∣ n) (np : 0 < n)
    (hu : z < 7) (miss : z ∉ holes) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨hn,ds,bits,_⟩ := seeds
  obtain ⟨T,hT,e⟩ := witness hn (bits z (List.mem_range.mpr (by omega)) miss (by omega))
  refine ⟨T,?_,e⟩
  intro v hv
  obtain ⟨div,lt⟩ := ds v (List.mem_toFinset.mp (hT hv))
  exact Nat.mem_properDivisors.mpr ⟨div.trans dv,lt.trans_le (Nat.le_of_dvd np dv)⟩

private theorem start : Covers 7 (M*19).properDivisors 11793 := by
  obtain ⟨hn,ds,bits,exceptions⟩ := seeds
  have ha : Covers 7 seed.toFinset 71 := by
    intro z lo hi
    exact witness hn (bits z (List.mem_range.mpr (by omega)) (fun h => lo.not_gt (exceptions _ h)) hi)
  have tab : rest.Nodup ∧ (∀ v ∈ rest, v ∉ seed.toFinset ∧ v ∣ (M*19) ∧ v < (M*19)) ∧
      growth 71 rest = true ∧ 11793 ≤ 71 + rest.sum := by decide +kernel
  obtain ⟨nod,dis,ok,lim⟩ := tab
  have cov := extend_list ha nod (fun v h => (dis v h).1) ok le_rfl
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans lim)
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact Nat.mem_properDivisors.mpr (ds v (List.mem_toFinset.mp h))
  exact Nat.mem_properDivisors.mpr (dis v (List.mem_toFinset.mp h)).2

private theorem scaled_disjoint {A M : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.image (· * p)) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (ha : 0 < a) (hh : a < 19) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem lift_blocks {k a b z c : ℕ} (kp : 0 < k) (ku : k ≤ 15078000) (cl : c ≤ 7)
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
    have := Nat.mul_le_mul_right k (show y ≤ 7 by omega)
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

private theorem blocks {d m p q r s t : ℕ} (du : d < 20) (dd : d.Prime) (dl : 19 ≤ d) (dm : d < m)
    (hm : m.Prime) (ml : 31 ≤ m) (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 37 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (ql : 29 ≤ q) (rl : 31 ≤ r) (sl : 37 ≤ s)
    (mu : m < 651) (pu : p < 1197) (qu : q ≤ 2853)
    (ru : r ≤ 11733) (su : s ≤ 193800) (tu : t ≤ 800000000) :
    Covers 7 (M*d*m*p*q*r*s*t).properDivisors (2*M*d*m*p*q*r*s+7) := by
  have mpos := hm.pos
  have pl := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have dp := dd.pos
  have cp : 0 < (7:ℕ) := by decide
  have init : 7*m+2*7 ≤ 11793 := by omega
  have base := extend_prime (show Covers 7 (M*d).properDivisors 11793 by rw [show d = 19 by omega]; exact start) hm
    ((coprime_base hm (by omega)).mul_left ((Nat.coprime_primes dd hm).mpr dm.ne)) cp init
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*d*m).Coprime w := fun w hw mw =>
    ((coprime_base hw (by omega)).mul_left
      ((Nat.coprime_primes dd hw).mpr (by omega))).mul_left ((Nat.coprime_primes hm hw).mpr mw.ne)
  have h1 := extend_prime base hp (cop p hp mp) cp (by omega)
  have l1 := Nat.mul_le_mul (Nat.mul_le_mul_left 11793 ml) hl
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
  have big : 2*M*d+7 ≤ 11793*t := by change 2*693*d+_ ≤ _; omega
  have low : 0 < m*p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*d*m*p*q*r*s+7 ≤ (2*M*d+7)*(m*p*q*r*s) := by
      rw [add_mul]; have := Nat.le_mul_of_pos_right (7) low; simp only [mul_assoc] at *; omega
    _ ≤ (11793*t)*(m*p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 11793*m*p*q*r*s*t := by ring

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (m p d h e f u v a : ℕ) := 3^h*7^e*11^f*d^u*m^v*p^a
private def core (m p d h e f u v a : ℕ) := 3^(h+2)*7^(e+1)*11^(f+1)*d^(u+1)*m^(v+1)*p^(a+1)
private def sigma (m p d h e f u v a : ℕ) :=
  geom 3 (h+2)*geom 7 (e+1)*geom 11 (f+1)*geom d (u+1)*geom m (v+1)*geom p (a+1)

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

/-- In each block of 64, one gcd with the product of the possible
residues is enough to discard every candidate in that block. -/
private def chunk (i : ℕ) : ℕ :=
  ([525737919635921,
    34227405074603836560875299,
    256793888096697409033264943,
    62340438891512738845905557,
    301267963553611276612954292159,
    34016907601341606554861509,
    162157604668856339267685413,
    299290972763320133394249691187,
    8215537233973873594969,
    6483719828515194507368228419,
    11433885541164398888777290630271,
    64530827834721520501382519,
    113321234170480523785229005973,
    231393734055235429101889878911,
    504648137914757795524696831,
    910513781611975567965899037712787,
    1715569664617254703363924615051,
    2991742503893782348119464717951,
    4548755987167565289491457343,
    11338569984235884757926008932021313,
    18910010821367175202353229490842061,
    9208902482629986966443,
    80428163789143762961165701516603358371,
    58168579134931129632128899609913,
    139056759432440687916177996051095839,
    211308047532031115705125224127880047,
    197947512820251491543543625886609,
    892876485400354260224771566005310960853,
    68002470099894221274241,
    1063811241744057473033323916000620687,
    406900501111482366030420300739,
    2176778693709636195567323260827686381,
    3138082971701184770878328973642844273,
    2011783999678051497147060804819241,
    2768175399809651055258722862376547,
    43254594753979522804447282457724921975185311,
    886534322115835625135268257,
    36055581429163243952871897605031876368419,
    8180392060832324270015932925432107,
    10878777204007795995114320438945771,
    5401223840482268787468543939599,
    17756465819177692783194095817595991,
    440858348789600295929662529971108846522460449,
    218600582776123243972741541539269399746317,
    12390034600748381783127608168527,
    127256045852644421742859178077590792041,
    55217545930711531819299513236181151,
    68110548618589844671325781196141511,
    26960237384754161601087900424573,
    321398570401494821069464117813951568003,
    404255829162282468182732588668561073033,
    154068995867678495265192482058798091,
    2063848831699994932753491352045454929122311,
    5460766839145551371390587,
    916542824163107942138292721392267221737,
    14368733375793723520814463924969891522664376267,
    381304727760907585394548905075444223,
    456674065367442485730198283246714289,
    2007086328438181290572725195296973606259,
    642116037036876238471302146041342009,
    194747319613855544919298427840011,
    54062643527646930750039163614511984867312411331,
    4258212623244062342609474367826699441931,
    1239139543443242245112709219693602993,
    1460500416011682628038534526448487931,
    7103267161723114966858597927222572587297,
    8249533136189747517639298901089228408337,
    9844426488753794097357348230904626567083,
    598010477828455183732287088701623,
    3013569433469573319201910809685994093,
    760854507796664326964554695582469,
    18319941364432345570926229206840241547081,
    21615387475506048660163180034678277284567,
    553397917643217682857302196700045227190113472667,
    1287715557600966573077610513780713,
    6955258397917114206962633104248740491,
    1602919762631434854209327642104471,
    8917285780499502894892082562619465523,
    1293056491343723639955966478472770463715143198897,
    59235234161564786133038341493386916368577,
    13338932624947260707809006916080706507,
    2845115359876478834909210470756753,
    89362439176949629992246555595606506792161,
    667389082396656796574444612123,
    116247889265521453877477776300029533512711,
    131095957151365756054132053193932476399041,
    149424831572319601794144713850356555964313,
    30102320133248965590742037397881887477,
    6123035489211038127412160568332866493272454987449,
    37715645237316149228067834417305071553,
    246386458520349827707586224675178387897257,
    278043586495807547346905687309337373085609,
    8827058205856466468433846782215339,
    349638822082319047762399283427852891922589,
    400422647954534943080381962842926073689213,
    446452920521935958551788139295381721712991,
    499175448996403737304322576273261351904337,
    89873210205668648123665840779841127569,
    626318465366325249927869065303686531849529,
    109272808103267409075218483341128589649,
    18767800731818126951073933097442423,
    132932713281050025876710057878810912237,
    41502617612184152535490357565979684019363740500563,
    3726565213154986375201228228909,
    53454802362688463242936319355416285873862948189707,
    198099170682472859701539361529723531183,
    31951374227192636034957435848536291,
    11362200544932390854684929122738097809718169519,
    261340291239472038813232866707655003997,
    689512104249101456891698770199070052156897139100695267,
    315922924811715792082465141296625436099,
    940292662289135919328587103,
    19353642398594277435960577333782192106288669709,
    7730354546219978801288983810093,
    3247619636946436765800721335218190577629727,
    3589316000638538531811866016483172882166279,
    534370815567911251442799590806923301807,
    32747153693835447427392662253778653343238480951,
    4765705562865627209884237361892507299614261,
    89672434896258023721153709032987181,
    44200158868212318130987548269678357410991097671,
    809293712570144649369747921911217768401,
    875067221796434757250675566399492139019,
    59314038811923233398639664814501985986529865971,
    129053839671633526393035739340313047,
    1114384326489917673098324390711982240173,
    9763922769993702680332768946398535754576101,
    10660632312412503562622162740099580424236971,
    96019607443291302514478575721016156043419673567,
    1532980134069082469341544739742818173771,
    198289121075959563177459859130013467,
    15010944840894173965878122488091206496713343,
    1926944641314942203203751464169353844497,
    2068653631101903173075390903688774730253,
    166664095898905218464935556860439098460812155637,
    2402598794565845617951622702320029248869,
    2577081358144865399160940425619248948463,
    2779880884630444616247186725593723196723,
    26442327912327109478526529132423415543900201,
    359632006159791846172226219724642293,
    280419929858984155800136621591826299202677012097,
    33681810994229041757862116464052387814186329,
    436601691766436648085620850336775763,
    3305691528466582147191195317280091570737545963380141,
    496023930681360636817954734510757559,
    3951407951037286047285107743498977129838696426821271,
    561447725053845138912290586947881489,
    52786043100786860994587702040687991641226447,
    57124763285806842255424439317920233583470771,
    6441967352377963413522194631586689708949,
    66030813266299400653035327785858522110111861,
    761239928023094442813896808291923041,
    747420045660477195718895398014656370983820835277,
    809554266043619387491834022273282445916410979963,
    8891349660329901066149247875239285820903,
    9503285584528319352056088070110711763691,
    1016406789558029360098263602063663851,
    109299516674987113056636753510030221970677207,
    116787397720052360116472577850652201433427597,
    12244806416174669651499677487605509485661,
    145259600416161668675090194601845903770199862368751502167,
    1349380683931362383570182225545803051,
    1423975244965485011950194399997060697,
    164140758912191006802892521311941788672449963,
    176466763107053709073179173460884592464298931,
    17733297459979872020585202777502481235283,
    201097575932259085159555423124991050424910411,
    174338412262702441036066087417781,
    21184630556419587589335719175391063955099,
    28759137432129002210426234814555120537149921758871429,
    23965850488074363965547849941678682213209,
    278255529412931876287125625116361672238468803,
    3285223656662671949393050922515496785758357849649,
    28624986374067262623556216009755288328781,
    30252458981893219848043550942564602928953,
    254848413778967505141905520280157,
    4325253401157810516302827510022307211862795334577,
    35904989516306480323312980199099335296923,
    3313750510952448524905822524258306479,
    461243300241202772766061654848603864931565851,
    42424590352590020555258869827603475111907,
    517617788848981404024222951216257545950616363,
    46969907639994084514937623917906398335649,
    4241198134518665690039576589804867817] : List ℕ).getD i 1

set_option maxRecDepth 4096 in
private theorem chunk_ok : ∀ i ∈ List.range 184, ∀ j ∈ List.range 64,
    29 ≤ i*64+j → Nat.Coprime 223092870 (i*64+j) → i*64+j ∣ chunk i := by decide +kernel

private def clearTail (q n s x y : ℕ) : Bool :=
  decide (x ≤ q^3) || decide (¬ (n/2).Coprime x) ||
    (List.range (min 11733 (3*n/(n-s))/64 + 1)).all fun i =>
      decide (i*64+64 ≤ q) || decide (x < (i*64)^3) || decide ((chunk i).Coprime x) ||
      (List.range 64).all fun j =>
        let r := i*64+j
        decide (¬ r ∣ x) || decide (x < r^3) || decide (r ≤ q) ||
        decide (¬ Nat.Coprime 223092870 r) || decide (¬ (r^2 ∣ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∧ ¬ r+1 ∣ y)

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      clearTail q n s x ((n*x+z)/s)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 2853 (4*n/(n-s))-p)).all fun i =>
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

private def cut (n s : ℕ) : Bool := holes.all fun z => decide (¬ Nat.gcd n s ∣ z)
private def first : List ℕ := [19]
private def second : List ℕ := [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647]
private def third : List ℕ := [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193]

private def afterTwo (n s m : ℕ) : Bool :=
  decide (n ≤ s) || cut n s || third.all fun p =>
    decide (¬ (m ≠ 31 ∨ p = 67)) || decide (¬ m < p) || decide (2*10^21 ≤ n*p^5) || scan ((2*10^21-1)/(n*p^5)) p 6 fun _ a =>
      let N := n*p^(a+1)
      let S := s*geom p (a+1)
      decide (N ≤ S) || cut N S || holes.all (checkGap p N S)

private def afterOne (n s d : ℕ) : Bool :=
  decide (n ≤ s) || cut n s || second.all fun m =>
    decide (¬ d < m) || decide (2*10^21 ≤ n*m^6) || scan ((2*10^21-1)/(n*m^6)) m 7 fun _ v =>
      afterTwo (n*m^(v+1)) (s*geom m (v+1)) m

private def checkPrefix (d : ℕ) : Bool :=
  scan 15078000 d 7 fun c u =>
  scan c 11 8 fun c f =>
  scan c 7 10 fun c e =>
  scan c 3 1 fun _ h => 
    afterOne (2*(3^(h+2)*7^(e+1)*11^(f+1)*d^(u+1)))
      (geom 3 (h+2)*geom 7 (e+1)*geom 11 (f+1)*geom d (u+1)) d

set_option maxRecDepth 4096 in
private theorem table : first.all checkPrefix = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem prime_lists :
    (∀ i ∈ List.range 651, 31 ≤ i → Nat.Prime i → i ∈ second) ∧
    (∀ i ∈ List.range 1197, 37 ≤ i → Nat.Prime i → i ∈ third) := by decide +kernel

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
    (hl : 29 ≤ q) (qr : q < r) (hr : r.Prime) (ru : r ≤ 11733) (rat : Ratio r 3 x y)
    (cx : (n/2).Coprime x) (rd : r ∣ x) (rx : r^3 ≤ x) (rd' : (r^2 ∣ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ r+1 ∣ y) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  have ey : (n*x+z)/s = y := by rw [← he,Nat.mul_div_cancel_left _ hs]
  simp only [Nat.sub_add_cancel hp, et, ey, clearTail, Bool.or_eq_true, decide_eq_true_eq] at row
  have lim := le_min ru (rat.bound he de xp)
  have i := List.all_eq_true.mp (row.resolve_left (fun h => h.elim (not_le.mpr xl) (not_not.mpr cx)))
    (r/64) (List.mem_range.mpr (by omega))
  have wheelr := wheel hr (by omega)
  have er : r/64*64+r%64 = r := by omega
  have dr : r ∣ chunk (r/64) := by
    have h := chunk_ok (r/64) (List.mem_range.mpr (by omega)) (r%64) (List.mem_range.mpr (by omega))
    rw [er] at h
    exact h (by omega) wheelr
  have bad : ¬ (chunk (r/64)).Coprime x := by
    intro cop
    have h := Nat.dvd_gcd dr rd
    rw [show Nat.gcd (chunk (r/64)) x = 1 from cop] at h
    exact hr.ne_one (Nat.dvd_one.mp h)
  have small := (Nat.pow_le_pow_left (show r/64*64 ≤ r by omega) 3).trans rx
  simp only [Bool.or_eq_true,decide_eq_true_eq] at i
  have test := List.all_eq_true.mp (i.resolve_left (fun h => h.elim (fun h => h.elim
    (by omega) (not_lt_of_ge small)) bad)) (r%64) (List.mem_range.mpr (by omega))
  simp only [er,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨h₁,h₂⟩ := test.resolve_left (fun c => c.elim (fun h => h.elim (fun h => h.elim
    (fun hd => hd rd) (not_lt_of_ge rx)) (not_le.mpr qr)) (not_not.mpr wheelr))
  exact rd'.elim h₁ h₂

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (ql : 29 ≤ q) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 2853) (ru : r ≤ 11733) (ju : j < 6) (rat : Ratio r 3 x y)
    (cx : (n*q^(j+1)/2).Coprime x) (rd : r ∣ x) (rd' : (r^2 ∣ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ r+1 ∣ y)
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
  have lim : q ≤ min 2853 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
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
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he (by omega) qr hr ru rat cx rd rx rd'


private theorem cut_sound {n s x y z : ℕ} (hz : z ∈ holes)
    (eq : s*y = n*x+z) : cut n s ≠ true := by
  intro test
  have no := of_decide_eq_true (List.all_eq_true.mp test z hz)
  have h := dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y
  rw [eq] at h
  exact no ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) x)).mp h)

private theorem gaps {m p d H e f u v a x y z q r j : ℕ} (hfixed : H < 1) (relevant : m ≠ 31 ∨ p = 67) (hd : d ∈ first) (hm : m ∈ second)
    (hp : p ∈ third) (dl : 19 ≤ d) (dm : d < m) (ml : 31 ≤ m) (mp : m < p) (pl : 37 ≤ p)
    (budget : factor m p d H e f u v a * (M*d*m*p^5) < 10^21)
    (ku : factor m p d H e f u v a ≤ 15078000) (size : core m p d H e f u v a * q^(j+1)*x < 10^21)
    (defic : sigma m p d H e f u v a < 2*core m p d H e f u v a)
    (eq : sigma m p d H e f u v a * geom q (j+1)*y = 2*(core m p d H e f u v a * q^(j+1)*x)+z)
    (deq : sigma m p d H e f u v a * geom q (j+1) < 2*(core m p d H e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (ql : 29 ≤ q) (qu : q ≤ 2853) (ru : r ≤ 11733) (ju : j < 6)
    (rat : Ratio r 3 x y) (cx : (core m p d H e f u v a*q^(j+1)).Coprime x)
    (rd : r ∣ x) (rd' : (r^2 ∣ x ∧ (r^3 ∣ x ∨ geom r 2 ∣ y)) ∨ r+1 ∣ y) (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) :
    z ∉ holes := by
  intro hz
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have dp : 0 < d := by omega
  have fac : 0 < factor m p d H e f u v a := by unfold factor; positivity
  have hu : H < 1 := hfixed
  have eu : e < 10 := by
    by_contra! h
    have dv : 7^10 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 8 := by
    by_contra! h
    have dv : 11^8 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 11 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 7 := by
    by_contra! h
    have dv : d^7 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left dl 7).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 7 := by
    by_contra! h
    have dv : m^7 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 31 ≤ m) 7).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 6 := by
    by_contra! h
    have dv : p^6 ∣ factor m p d H e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 6).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  let N := 2*(3^(H+2)*7^(e+1)*11^(f+1)*d^(u+1))
  let S := geom 3 (H+2)*geom 7 (e+1)*geom 11 (f+1)*geom d (u+1)
  let P := m^(v+1)
  let A := geom m (v+1)
  let Q := p^(a+1)
  let B := geom p (a+1)
  have np : 0 < N := by unfold N; positivity
  have cmp : 2*core m p d H e f u v a = N*P*Q := by simp only [core,N,P,Q,mul_assoc]
  change S*A*B < 2*core m p d H e f u v a at defic
  rw [cmp] at defic
  have vdef : S*A < N*P := by
    by_contra! h
    exact defic.not_ge (Nat.mul_le_mul h (ratio_one (le_refl p) (a+1)).1)
  have udef : S < N := by
    by_contra! h
    exact vdef.not_ge (Nat.mul_le_mul h (ratio_one (le_refl m) (v+1)).1)
  rw [← mul_assoc 2, ← mul_assoc 2, cmp] at eq
  rw [← mul_assoc 2, cmp] at deq
  change S*A*B*geom q (j+1)*y = N*P*Q*q^(j+1)*x+z at eq
  have sz : N*P*Q*q^(j+1)*x < 2*10^21 := by
    rw [← cmp,mul_assoc 2,mul_assoc 2]; omega
  have rem : 3^H*7^e*11^f*d^u ≤ 15078000 := by
    exact (Nat.le_mul_of_pos_right _ (pow_pos mp0 v)).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos kp a)).trans ku)
  have tab := List.all_eq_true.mp table d hd
  unfold checkPrefix at tab
  obtain ⟨t1,h1⟩ := scan_sound tab dp uu (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 (by decide) fu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 (by decide) eu (by positivity) h2
  obtain ⟨t4,_⟩ := scan_sound t3 (by decide) hu Nat.one_pos (by simpa using h3 : 1 * 3^H ≤ _)
  have cap : p^a*(N*P*p^5) < 2*10^21 := by
    have := Nat.mul_lt_mul_of_pos_left budget (by decide : 0 < (2 : ℕ))
    refine lt_of_eq_of_lt ?_ this
    unfold factor M N P
    rw [pow_add 3 H 2, pow_succ 7, pow_succ 11, pow_succ d, pow_succ m]
    ring
  have capm : m^v*(N*m^6) < 2*10^21 := by
    refine lt_of_le_of_lt ?_ cap
    have hm : N*P*m^5 ≤ N*P*p^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mp.le 5)
    refine le_trans ?_ (hm.trans (Nat.le_mul_of_pos_left _ (pow_pos kp a)))
    unfold P
    exact le_of_eq (by ring)
  have lowm := (Nat.le_mul_of_pos_left _ (pow_pos mp0 v)).trans_lt capm
  have lowp := (Nat.le_mul_of_pos_left _ (pow_pos kp a)).trans_lt cap
  have b1 : S*(A*B*geom q (j+1)*y) = N*(P*Q*q^(j+1)*x)+z := by simpa only [mul_assoc] using eq
  have b2 : S*A*(B*geom q (j+1)*y) = N*P*(Q*q^(j+1)*x)+z := by simpa only [mul_assoc] using eq
  have b3 : S*A*B*(geom q (j+1)*y) = N*P*Q*(q^(j+1)*x)+z := by simpa only [mul_assoc] using eq
  have one : afterOne N S d = true := t4
  simp only [afterOne,Bool.or_eq_true,decide_eq_true_eq] at one
  have one := one.resolve_left (fun h => h.elim (not_le.mpr udef) (cut_sound hz b1))
  have t5 := List.all_eq_true.mp one m hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t5
  have t5 := t5.resolve_left (fun h => h.elim (not_not.mpr dm) (not_le.mpr lowm))
  have km : 1*m^v ≤ (2*10^21-1)/(N*m^6) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < N*m^6)).mpr
    rw [one_mul]; omega
  obtain ⟨two,_⟩ := scan_sound t5 mp0 vu Nat.one_pos km
  change afterTwo (N*P) (S*A) m = true at two
  simp only [afterTwo,Bool.or_eq_true,decide_eq_true_eq] at two
  have two := two.resolve_left (fun h => h.elim (not_le.mpr vdef) (cut_sound hz b2))
  have t6 := List.all_eq_true.mp two p hp
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t6
  have t6 := t6.resolve_left (fun h => h.elim (fun hh => hh.elim (not_not.mpr relevant) (not_not.mpr mp)) (not_le.mpr lowp))
  have kp' : 1*p^a ≤ (2*10^21-1)/(N*P*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold P; positivity : 0 < N*P*p^5)).mpr
    rw [one_mul]; omega
  obtain ⟨three,_⟩ := scan_sound t6 kp au Nat.one_pos kp'
  simp only [Bool.or_eq_true,decide_eq_true_eq] at three
  have tests := three.resolve_left (fun h => h.elim (not_le.mpr defic) (cut_sound hz b3))
  have hs : 0 < S*A*B := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold S A B
    repeat' first | apply Nat.mul_pos | exact pos ..
  exact checkGap_sound (List.all_eq_true.mp tests z hz) hs defic sz eq deq ql pq qr hq hr qu ru ju rat
    (by rw [← cmp,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; exact cx) rd rd' ratq rx

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {d m p : ℕ} (dd : d.Prime) (dl : 19 ≤ d) (dm : d < m)
    (hm : m.Prime) (pp : p.Prime) (mp : m < p) (H e f u v a : ℕ) :
    ∑ x ∈ (core m p d H e f u v a).divisors, x = sigma m p d H e f u v a := by
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)*11^(f+1)*d^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes dd pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)*11^(f+1)*d^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes dd hm).mpr dm.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)*11^(f+1)) (d^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime dd dl (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)*7^(e+1)) (11^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(H+2)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 11), geom_eq dd,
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
    (hfixed : H < 1) (relevant : m ≠ 31 ∨ p = 67) (md : d ∈ first) (dmin : 19 ≤ d) (ml : 31 ≤ m) (dd : d.Prime) (dm : d < m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core m p d H e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have dl : 19 ≤ d := by omega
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
  have qmin : 41 ≤ q := advance (38,41) (by simp) q (by omega) hq
  have rmin : 43 ≤ r := advance (42,43) (by simp) r (by omega) hr
  have smin : 47 ≤ s := advance (44,47) (by simp) s (by omega) hs
  have tmin : 53 ≤ t := advance (48,53) (by simp) t (by omega) ht
  let k := factor m p d H e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*d*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 H 2,pow_succ 7, pow_succ 11, pow_succ d, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M dmin) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) qmin) rmin) smin
  have ku : k ≤ 15078000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low tmin)).trans_lt bound
    change 693*19*31*37*41*43*47*53*k < 10^21 at this
    omega
  have tu : t ≤ 800000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 693*19*31*37*41*43*47*t < 10^21 at this
    omega
  have qu : q ≤ 2853 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 2853 ≤ q)) (by omega : 2853 ≤ r))
      (by omega : 2853 ≤ s)) (by omega : 2853 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 11733 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) (by omega : 11733 ≤ r))
      (by omega : 11733 ≤ s)) (by omega : 11733 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have su : s ≤ 193800 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) qmin) rmin) (by omega : 193800 ≤ s))
      (by omega : 193800 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have du : d < 20 := (by decide : ∀ i ∈ first, i < 20) d md
  have mu : m < 651 := by
    by_contra! h
    have low := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) dmin) (by omega : 651 ≤ m)) (by omega : 651 ≤ p)) (by omega : 651 ≤ q)) (by omega : 651 ≤ r)) (by omega : 651 ≤ s)) (by omega : 651 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd low (by decide)
  have pu : p < 1197 := by
    by_contra! h
    have low := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) dmin) ml) (by omega : 1197 ≤ p)) (by omega : 1197 ≤ q)) (by omega : 1197 ≤ r)) (by omega : 1197 ≤ s)) (by omega : 1197 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd low (by decide)
  have p5 : M*d*m*p^5 ≤ M*d*m*p*q*r*s*t := by
    rw [show M*d*m*p^5 = M*d*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core m p d H e f u v a).Coprime w := by
    intro w hv pv
    have C := (((coprime_base hv (by omega)).mul_left ((Nat.coprime_primes dd hv).mpr (by omega))).mul_left ((Nat.coprime_primes hm hv).mpr (by omega))).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^2*7*11*d*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have lo : z+1 ∉ holes := by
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
    have mm := prime_lists.1 m (List.mem_range.mpr mu) ml hm
    have pm := prime_lists.2 p (List.mem_range.mpr pu) hl pp
    have rd : r ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (Nat.succ_ne_zero l)) _) _
    refine gaps hfixed relevant md mm pm dmin dm ml mp hl budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr (by omega) qu ru (by omega)
      (ratio r le_rfl) cp rd ?_ (ratio q qr.le) rx
    by_cases h : l = 0
    · right
      subst l
      have e : geom r (0+1) = r+1 := by simp [geom,add_comm]
      unfold y
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    left
    have h2 : 2 ≤ l+1 := by omega
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h2) _) _, ?_⟩
    by_cases h3 : 3 ≤ l+1
    · exact Or.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r h3) _) _)
    right
    unfold y
    rw [show l+1 = 2 by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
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
  have block := blocks du dd dmin dm hm ml mp pp hq hr hs ht hl pq qr rs st (by omega) (by omega) (by omega) mu pu qu ru su tu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 7 ≤ z+1
    · rw [nk]
      exact lift_blocks kp ku le_rfl bl block large hi
    refine tiny ?_ (by unfold n core; positivity) (by omega) lo
    rw [nk]
    rw [show d = 19 by omega] at dv ⊢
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

private theorem finish {e f u m v p a : ℕ} (ml : 31 ≤ m) (hm : m.Prime)
    (mp : m < p) (hp : p.Prime) (relevant : m ≠ 31 ∨ p = 67)
    (ys : List (ℕ × ℕ)) (len : ys.length = 4)
    (rest : ys.foldr (fun x w cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
      0 < x.2 ∧ w (x.1+2)) (fun _ : ℕ => True) (p+2)) :
    let n := (([(3,2),(7,e+1),(11,f+1),(19,u+1),(m,v+1),(p,a+1)] ++ ys).map fun (p,e) => p^e).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at rest
  obtain ⟨ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := rest
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := 19) (H := 0) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    (by decide) relevant (by decide) (by decide) ml (by decide) (by omega) hm mp hp hq hr hs ht
    (by omega) (by omega) (by omega) (by omega)

end OMA.ElevenNineteenHigh
open OMA.ElevenNineteenHigh

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  constructor
  · intro xs ys h _
    obtain ⟨hx,hy,len⟩ := h
    obtain ⟨⟨d3,a3⟩,xs₃,hfit,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp hx
    have dp : 3 = d3 := hfit.2.1
    have ae : 2 = a3 := hfit.2.2.2 rfl
    subst d3 a3
    obtain ⟨e,xs₂,rfl,h₂⟩ := free_slot h₃
    obtain ⟨f,xs₁,rfl,h₁⟩ := free_slot h₂
    obtain ⟨u,xs₀,rfl,h₀⟩ := free_slot h₁
    obtain rfl := List.forall₂_nil_left_iff.mp h₀
    obtain ⟨⟨m,iv⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len
    obtain ⟨⟨p,ip⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
    simp only [List.foldr_cons] at hy
    obtain ⟨ml,_,hm,_,iv0,mp,_,hp,_,ip0,rest⟩ := hy
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iv0.ne'
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip0.ne'
    exact finish (e := e) (f := f) (u := u) (v := v) (a := a)
      (by omega) hm (by omega) hp (.inl (by omega)) ys₄ len₄ rest
  · intro xs ys h _
    obtain ⟨hx,hy,len⟩ := h
    obtain ⟨⟨d3,a3⟩,xs₅,hfit,h₅,rfl⟩ := List.forall₂_cons_left_iff.mp hx
    have dp : 3 = d3 := hfit.2.1
    have ae : 2 = a3 := hfit.2.2.2 rfl
    subst d3 a3
    obtain ⟨⟨d7,a7⟩,xs₄,hfit,h₄,rfl⟩ := List.forall₂_cons_left_iff.mp h₅
    have dp : 7 = d7 := hfit.2.1
    have ae : 1 = a7 := hfit.2.2.2 rfl
    subst d7 a7
    obtain ⟨f,xs₃,rfl,h₃⟩ := free_slot h₄
    obtain ⟨u,xs₂,rfl,h₂⟩ := free_slot h₃
    obtain ⟨v,xs₁,rfl,h₁⟩ := free_slot h₂
    obtain ⟨a,xs₀,rfl,h₀⟩ := free_slot h₁
    obtain rfl := List.forall₂_nil_left_iff.mp h₀
    exact finish (e := 0) (f := f) (u := u) (m := 31) (v := v) (p := 67) (a := a)
      le_rfl (by decide) (by decide) (by decide +kernel) (.inr rfl) ys len hy
