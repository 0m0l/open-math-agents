import OMAReductions.R_oeis_a054906_R2

/-!
# A uniform comparison up to a first prime of 3307

Credit: @rongou

Every positive divisor of x is small or complementary to a small divisor.
For x below 3307 the smaller of a divisor pair is at most 57. Summing both
members gives an upper bound even for squares, where the central divisor
is counted twice. An integer certificate for these 3307 possible starts
bounds the square comparison from the parent reduction. The largest gap
bound is attained at x=3240, whose proper divisors sum to 7650.
Two explicit large-index values are certified below by Lucas tests and
proper divisors of every rejected smaller prime-pair candidate.
-/

namespace OMA.FirstGapCutoff

open OMA.S_oeis_a054906 OMA.R_oeis_a054906_R2

theorem envelope_criterion {p n : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : (p + 2*n).Prime)
    (hb : ∀ x : ℕ, 1 < x → x < p → ¬x.Prime →
      ((∑ d ∈ x.properDivisors, d) - 1)^2 < x + 2*n ∧ (x-x.totient)^2 < x + 2*n) :
    aSigma n = aPrime n ∧ aPhi n = aPrime n := by
  apply from_collisions hn
  · intro x hx hxp _ _ hsize _
    by_cases h : x < p
    · exact False.elim ((hb x hx h hxp).1.not_ge hsize)
    · exact ⟨p, lt_of_le_of_ne (by omega) (fun he => hxp (he ▸ hp)), hp, hq⟩
  · intro x hx hxp _ _ hsize _
    by_cases h : x < p
    · exact False.elim ((hb x hx h hxp).2.not_ge hsize)
    · exact ⟨p, lt_of_le_of_ne (by omega) (fun he => hxp (he ▸ hp)), hp, hq⟩

def smallDivisors (x : ℕ) : Finset ℕ :=
  (Finset.range 58).filter fun d => d*d ≤ x ∧ x % d = 0

def pairSum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => pairSum x d + if d*d ≤ x ∧ x % d = 0 then d + x/d else 0

theorem pairSum_eq (x k : ℕ) : pairSum x k =
    ∑ d ∈ (Finset.range k).filter (fun d => d*d ≤ x ∧ x % d = 0), (d + x/d) := by
  induction k with
  | zero => simp [pairSum]
  | succ k ih =>
    rw [pairSum, Finset.sum_filter, Finset.sum_range_succ]
    rw [Finset.sum_filter] at ih
    rw [ih]

theorem pairSum_upper {x : ℕ} (hx : 0 < x) (hlim : x < 3307) :
    ∑ d ∈ x.divisors, d ≤ pairSum x 58 := by
  let t := smallDivisors x
  have hmem {d : ℕ} (hd : d ∣ x) (hle : d*d ≤ x) : d ∈ t := by
    have hh : d < 58 := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hle, Nat.mod_eq_zero_of_dvd hd⟩
  have hsub : x.divisors ⊆ t ∪ t.image (fun d => x / d) := by
    intro d hd
    have hdx := Nat.dvd_of_mem_divisors hd
    have hpos := Nat.pos_of_mem_divisors hd
    let m := x / d
    have heq : d*m = x := Nat.mul_div_cancel' hdx
    by_cases h : d ≤ m
    · exact Finset.mem_union_left _ (hmem hdx (heq ▸ Nat.mul_le_mul_left d h))
    · have hmx : m ∣ x := heq ▸ dvd_mul_left _ _
      have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hx hdx) hpos
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨m, hmem hmx (by nlinarith), ?_⟩
      calc x / m = (d * m) / m := by rw [heq]
           _ = d := Nat.mul_div_cancel d hmpos
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub (fun _ _ _ => Nat.zero_le _)
  have hsplit := Finset.sum_union_inter (s₁ := t) (s₂ := t.image (fun d => x/d)) (f := fun d : ℕ => d)
  have hi : (∑ q ∈ t.image (fun d => x/d), q) = ∑ d ∈ t, x/d := by
    apply Finset.sum_image
    intro d hd e he h
    have hd' := (Finset.mem_filter.mp (show d ∈ smallDivisors x from hd)).2.2
    have he' := (Finset.mem_filter.mp (show e ∈ smallDivisors x from he)).2.2
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hx.ne' (Nat.dvd_of_mod_eq_zero hd') (Nat.dvd_of_mod_eq_zero he')).mp h
  rw [pairSum_eq, Finset.sum_add_distrib]
  change _ ≤ (∑ d ∈ t, d) + ∑ d ∈ t, x/d
  rw [hi] at hsplit
  omega

def envelopeSweep (bound : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, len + 1 =>
    decide ((pairSum x 58 - x - 1)^2 ≤ bound + x) && envelopeSweep bound (x+1) len

theorem envelopeSweep_sound {bound len lo : ℕ} (h : envelopeSweep bound lo len = true)
    {x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + len) :
    (pairSum x 58 - x - 1)^2 ≤ bound + x := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    rw [envelopeSweep, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hh : x = lo
    · simpa only [hh] using h.1
    · exact ih h.2 (by omega) (by omega)

theorem envelope_0 : envelopeSweep 58503961 0 128 = true := by decide +kernel

theorem envelope_128 : envelopeSweep 58503961 128 128 = true := by decide +kernel

theorem envelope_256 : envelopeSweep 58503961 256 128 = true := by decide +kernel

theorem envelope_384 : envelopeSweep 58503961 384 128 = true := by decide +kernel

theorem envelope_512 : envelopeSweep 58503961 512 128 = true := by decide +kernel

theorem envelope_640 : envelopeSweep 58503961 640 128 = true := by decide +kernel

theorem envelope_768 : envelopeSweep 58503961 768 128 = true := by decide +kernel

theorem envelope_896 : envelopeSweep 58503961 896 128 = true := by decide +kernel

theorem envelope_1024 : envelopeSweep 58503961 1024 128 = true := by decide +kernel

theorem envelope_1152 : envelopeSweep 58503961 1152 128 = true := by decide +kernel

theorem envelope_1280 : envelopeSweep 58503961 1280 128 = true := by decide +kernel

theorem envelope_1408 : envelopeSweep 58503961 1408 128 = true := by decide +kernel

theorem envelope_1536 : envelopeSweep 58503961 1536 128 = true := by decide +kernel

theorem envelope_1664 : envelopeSweep 58503961 1664 128 = true := by decide +kernel

theorem envelope_1792 : envelopeSweep 58503961 1792 128 = true := by decide +kernel

theorem envelope_1920 : envelopeSweep 58503961 1920 128 = true := by decide +kernel

theorem envelope_2048 : envelopeSweep 58503961 2048 128 = true := by decide +kernel

theorem envelope_2176 : envelopeSweep 58503961 2176 128 = true := by decide +kernel

theorem envelope_2304 : envelopeSweep 58503961 2304 128 = true := by decide +kernel

theorem envelope_2432 : envelopeSweep 58503961 2432 128 = true := by decide +kernel

theorem envelope_2560 : envelopeSweep 58503961 2560 128 = true := by decide +kernel

theorem envelope_2688 : envelopeSweep 58503961 2688 128 = true := by decide +kernel

theorem envelope_2816 : envelopeSweep 58503961 2816 128 = true := by decide +kernel

theorem envelope_2944 : envelopeSweep 58503961 2944 128 = true := by decide +kernel

theorem envelope_3072 : envelopeSweep 58503961 3072 128 = true := by decide +kernel

theorem envelope_3200 : envelopeSweep 58503961 3200 107 = true := by decide +kernel

theorem arithmetic_bound {x : ℕ} (hx : 0 < x) (hlim : x < 3307) :
    ((∑ d ∈ x.properDivisors, d) - 1)^2 ≤ 58503961 + x := by
  have check (b : ℕ) (hb : b < 26) : envelopeSweep 58503961 (128*b) (min 128 (3307-128*b)) = true := by
    interval_cases b
    · exact envelope_0
    · exact envelope_128
    · exact envelope_256
    · exact envelope_384
    · exact envelope_512
    · exact envelope_640
    · exact envelope_768
    · exact envelope_896
    · exact envelope_1024
    · exact envelope_1152
    · exact envelope_1280
    · exact envelope_1408
    · exact envelope_1536
    · exact envelope_1664
    · exact envelope_1792
    · exact envelope_1920
    · exact envelope_2048
    · exact envelope_2176
    · exact envelope_2304
    · exact envelope_2432
    · exact envelope_2560
    · exact envelope_2688
    · exact envelope_2816
    · exact envelope_2944
    · exact envelope_3072
    · exact envelope_3200
  let b := x / 128
  have hb : b < 26 := by dsimp [b]; omega
  have hlo : 128*b ≤ x := by dsimp [b]; omega
  have hhi : x < 128*b + min 128 (3307-128*b) := by dsimp [b]; omega
  have hsum := pairSum_upper hx hlim
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  exact (Nat.pow_le_pow_left (by omega) 2).trans (envelopeSweep_sound (check b hb) hlo hhi)

theorem cutoff_3307 {n p : ℕ} (hn : 29251980 < n) (hple : p ≤ 3307)
    (hp : p.Prime) (hq : (p + 2*n).Prime) :
    aSigma n = aPrime n ∧ aPhi n = aPrime n := by
  apply envelope_criterion (by omega) hp hq
  intro x hx hxp _
  have hcert := arithmetic_bound (x := x) (by omega) (by omega)
  have hx2 : (x - x.totient) ^ 2 ≤ 3307 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  constructor <;> omega

/-- Binary exponentiation in the residue ring, following the certified Lucas
calculation in the project proof for A072849. -/
private def binaryPower {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, _ => 1
  | fuel+1, e =>
    let b := binaryPower a fuel (e/2)
    if e%2=0 then b*b else b*b*a

private theorem binaryPower_eq {n : ℕ} (a : ZMod n) (f e : ℕ) (h : e < 2^f) :
    binaryPower a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, binaryPower]
  | succ f ih =>
    rw [binaryPower, ih _ (by rw [pow_succ] at h; omega), ←pow_add]
    split <;> rename_i he
    · congr 1; omega
    · rw [←pow_succ]; congr 1; omega

private theorem lucas_certificate {p : ℕ} (g : ℕ) (fs : List ℕ) (hp : p-1 < 2^48)
    (hprod : fs.prod = p-1) (hfs : ∀ q ∈ fs, Nat.Prime q)
    (hfull : binaryPower (g : ZMod p) 48 (p-1) = 1)
    (hshort : fs.all (fun q => decide (binaryPower (g : ZMod p) 48 ((p-1)/q) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (g : ZMod p) (by rwa [← binaryPower_eq _ 48 _ hp])
  intro q hq hqd
  have hmem : q ∈ fs := by
    apply mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    · exact fun b hb => Nat.prime_iff.mp (hfs b hb)
    · rwa [hprod]
  have h := of_decide_eq_true (List.all_eq_true.mp hshort q hmem)
  rwa [binaryPower_eq _ 48 _ ((Nat.div_le_self _ _).trans_lt hp)] at h

def blocked (n divisorProduct x : ℕ) : Bool :=
  (decide (x ≤ 57) && decide (¬x.Prime)) ||
  (decide (57 < x) && decide (¬x.Coprime (Nat.factorial 57))) ||
  let g := (x+2*n).gcd divisorProduct
  decide (1 < g ∧ g < x+2*n)

theorem blocked_no_pair {n D x : ℕ} (h : blocked n D x = true)
    (hp : x.Prime) : ¬(x+2*n).Prime := by
  intro hq
  simp only [blocked, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨_, hn⟩ | ⟨hh, hn⟩) | ⟨h1, h2⟩
  · exact hn hp
  · exact hn (hp.coprime_factorial_of_lt hh)
  · have he := (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left (x+2*n) D)
    omega

def screen (n D : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, len + 1 => blocked n D x && screen n D (x+1) len

theorem screen_sound {n D x lo len : ℕ} (h : screen n D lo len = true)
    (hl : lo ≤ x) (hh : x < lo+len) : blocked n D x = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    rw [screen, Bool.and_eq_true] at h
    by_cases he : x = lo
    · simpa only [he] using h.1
    · exact ih h.2 (by omega) (by omega)

-- Factorizations of the two prime predecessors and their recursive Lucas certificates.

private theorem cert_304266191 : Nat.Prime 304266191 := by
  apply lucas_certificate 13 [2, 5, 19, 73, 21937] (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num1

private theorem cert_3651194293 : Nat.Prime 3651194293 := by
  apply lucas_certificate 2 [2, 2, 3, 304266191] (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact cert_304266191 | norm_num1

private theorem cert_496562423849 : Nat.Prime 496562423849 := by
  apply lucas_certificate 3 [2, 2, 2, 17, 3651194293] (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact cert_3651194293 | norm_num1

private theorem cert_230203 : Nat.Prime 230203 := by
  apply lucas_certificate 2 [2, 3, 3, 3, 3, 7, 7, 29] (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num1

private theorem cert_16114211 : Nat.Prime 16114211 := by
  apply lucas_certificate 2 [2, 5, 7, 230203] (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact cert_230203 | norm_num1

private theorem cert_1009523090729 : Nat.Prime 1009523090729 := by
  apply lucas_certificate 3 [2, 2, 2, 41, 191, 16114211] (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact cert_16114211 | norm_num1

/-- A product of proper factors blocks every smaller prime pair at this index. -/
private def mask_248281210271 : ℕ := 1643109626006483705789392825778116345445180612333386924863556327916732715506789682844550645279032991778820829553543888694443908715197617037083690609344135615729872774825350469445510899783880309286181741736146658263588182879627207421725673545971250428090

set_option maxRecDepth 9000 in
private theorem screen_248281210271 : screen 248281210271 mask_248281210271 0 3307 = true := by decide +kernel

theorem least_prime_248281210271 : aPrime 248281210271 = 3307 := by
  have hmin : IsLeast {q : ℕ | q.Prime ∧ (q + 2*248281210271).Prime} 3307 := by
    refine ⟨⟨by norm_num1, cert_496562423849⟩, ?_⟩
    rintro q ⟨hp, hq⟩
    by_contra! hh
    exact blocked_no_pair (screen_sound screen_248281210271 (Nat.zero_le q) hh) hp hq
  exact hmin.csInf_eq

/-- A product of proper factors blocks every smaller prime pair at this index. -/
private def mask_504761543939 : ℕ := 6292285244013053581006820286260857052227386552874215003556654070264957536591211803089081302518541675317238797346727260790341477904027792027388323657903639648467909809021153376210031587050792768187204794667276189843966430

set_option maxRecDepth 9000 in
private theorem screen_504761543939 : screen 504761543939 mask_504761543939 0 2851 = true := by decide +kernel

theorem least_prime_504761543939 : aPrime 504761543939 = 2851 := by
  have hmin : IsLeast {q : ℕ | q.Prime ∧ (q + 2*504761543939).Prime} 2851 := by
    refine ⟨⟨by norm_num1, cert_1009523090729⟩, ?_⟩
    rintro q ⟨hp, hq⟩
    by_contra! hh
    exact blocked_no_pair (screen_sound screen_504761543939 (Nat.zero_le q) hh) hp hq
  exact hmin.csInf_eq

/-- All three least starts at index 248281210271. -/
theorem common_248281210271 :
    aSigma 248281210271 = 3307 ∧ aPhi 248281210271 = 3307 ∧ aPrime 248281210271 = 3307 := by
  have h := cutoff_3307 (n := 248281210271) (p := 3307) (by decide) (by decide)
    (by norm_num1) cert_496562423849
  have hp := least_prime_248281210271
  exact ⟨h.1.trans hp, h.2.trans hp, hp⟩

/-- All three least starts at index 504761543939. -/
theorem common_504761543939 :
    aSigma 504761543939 = 2851 ∧ aPhi 504761543939 = 2851 ∧ aPrime 504761543939 = 2851 := by
  have h := cutoff_3307 (n := 504761543939) (p := 2851) (by decide) (by decide)
    (by norm_num1) cert_1009523090729
  have hp := least_prime_504761543939
  exact ⟨h.1.trans hp, h.2.trans hp, hp⟩

end OMA.FirstGapCutoff

theorem OMA.solution : OMA.R_oeis_a054906_R2.H2 := by
  intro n hn h
  obtain ⟨p, hp, hpr, hq⟩ := h
  exact OMA.FirstGapCutoff.cutoff_3307 hn hp hpr hq
