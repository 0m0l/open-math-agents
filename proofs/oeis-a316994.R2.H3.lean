import OMAReductions.R_oeis_a316994_R2

/-!
# A316994 — Excluding every fixed shift of at least two bits

We prove that the running sum eventually dominates every fixed multiple
of the next choice. We only need the greedy rule for prefix candidates.
The last argument specializes this estimate to an arbitrary fixed number of trailing bits.

The stock and transport lemmas below are from the accepted A316994 proof
(originally PR #198341, Apache-2.0). For the dyadic comparison see also
the related R1 argument in PR #279751. Here the scale index is prescribed
in advance. At scale i we choose the first jump above a threshold and
color it by division by the known width 2^i T. This avoids computing a
logarithm or comparing the binary lengths of two arbitrary sums.
-/

open OMA.S_oeis_a316994 OMA.R_oeis_a316994_R2 Finset Filter

namespace InfixLongerShifts

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/oeis-a316994.lean#L52-L52 (via LTS Wiki)
def stock (a f : ℕ → ℕ) (n : ℕ) := ((range n).filter fun i => f n ≤ a i).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/oeis-a316994.lean#L54-L83 (via LTS Wiki)
theorem conserve {a f : ℕ → ℕ} {n : ℕ} (hf : f n < f (n+1))
    (hp : f n < a n → ∃ i < n, a i = f n) :
    stock a f (n+1) ≤ stock a f n ∧ (stock a f (n+1) = stock a f n →
      ∀ i < n, f n ≤ a i → a i < f (n+1) → a i = f n ∧ f n < a n) := by
  let old := (range n).filter fun i => f n ≤ a i
  let keep := (range n).filter fun i => f (n+1) ≤ a i
  let gone := old \ keep
  have sub : keep ⊆ old := by intro i h; obtain ⟨hr,hl⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hr, by omega⟩
  have part : gone.card + keep.card = old.card := card_sdiff_add_card_eq_card sub
  have cnt : stock a f (n+1) = keep.card + (if f (n+1) ≤ a n then 1 else 0) := by
    by_cases h : f (n+1) ≤ a n <;> simp [stock,keep,range_add_one,filter_insert,h]
  change stock a f (n+1) ≤ old.card ∧ _
  have memgone {i} (hi : i < n) (hl : f n ≤ a i) (hu : a i < f (n+1)) : i ∈ gone := by simp [gone,old,keep,hi,hl, Nat.not_le_of_lt hu]
  by_cases H : f (n+1) ≤ a n
  · rw [if_pos H] at cnt
    obtain ⟨j,hj,ej⟩ := hp (by omega)
    have hjg := memgone hj ej.ge (by omega)
    have pos := card_pos.mpr ⟨j,hjg⟩
    refine ⟨by omega, fun eqn i hi hl hu => ?_⟩
    change stock a f (n+1) = old.card at eqn
    have one : gone.card = 1 := by omega
    obtain ⟨t,ht⟩ := card_eq_one.mp one
    have hig := memgone hi hl hu
    rw [ht,mem_singleton] at hjg hig
    exact ⟨by simpa [hig,hjg] using ej, by omega⟩
  · rw [if_neg H] at cnt
    refine ⟨by omega, fun eqn i hi hl hu => ?_⟩
    change stock a f (n+1) = old.card at eqn
    have pos := card_pos.mpr ⟨i,memgone hi hl hu⟩
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/oeis-a316994.lean#L85-L114 (via LTS Wiki)
theorem transport {a f g : ℕ → ℕ}
    (hg : Monotone g) (hgt : Tendsto g atTop atTop)
    (hstep : ∀ᶠ n in atTop, g n < g (n+1) ∧ (g n < a n → ∃ i < n, a i = g n))
    (hbad : ∀ᶠ n in atTop, f n < a n → ∃ i < n, a i = f n)
    (hlt : ∀ᶠ n in atTop, g n < f n) :
    ∀ᶠ n in atTop, f n < a n → ∃ m ≥ n, g m = f n ∧ g m < a m := by
  classical
  have hc := @conserve a g
  obtain ⟨N,hN⟩ := eventually_atTop.mp hstep
  have he : ∃ n, ∃ j ≥ N, stock a g j = n := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨J,hJ,ej⟩ := Nat.find_spec he
  have anti : Antitone (fun i => stock a g (N+i)) := antitone_nat_of_succ_le (fun i => (@hc (N+i) (hN (N+i) (by omega)).1 (hN _ (by omega)).2).1)
  have eqj {m : ℕ} (hm : J ≤ m) : stock a g m = Nat.find he := by
    apply le_antisymm
    · rw [← ej]; simpa [Nat.add_sub_of_le (show N ≤ m by omega), Nat.add_sub_of_le hJ] using anti (show J-N ≤ m-N by omega)
    · exact Nat.find_min' he ⟨m,by omega,rfl⟩
  filter_upwards [eventually_ge_atTop J, hbad, hlt] with n hn hfn hl hb
  obtain ⟨i,hi,ei⟩ := hfn hb
  obtain ⟨K,hK⟩ := tendsto_atTop_atTop.mp hgt (f n+1)
  have ex : ∃ l, f n < g l := ⟨K,hK K le_rfl⟩
  let l := Nat.find ex
  have lt : f n < g l := Nat.find_spec ex
  have nl : n < l := by by_contra! hz; have := hg hz; omega
  let m := l-1
  have mn : n ≤ m := by dsimp [m]; omega
  have ml : m+1=l := by dsimp [m]; omega
  have low : g m ≤ f n := Nat.le_of_not_gt (Nat.find_min ex (show m < l by omega))
  have cc := (@hc m (hN m (by omega)).1 (hN m (by omega)).2).2
    ((eqj (m := m+1) (by omega)).trans (eqj (m := m) (by omega)).symm) i (by omega) (by omega) (by rwa [ml,ei])
  exact ⟨m,mn,cc.1.symm.trans ei,cc.2⟩

private noncomputable abbrev S (n : ℕ) := (terms n).sum
private noncomputable abbrev X (n : ℕ) := next (terms n)
private noncomputable abbrev F (d n : ℕ) := S n / d

/-- For a denominator one less than a power of two, the quotient is
a binary prefix of the sum after adding that quotient. -/
private lemma used {d n : ℕ} (hd : 0 < d) (mask : ∃ k : ℕ, d + 1 = 2 ^ k)
    (large : 2 < F d n) (jump : F d n < X n) : ∃ i < n, X i = F d n := by
  obtain ⟨k, hk⟩ := mask
  have dig : Nat.digits 2 (F d n) <:+ Nat.digits 2 (S n + F d n) := by
    apply (suffix_iff (by omega : 0 < F d n)).2
    refine ⟨k, ?_⟩
    rw [← hk]
    have he : d * F d n + S n % d = S n := Nat.div_add_mod _ _
    have hr := Nat.mod_lt (S n) hd
    apply Nat.div_eq_of_lt_le
    · nlinarith only [he, Nat.zero_le (S n % d)]
    · nlinarith only [he, hr]
  have hm : F d n ∈ terms n := by
    by_contra h
    exact jump.not_ge ((step_spec n).2.2.2 _ (by omega) h dig.isInfix)
  exact (mem_terms.mp hm).resolve_left (by omega)

private lemma floor_large {d : ℕ} (hd : 0 < d) :
    Tendsto (F d) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*d)] with n hn
  exact (Nat.le_div_iff_mul_le hd).2 (hn.trans (strict_sum.id_le n))

/-- Once the stocks have stabilized, a blocked prefix at d reappears
as a prefix candidate at any fixed larger mask e. -/
private lemma later {d e : ℕ} (hd : 0 < d) (he : d < e)
    (md : ∃ k : ℕ, d + 1 = 2 ^ k) (me : ∃ k : ℕ, e + 1 = 2 ^ k) :
    ∃ N, ∀ n ≥ N, F d n < X n → ∃ m, F e m = F d n := by
  have ep := hd.trans he
  have mono : Monotone (F e) := fun _ _ h => Nat.div_le_div_right (strict_sum.monotone h)
  have hstep : ∀ᶠ n in atTop, F e n < F e (n+1) ∧
      (F e n < X n → ∃ i < n, X i = F e n) := by
    filter_upwards [tendsto_atTop.1 next_injective.nat_tendsto_atTop e,
      tendsto_atTop.1 (floor_large ep) 3] with n hn hv
    refine ⟨?_, used ep me hv⟩
    have h := Nat.div_le_div_right (c := e) (Nat.add_le_add_left hn (S n))
    rw [Nat.add_div_right _ ep] at h
    change S n / e < (terms (n+1)).sum / e
    rw [sum_succ]
    exact h
  have hb : ∀ᶠ n in atTop, F d n < X n → ∃ i < n, X i = F d n :=
    (tendsto_atTop.1 (floor_large hd) 3).mono fun _ hv => used hd md hv
  have hlt : ∀ᶠ n in atTop, F e n < F d n := by
    filter_upwards [tendsto_atTop.1 (floor_large hd) e] with n hn
    apply (Nat.div_lt_iff_lt_mul ep).2
    have h : S n < (F d n + 1) * d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
    nlinarith only [h, hn, he, Nat.mul_le_mul_left (F d n) (show d + 1 ≤ e from he)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (transport mono (floor_large ep) hstep hb hlt)
  exact ⟨N, fun n hn hj => by
    obtain ⟨m, _, hm, _⟩ := hN n hn hj
    exact ⟨m, hm⟩⟩

/-- The first jump past R cannot reach aR. Otherwise its prefix would
itself have been chosen at a prior jump already past R. -/
private lemma window {a : ℕ} (ha : 0 < a) (ma : ∃ k : ℕ, a + 1 = 2 ^ k)
    (freq : ∀ N, ∃ n ≥ N, S n < a * X n) (R : ℕ) (hR : a ≤ R)
    (h2 : 2 < R) (h0 : X 0 < R) :
    ∃ n, R ≤ S n ∧ S n < a * R ∧ S n < a * X n := by
  classical
  have ex : ∃ n, R ≤ S n ∧ S n < a * X n := by
    obtain ⟨n, hn, hj⟩ := freq R
    exact ⟨n, hn.trans (strict_sum.id_le n), hj⟩
  let n := Nat.find ex
  obtain ⟨hn, hj⟩ := Nat.find_spec ex
  refine ⟨n, hn, ?_, hj⟩
  by_contra! h
  have hv : R ≤ F a n := (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm])
  have hu : F a n < X n := (Nat.div_lt_iff_lt_mul ha).2 (by rw [mul_comm]; exact hj)
  obtain ⟨i, hi, hev⟩ := used ha ma (h2.trans_le hv) hu
  have hxi : R ≤ X i := hev.symm ▸ hv
  have ip : 1 ≤ i := by
    by_contra! hle
    rw [show i = 0 by omega] at hxi
    omega
  have hsum : S i + X i ≤ S n := outside (strict_sum hi)
  have hdiv : S n < (X i + 1) * a :=
    (Nat.div_lt_iff_lt_mul ha).1 (by rw [hev]; exact Nat.lt_succ_self _)
  apply Nat.find_min ex hi
  exact ⟨hxi.trans (next_le_sum ip), by nlinarith only [hsum, hdiv, hxi, hR]⟩

/-- Pigeonhole on the first J+1 scales, with an ordered pair of indices. -/
private lemma repeat_color (J : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < J) :
    ∃ i j, i < j ∧ j ≤ J ∧ c i = c j := by
  have h : (range J).card < (range (J+1)).card := by simp
  obtain ⟨i, hi, j, hj, ne, e⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to h (f := c) (fun x _ => mem_range.mpr (hc x))
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · exact ⟨i, j, hlt, Nat.le_of_lt_succ (mem_range.mp hj), e⟩
  · exact ⟨j, i, hgt, Nat.le_of_lt_succ (mem_range.mp hi), e.symm⟩

private lemma close_sums {E t u w : ℕ} (hE : 0 < E) (ht : 0 < t)
    (hc : u / E = w / (t * E)) :
    w < t * u + t * E ∧ t * u < w + t * E := by
  let c := u / E
  have u₁ : c * E ≤ u := Nat.div_mul_le_self _ _
  have u₂ : u < (c + 1) * E := (Nat.div_lt_iff_lt_mul hE).1 (Nat.lt_succ_self _)
  have w₁ : c * (t * E) ≤ w := by dsimp [c]; rw [hc]; exact Nat.div_mul_le_self _ _
  have w₂ : w < (c + 1) * (t * E) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos ht hE)).1 (by rw [← hc]; exact Nat.lt_succ_self _)
  exact ⟨by nlinarith only [w₂, Nat.mul_le_mul_left t u₁],
    by nlinarith only [w₁, Nat.mul_lt_mul_of_pos_left u₂ ht]⟩

/-- A transported quotient v would put a partial sum z inside a single
step starting at w. For this estimate we take the quotient one bit
deeper than the jumps, so the step at w has room for the rounding error. -/
private lemma inside {a d e E t u w z y : ℕ}
    (ha : 0 < a) (hd : d = 2*a + 1) (he : e + 1 = t * (d+1))
    (hE : d+1 ≤ E) (ht : 2 ≤ t) (hu : 8 * d * E ≤ u)
    (hc : u / E = w / (t*E)) (hj : w < a * y) (hz : z / e = u / d) :
    w < z ∧ z < w + y := by
  let v := u / d
  have dp : 0 < d := by omega
  have tp : 0 < t := by omega
  have ep : 0 < e := by nlinarith
  have hv : 8 * E ≤ v := (Nat.le_div_iff_mul_le dp).2 (by nlinarith only [hu])
  have u₁ : v * d ≤ u := Nat.div_mul_le_self _ _
  have u₂ : u < (v + 1) * d := (Nat.div_lt_iff_lt_mul dp).1 (Nat.lt_succ_self _)
  have z₁ : v * e ≤ z := by dsimp [v]; rw [← hz]; exact Nat.div_mul_le_self _ _
  have z₂ : z < (v + 1) * e :=
    (Nat.div_lt_iff_lt_mul ep).1 (by rw [hz]; exact Nat.lt_succ_self _)
  obtain ⟨w₁, w₂⟩ := close_sums (by omega) tp hc
  have td := Nat.mul_le_mul_left t hE
  have tv := Nat.mul_le_mul_left t hv
  have ve := congrArg (v * ·) he
  have vy : 2 * t * v < y := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
    nlinarith only [hj, w₂, Nat.mul_le_mul_left t u₁, congrArg (t * v * ·) hd,
      Nat.mul_le_mul_left t (show E ≤ v by omega)]
  constructor
  · nlinarith only [w₁, z₁, ve, td, tv, Nat.mul_le_mul_right v ht,
      Nat.mul_lt_mul_of_pos_left u₂ tp]
  · nlinarith only [w₂, z₂, ve, he, td, tv, vy, Nat.mul_le_mul_left t u₁, Nat.zero_le v]

/-- At a fixed mask a only finitely many jumps can occur. Compare
J+1 multiplicative windows using J possible normalized quotients. -/
private lemma stable {a : ℕ} (ha : 0 < a) (ma : ∃ k : ℕ, a + 1 = 2 ^ k) :
    ∃ N, ∀ n ≥ N, a * X n ≤ S n := by
  by_contra! freq
  let d := 2 * a + 1
  have dp : 0 < d := by omega
  have md : ∃ k : ℕ, d + 1 = 2 ^ k := by
    obtain ⟨k, hk⟩ := ma
    refine ⟨k+1, ?_⟩
    rw [pow_succ, ← hk]
    dsimp [d]
    ring
  let e (r : ℕ) := 2 ^ r * (d + 1) - 1
  have he (r : ℕ) : e r + 1 = 2 ^ r * (d + 1) :=
    Nat.sub_add_cancel (by have := Nat.two_pow_pos r; exact Nat.mul_pos this (by omega))
  let J := a * (8 * d)
  let P (r n : ℕ) := 0 < r → F d n < X n → ∃ m, F (e r) m = F d n
  have laws (r : ℕ) (_ : r ≤ J) : ∃ N, ∀ n ≥ N, P r n := by
    by_cases hr : 0 < r
    · have hde : d < e r := by
        have hp := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hr.ne'
        nlinarith only [hp, he r, Nat.mul_le_mul_right (d+1) (show 2 ≤ 2 ^ r from hp),
          Nat.zero_le d]
      have me : ∃ k : ℕ, e r + 1 = 2 ^ k := by
        obtain ⟨k, hk⟩ := md
        exact ⟨r+k, by rw [he, hk, pow_add]⟩
      obtain ⟨N, hN⟩ := later dp hde md me
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ hr' => (hr hr').elim⟩
  obtain ⟨N, hN⟩ := finite_max_bound J P laws
  let T := S N + X 0 + d + 3
  let E (i : ℕ) := 2^i * T
  have large (i : ℕ) : T ≤ E i := Nat.le_mul_of_pos_left T (Nat.two_pow_pos i)
  have ep (i : ℕ) : 0 < E i := by have := large i; dsimp [T] at this; omega
  have scale (i : ℕ) : T ≤ 8 * d * E i :=
    (large i).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have windows (i : ℕ) := window ha ma freq (8 * d * E i)
    (by have := scale i; dsimp [T] at this; omega)
    (by have := scale i; dsimp [T] at this; omega)
    (by have := scale i; dsimp [T] at this; omega)
  choose n hn using windows
  let c (i : ℕ) := S (n i) / E i
  have hc (i : ℕ) : c i < J := by
    apply (Nat.div_lt_iff_lt_mul (ep i)).2
    simpa only [J, Nat.mul_assoc] using (hn i).2.1
  obtain ⟨i, j, hij, hj, eq⟩ := repeat_color J c hc
  have ni : N ≤ n i := by
    apply strict_sum.le_iff_le.mp
    exact le_trans (show S N ≤ T by dsimp [T]; omega) ((scale i).trans (hn i).1)
  have ji : F d (n i) < X (n i) := by
    apply (Nat.div_lt_iff_lt_mul dp).2
    rw [mul_comm]
    exact lt_of_lt_of_le (hn i).2.2 (Nat.mul_le_mul_right _ (by dsimp [d]; omega))
  let r := j - i
  have hr : 0 < r := Nat.sub_pos_of_lt hij
  obtain ⟨m, hm⟩ := hN _ ni r (by dsimp [r]; omega) hr ji
  have hjE : E j = 2 ^ r * E i := by
    dsimp [E, r]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
  change S (n i) / E i = S (n j) / E j at eq
  rw [hjE] at eq
  obtain ⟨low, high⟩ := inside ha (show d = 2*a+1 from rfl) (he r)
    (by have := large i; dsimp [T] at this; omega)
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hr.ne') (hn i).1 eq (hn j).2.2 hm
  exact high.not_ge (outside low)

/-- The next term is eventually smaller than any fixed fraction of the sum. -/
theorem sum_dominates (C : ℕ) : ∃ N, ∀ n ≥ N, C * next (terms n) ≤ (terms n).sum := by
  have h := le_pow_sub (C+1)
  obtain ⟨N, hN⟩ := stable (a := 2^(C+1)-1) (by omega) ⟨C+1, pow_eq_sub_add (C+1) |>.symm⟩
  exact ⟨N, fun n hn => (Nat.mul_le_mul_right _ (by omega : C ≤ 2^(C+1)-1)).trans (hN n hn)⟩

private lemma exclude_shift (Q k S x L r : ℕ)
    (h : ((2 * Q + 2) * 2 ^ k) * x ≤ S) (hL : 2 ^ L ≤ 2 * x)
    (hx : x < 2 ^ L) (hr : r < 2 ^ k) :
    S + x ≠ Q * 2 ^ (L + k) + 2 ^ k * x + r := by
  intro eq
  rw [pow_add] at eq
  have xpos : 1 ≤ x := by omega
  have bound := Nat.mul_le_mul_left (Q * 2 ^ k) hL
  nlinarith only [h, hr, eq, bound, Nat.mul_le_mul_left (2 ^ k) xpos, Nat.zero_le x]

end InfixLongerShifts

theorem OMA.solution : OMA.R_oeis_a316994_R2.H3 := by
  intro Q k _ _
  obtain ⟨N, hN⟩ := InfixLongerShifts.sum_dominates ((2 * Q + 2) * 2 ^ k)
  exact ⟨N, fun n hn L r hL hx hr _ => InfixLongerShifts.exclude_shift Q k _ _ L r (hN n hn) hL hx hr⟩
