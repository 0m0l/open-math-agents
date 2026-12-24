import OMAReductions.R_oeis_a335654_R1

/-!
OEIS A335654. Reduction of R1.H1, the divisibility-by-8 step.
Credit: @green87945. Uses @perturbedmuffin's coindex classification and
initial-segment lemmas (#146706), with the statement by @SudharsanAnimations.
Related work by @lania980 includes doubling families, necessary prime
factors and obstructions from finite coindex searches:
https://gist.github.com/lania980/263a85fddde5f284f7a86a45a192f2d8

Here we settle both OEIS conjectures on the entire support {2,3,7}.
Membership is equivalent to divisibility by 504, and exactly the last four
divisors are missing. For sufficiency we project each divisor individually
onto the seed 504, reserving a small common factor on the coindex side.
This lets the exponents of all three primes vary independently.

For general support the submitted step remains open. H1 and H2 ask for
missing divisors in two residual regimes distinguished by the prime 7.
They are not used by classification, cutoff or fourMissing.
-/

namespace OMA.R_oeis_a335654_R1_H1_R1
open OMA.S_oeis_a335654 OMA.R_oeis_a335654_R1

-- Without 7, all participants in a possible exception lie strictly below m/10.
-- Find a gap below one of them. The unit box and a further prime are mandatory.
def H1 : Prop := ∀ m : ℕ, 0 < m → 6 ∣ m → ¬ 7 ∣ m → ¬ 8 ∣ m →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7) →
  1 ∈ quadElems m → (∀ e ∈ quadElems m, 10 * e < m) →
  ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m

-- With 7, the cutoff is explicit. Only these sparse prime exponents remain.
def H2 : Prop := ∀ m : ℕ, 0 < m → 42 ∣ m → ¬ 8 ∣ m → ¬ 9 ∣ m → ¬ 5 ∣ m →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 11 ≤ p) → 1 ∈ quadElems m →
  ∃ f : ℕ, f ∣ m ∧ 6 * f ≤ m ∧ f ∉ quadElems m

-- Initial segments are downward closed among divisors.
lemma down {m e f : ℕ} (hm : InSeq m) (he : e ∈ quadElems m) (hf : f ∣ m) (hle : f ≤ e) :
    f ∈ quadElems m := by
  obtain ⟨h, k, _, _, eq⟩ := hm
  rw [eq] at he ⊢
  exact first_closed he (Nat.mem_divisors.mpr ⟨hf, h.ne'⟩) hle

lemma box {m e : ℕ} (hm : 0 < m) (he : e ∈ quadElems m) :
    ∃ x y z w : ℕ, x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 0 < x ∧ x < y ∧ y < z ∧ z < w ∧
      x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2 ∧ (e = x ∨ e = y ∨ e = z ∨ e = w) := by
  simp only [quadElems, Finset.mem_filter, Nat.mem_divisors] at he
  obtain ⟨_, x, hx, y, hy, z, hz, w, hw, hxy, hyz, eq, he⟩ := he
  have hp := Nat.pos_of_dvd_of_pos hx.1 hm
  exact ⟨x, y, z, w, hx.1, hy.1, hz.1, hw.1, hp, hxy, hyz, lt_hyp hp eq, eq, he⟩

lemma sq4 (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  rw [Nat.pow_mod]
  have h : n % 4 < 4 := by omega
  interval_cases h' : n % 4 <;> norm_num <;> omega

lemma sq3 (n : ℕ) : n ^ 2 % 3 = if 3 ∣ n then 0 else 1 := by
  rw [Nat.pow_mod]
  have h : n % 3 < 3 := by omega
  split <;> interval_cases h' : n % 3 <;> norm_num <;> omega

lemma sq7 (n : ℕ) : n ^ 2 % 7 ≠ 6 := by
  rw [Nat.pow_mod]
  have h : n % 7 < 7 := by omega
  interval_cases n % 7 <;> norm_num

-- A box through 1 always has two even edges and an odd diagonal.
lemma unitBox {m : ℕ} (hm : InSeq m) :
    ∃ y z w : ℕ, y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 1 < y ∧ y < z ∧ z < w ∧
      2 ∣ y ∧ 2 ∣ z ∧ ¬ 2 ∣ w ∧ 1 + y ^ 2 + z ^ 2 = w ^ 2 := by
  obtain ⟨k, hg⟩ := hm.2
  obtain ⟨e, he⟩ := hg.1
  have ep := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 hm.1
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hpos, hxy, hyz, hzw, eq, hu⟩ :=
    box hm.1 (down hm he (one_dvd m) ep)
  have : x = 1 := by omega
  subst x
  simp only [one_pow] at eq
  have := sq4 y
  have := sq4 z
  have := sq4 w
  exact ⟨y, z, w, hy, hz, hw, hxy, hyz, hzw, by omega, by omega, by omega, eq⟩

lemma six {m : ℕ} (hm : InSeq m) : 6 ∣ m := by
  obtain ⟨y, z, w, hy, hz, hw, _, _, _, ey, _, _, eq⟩ := unitBox hm
  have := ey.trans hy
  by_contra h
  have no (t : ℕ) (ht : t ∣ m) : t ^ 2 % 3 = 1 := by
    have : ¬ 3 ∣ t := fun a => by have := a.trans ht; omega
    simp [sq3, this]
  have := no y hy
  have := no z hz
  have := no w hw
  omega

-- In a counterexample the only possible small coindices are 6 and 7,
-- and even those require the prime 7.
lemma smallIndex {m e : ℕ} (hm : 0 < m) (bad : ¬ 72 ∣ m) (he : e ∈ quadElems m)
    (large : m ≤ 10 * e) : 7 ∣ m ∧ (m = 6 * e ∨ m = 7 * e) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, _, hxy, hyz, hzw, eq, which⟩ := box hm he
  rcases quad_classify hm hx hy hz hw hxy hyz eq (by omega) with
    ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨⟨z, b⟩, by omega⟩
  · exact (bad ⟨x, d⟩).elim

lemma covered {m e : ℕ} (hm : InSeq m) (h7 : 7 ∣ m) (he : e ∣ m) (hle : 6 * e ≤ m) :
    e ∈ quadElems m := by
  have := six hm
  obtain ⟨t, rfl⟩ : 42 ∣ m := by omega
  have ht := hm.1
  apply down hm (e := 7 * t) _ he (by omega)
  exact quad_mem (x := 2 * t) (y := 3 * t) (z := 6 * t) (w := 7 * t) (by omega)
    ⟨21, by ring⟩ ⟨14, by ring⟩ ⟨7, by ring⟩ ⟨6, by ring⟩
    (by omega) (by omega) (by ring) (by simp)

lemma excluded {m : ℕ} (hm : InSeq m) (h7 : 7 ∣ m) (bad : ¬ 72 ∣ m) :
    ¬ 8 ∣ m ∧ ¬ 9 ∣ m ∧ ¬ 5 ∣ m := by
  have pos := hm.1
  have outside (d : ℕ) (lo : 8 ≤ d) (hi : d ≤ 10) : ¬ d ∣ m := by
    rintro ⟨e, eq⟩
    have low : 8 * e ≤ m := by rw [eq]; gcongr
    have high : m ≤ 10 * e := by rw [eq]; gcongr
    have he := covered hm h7 (show e ∣ m by rw [eq]; simp) (by omega)
    have := smallIndex pos bad he high
    omega
  have := outside 8 (by decide) (by decide)
  have := outside 9 (by decide) (by decide)
  have := outside 10 (by decide) (by decide)
  have := six hm
  omega

-- If all prime factors are 2,3,7 then any divisor ≥ 5 contains
-- one of the four small coindices 6,7,8,9 as a factor.
lemma coverBases {m : ℕ} (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7)
    (d : ℕ) (hd : d ∣ m) (big : 5 ≤ d) : 6 ∣ d ∨ 7 ∣ d ∨ 8 ∣ d ∨ 9 ∣ d := by
  have split (a : ℕ) (ha : a ∣ m) (h : 1 < a) : 2 ∣ a ∨ 3 ∣ a ∨ 7 ∣ a := by
    obtain ⟨p, hp, pa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    rcases supp p hp (pa.trans ha) with rfl | rfl | rfl <;> tauto
  have again (k : ℕ) (hk : k ∣ d) (lt : k < d) :
      ∃ t : ℕ, d = k * t ∧ (2 ∣ t ∨ 3 ∣ t ∨ 7 ∣ t) := by
    obtain ⟨t, eq⟩ := hk
    have one : 1 < t := by nlinarith
    exact ⟨t, eq, split t ((show t ∣ d by rw [eq]; simp).trans hd) one⟩
  rcases split d hd (by omega) with h | h | h
  · obtain ⟨t, eq, hs⟩ := again 2 h (by omega)
    by_cases four : 4 ∣ d
    · obtain ⟨s, es, hs'⟩ := again 4 four (by omega)
      omega
    · omega
  · obtain ⟨t, eq, hs⟩ := again 3 h (by omega)
    omega
  · tauto

/-- Divisibility by 72 holds on arbitrary powers of 2, 3, 7. -/
theorem smoothNecessary {m : ℕ} (hm : InSeq m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) : 72 ∣ m := by
  obtain ⟨y, z, w, hy, hz, hw, h1, h2, h3, ey, ez, ow, eq⟩ := unitBox hm
  have diag := coverBases supp w hw (by omega)
  by_contra bad
  by_cases h7 : 7 ∣ m
  · obtain ⟨n8, n9, _⟩ := excluded hm h7 bad
    have nw : ¬ 9 ∣ w := fun a => n9 (a.trans hw)
    have w7 : 7 ∣ w := by omega
    have w0 : 7 ∣ w ^ 2 := dvd_pow w7 (by decide)
    have avoid (i j : ℕ) (e : 1 + i ^ 2 + j ^ 2 = w ^ 2) : ¬ 7 ∣ i := by
      intro h
      have a : 7 ∣ i ^ 2 := dvd_pow h (by decide)
      have := sq7 j
      omega
    have cap (i : ℕ) (hi : i ∣ m) (no : ¬ 7 ∣ i) : i ≤ 12 := by
      by_contra large
      have := coverBases supp i hi (by omega)
      have ni8 : ¬ 8 ∣ i := fun a => n8 (a.trans hi)
      have ni9 : ¬ 9 ∣ i := fun a => n9 (a.trans hi)
      obtain ⟨t, et⟩ : 6 ∣ i := by omega
      have ht : t ∣ i := by rw [et]; simp
      have big : 5 ≤ t := by
        by_contra hh
        interval_cases t <;> omega
      have := coverBases supp t (ht.trans hi) big
      omega
    have cy := cap y hy (avoid y z eq)
    have cz := cap z hz (avoid z y (by omega))
    have : w < 21 := by nlinarith
    have : w = 7 := by omega
    subst w
    have := sq3 y
    have := sq3 z
    split_ifs at * <;> omega
  · have nw : ¬ 7 ∣ w := fun a => h7 (a.trans hw)
    have w9 : 9 ∣ w := by omega
    have := w9.trans hw
    have w0 : 3 ∣ w ^ 2 := dvd_pow (by omega) (by decide)
    have z3 : ¬ 3 ∣ z := by
      have := sq3 y
      have := sq3 z
      split_ifs at * <;> omega
    have nz7 : ¬ 7 ∣ z := fun a => h7 (a.trans hz)
    have nz8 : ¬ 8 ∣ z := fun a => by have := a.trans hz; omega
    have cz : z ≤ 4 := by
      by_contra h
      have := coverBases supp z hz (by omega)
      omega
    have : 9 ≤ w := by omega
    nlinarith

-- A participating divisor f of a seed A lifts to f*t in any multiple of A*t.
lemma liftBox {A m f t : ℕ} (hm : 0 < m) (hA : A * t ∣ m) (hf : f ∈ quadElems A) :
    f * t ∈ quadElems m := by
  have pos := Nat.pos_of_dvd_of_pos hA hm
  have tp : 0 < t := Nat.pos_of_mul_pos_left pos
  obtain ⟨x, y, z, w, hx, hy, hz, hw, _, hxy, hyz, _, eq, which⟩ := box (Nat.pos_of_mul_pos_right pos) hf
  have div (s : ℕ) (hs : s ∣ A) : s * t ∣ m := (Nat.mul_dvd_mul_right hs t).trans hA
  apply quad_mem hm.ne' (div x hx) (div y hy) (div z hz) (div w hw)
    (Nat.mul_lt_mul_of_pos_right hxy tp) (Nat.mul_lt_mul_of_pos_right hyz tp)
  · simp only [mul_pow, ← add_mul, eq]
  · rcases which with rfl | rfl | rfl | rfl <;> simp

-- Factor the seed across the divisor e and its coindex d. Reserve the
-- common factor c on the coindex side so the projected divisor f is small.
lemma projectBox {A m d e c : ℕ} (hm : 0 < m) (eq : m = e * d) (seed : A ∣ m)
    (ca : c ∣ A) (cd : c ∣ d)
    (cert : ∀ f : ℕ, f ∣ A → f * c ≤ A → f ∈ quadElems A) : e ∈ quadElems m := by
  obtain ⟨B, rfl⟩ := ca
  obtain ⟨s, rfl⟩ := cd
  have cp : 0 < c := Nat.pos_of_dvd_of_pos ((dvd_mul_right c B).trans seed) hm
  have h : B ∣ e * s := (Nat.mul_dvd_mul_iff_left cp).mp (by rwa [mul_left_comm, ← eq])
  obtain ⟨f, r,⟨t, rfl⟩, hr, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  have fd : f * c ∣ c * (f * r) := ⟨r, by ring⟩
  have he := cert f ((dvd_mul_right f c).trans fd)
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos seed hm) fd)
  apply liftBox hm _ he
  obtain ⟨u, rfl⟩ := hr
  exact ⟨u, by rw [eq]; ring⟩

-- Only two primitive boxes are needed to certify the seed 504.
lemma seed504 (f : ℕ) (hf : f ∣ 504) (hb : f ≤ 84) : f ∈ quadElems 504 := by
  have check : ∀ i : Fin 85, i.val ∣ 504 →
      (∃ t : Fin 13, t.val ∣ 12 ∧ (i.val = 2 * t.val ∨ i.val = 3 * t.val ∨
        i.val = 6 * t.val ∨ i.val = 7 * t.val)) ∨
      (∃ t : Fin 8, t.val ∣ 7 ∧ (i.val = 1 * t.val ∨ i.val = 4 * t.val ∨
        i.val = 8 * t.val ∨ i.val = 9 * t.val)) := by decide +kernel
  rcases check ⟨f, by omega⟩ hf with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · have h (e : ℕ) (h : e = 2 ∨ e = 3 ∨ e = 6 ∨ e = 7) : e ∈ quadElems 42 := by
      apply quad_mem (x := 2) (y := 3) (z := 6) (w := 7) <;> first | exact h | decide
    have hd : 42 * t.val ∣ 504 := Nat.mul_dvd_mul_left 42 ht
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl <;> exact liftBox (by decide) hd (h _ (by simp))
  · have h (e : ℕ) (h : e = 1 ∨ e = 4 ∨ e = 8 ∨ e = 9) : e ∈ quadElems 72 := by
      apply quad_mem (x := 1) (y := 4) (z := 8) (w := 9) <;> first | exact h | decide
    have hd : 72 * t.val ∣ 504 := Nat.mul_dvd_mul_left 72 ht
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl <;> exact liftBox (by decide) hd (h _ (by simp))

lemma cutoff {m e : ℕ} (pos : 0 < m) (seed : 504 ∣ m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) :
    e ∈ quadElems m ↔ e ∣ m ∧ 6 * e ≤ m := by
  constructor
  · intro he
    refine ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1, ?_⟩
    by_contra bad
    have := elem_index pos he (by omega)
    omega
  rintro ⟨⟨d, eq⟩, lo⟩
  have hd : d ∣ m := by rw [eq]; simp
  have big : 5 ≤ d := by nlinarith
  have useBase (c : ℕ) (hc : 6 ≤ c) (ca : c ∣ 504) (cd : c ∣ d) : e ∈ quadElems m := by
    apply projectBox pos eq seed ca cd
    intro f hf hb
    exact seed504 f hf (by nlinarith)
  rcases coverBases supp d hd big with h | h | h | h
  all_goals exact useBase _ (by decide) (by decide) h

lemma smoothSufficient {m : ℕ} (pos : 0 < m) (seed : 504 ∣ m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) : InSeq m := by
  let k := (quadElems m).card
  have sub : quadElems m ⊆ m.divisors := Finset.filter_subset _ _
  have cut (e : ℕ) := cutoff (e := e) pos seed supp
  have hk : k < m.divisors.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
    intro h
    have := (cut m).mp (h.symm ▸ Nat.mem_divisors.mpr ⟨dvd_rfl, pos.ne'⟩)
    omega
  have card := card_first hk.le
  have one : 1 ∈ quadElems m := (cut 1).mpr ⟨one_dvd _, by have := Nat.le_of_dvd pos seed; omega⟩
  refine ⟨pos, k,⟨1, one⟩, hk,?_⟩
  -- Two initial segments of the same size coincide.
  by_cases h : firstDivisors m k ⊆ quadElems m
  · exact (Finset.eq_of_subset_of_card_le h card.ge).symm
  obtain ⟨e, he, he'⟩ := Finset.not_subset.mp h
  have ed : e ∈ m.divisors := (Finset.mem_sort _).mp
    (List.mem_of_mem_take (List.mem_toFinset.mp he))
  apply Finset.eq_of_subset_of_card_le _ card.le
  intro f hf
  have := (cut f).mp hf
  have := mt (cut e).mpr he'
  have := (Nat.mem_divisors.mp ed).1
  apply first_closed he (sub hf)
  omega

-- With only 2 and 3 available the coindex 12 cannot be covered.
-- If it is the diagonal's coindex, the next two are forced to be
-- 16 and 24; the last would then lie strictly between 27 and 28.
lemma diagonal12 {m x y z w : ℕ} (hm : 0 < m) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (xy : x < y) (yz : y < z) (zw : z < w) (eq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2) (diag : m = 12 * w)
    (bases : ∀ d, d ∣ m → 5 ≤ d → 6 ∣ d ∨ 8 ∣ d ∨ 9 ∣ d) : False := by
  obtain ⟨b, hb⟩ := hz
  obtain ⟨c, hc⟩ := hy
  obtain ⟨d, hd⟩ := hx
  have blo : 12 < b := by nlinarith only [hb, diag, zw]
  have clo : b < c := by nlinarith only [hb, hc, yz, blo]
  have bs := bases b (by rw [hb]; simp) (by omega)
  have cs := bases c (by rw [hc]; simp) (by omega)
  have w2 := congrArg (fun i : ℕ => i ^ 2) diag
  have z2 := congrArg (fun i : ℕ => i ^ 2) hb
  have y2 := congrArg (fun i : ℕ => i ^ 2) hc
  have yx : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left xy.le 2
  have zy : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left yz.le 2
  have pos : 0 < m ^ 2 := pow_pos hm _
  have lower {i j k : ℕ} (h : m = i * j) (hle : k ≤ j) : (i * k) ^ 2 ≤ m ^ 2 := by rw [h]; gcongr
  have upper {i j k : ℕ} (h : m = i * j) (hle : j ≤ k) : m ^ 2 ≤ (i * k) ^ 2 := by rw [h]; gcongr
  have bhi : b < 21 := by
    by_contra h
    nlinarith only [lower hb (show 21 ≤ b by omega), eq, w2, yx, zy, pos]
  rcases (show b = 16 ∨ b = 18 by omega) with rfl | rfl
  · have lo : 18 < c := by
      by_contra h
      nlinarith only [upper hc (show c ≤ 18 by omega), eq, w2, z2, pos]
    have hi : c < 26 := by
      by_contra h
      nlinarith only [lower hc (show 26 ≤ c by omega), eq, w2, z2, yx, pos]
    have : c = 24 := by omega
    subst c
    by_cases h : d ≤ 27
    · nlinarith only [upper hd h, eq, w2, z2, y2, pos]
    · nlinarith only [lower hd (show 28 ≤ d by omega), eq, w2, z2, y2, pos]
  · nlinarith only [lower hc (show 24 ≤ c by omega), eq, w2, z2, yx, pos]

lemma needsSeven {m : ℕ} (hm : InSeq m) (h72 : 72 ∣ m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) : 7 ∣ m := by
  by_contra no
  have bases (d : ℕ) (hd : d ∣ m) (big : 5 ≤ d) : 6 ∣ d ∨ 8 ∣ d ∨ 9 ∣ d := by
    have := coverBases supp d hd big
    have : ¬ 7 ∣ d := fun h => no (h.trans hd)
    tauto
  obtain ⟨t, ht⟩ := h72
  have pos := hm.1
  have nine : 9 * t ∈ quadElems m := by
    apply liftBox pos (A := 72) (by rw [ht])
    apply quad_mem (x := 1) (y := 4) (z := 8) (w := 9) <;> decide
  obtain ⟨x, y, z, w, hx, hy, hz, hw, _, xy, yz, zw, eq, which⟩ :=
    box pos (down hm nine (show 6 * t ∣ m from ⟨12, by omega⟩) (by omega))
  by_cases big : m ≤ 10 * w
  · rcases quad_classify pos hx hy hz hw xy yz eq big with h | h <;> omega
  obtain ⟨a, ha⟩ := hw
  have le : m ≤ 12 * w := by omega
  have lo : 10 < a := by nlinarith only [ha, big]
  have hi : a ≤ 12 := by nlinarith only [ha, le, zw]
  have := bases a (by rw [ha]; simp) (by omega)
  have : a = 12 := by omega
  subst a
  exact diagonal12 pos hx hy hz xy yz zw eq (by omega) bases

/-- Complete classification, with no bounds on the three exponents. -/
theorem classification {m : ℕ} (hm : 0 < m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) : InSeq m ↔ 504 ∣ m := by
  refine ⟨fun h => ?_, fun h => smoothSufficient hm h supp⟩
  have h72 := smoothNecessary h supp
  have := needsSeven h h72 supp
  omega

/-- Exactly four divisors are missing, never five, on this support. -/
theorem fourMissing {m k : ℕ} (hm : 0 < m) (hg : Good m k)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 ∨ p = 7) : k = m.divisors.card - 4 := by
  have seed := (classification hm supp).mp ⟨hm, k, hg⟩
  have n5 : ¬ 5 ∣ m := by intro h; have := supp 5 (by norm_num) h; omega
  have sub : m.divisors \ quadElems m ⊆ [m, m / 2, m / 3, m / 4].toFinset := by
    intro e he
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp he
    have ed := (Nat.mem_divisors.mp hd).1
    have gt : m < 6 * e := by
      by_contra h
      exact hn ((cutoff hm seed supp).mpr ⟨ed, by omega⟩)
    obtain ⟨j, eq⟩ := ed
    have hi : j < 6 := by nlinarith only [eq, gt]
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    interval_cases j <;> omega
  have four : (m.divisors \ quadElems m).card ≤ 4 :=
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have incl : quadElems m ⊆ m.divisors := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset incl, hg.2.2, card_first hg.2.1.le] at four
  have enough : 4 ≤ m.divisors.card := by
    have small : ({1, 2, 3, 4} : Finset ℕ) ⊆ m.divisors := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Nat.mem_divisors]
      rcases he with rfl | rfl | rfl | rfl <;> omega
    exact (show 4 = ({1, 2, 3, 4} : Finset ℕ).card by decide).le.trans (Finset.card_le_card small)
  have := conj2_of hm (by omega) hg
  omega

theorem main : H1 → H2 → OMA.R_oeis_a335654_R1.H1 := by
  intro left right m hm
  have pos := hm.1
  have h6 := six hm
  by_contra h8
  have bad : ¬ 72 ∣ m := by omega
  have outside : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 := by
    by_contra! no
    have supp (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p = 2 ∨ p = 3 ∨ p = 7 := by
      have := no p hp hd
      tauto
    have := (classification pos supp).mp hm
    omega
  have one : 1 ∈ quadElems m := by
    obtain ⟨y, z, w, hy, hz, hw, h1, h2, _, _, _, _, eq⟩ := unitBox hm
    exact quad_mem pos.ne' (one_dvd m) hy hz hw h1 h2 (by simpa using eq) (Or.inl rfl)
  by_cases h7 : 7 ∣ m
  · obtain ⟨_, h9, h5⟩ := excluded hm h7 bad
    obtain ⟨p, hp, hd, n2, n3, n7⟩ := outside
    have n5 : p ≠ 5 := by rintro rfl; contradiction
    have big : 11 ≤ p := by
      by_contra small
      interval_cases p <;> norm_num at *
    obtain ⟨f, hf, le, gap⟩ := right m pos (by omega) h8 h9 h5 ⟨p, hp, hd, big⟩ one
    exact gap (covered hm h7 hf le)
  · have bound (e : ℕ) (he : e ∈ quadElems m) : 10 * e < m := by
      by_contra h
      exact h7 (smallIndex pos bad he (by omega)).1
    obtain ⟨e, f, he, hf, lt, gap⟩ := left m pos h6 h7 h8 outside one bound
    exact gap (down hm he hf lt.le)

end OMA.R_oeis_a335654_R1_H1_R1
