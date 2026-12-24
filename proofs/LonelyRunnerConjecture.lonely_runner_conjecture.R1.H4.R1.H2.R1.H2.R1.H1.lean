import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2.R1
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H1.lean (the same proof, by @Pampasgras, for the step with extra hypotheses, which it does not use)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1.lean by @Pampasgras (zonotope merge, product bound, normalization mod 9p, rational witness, count of multiples of 9)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean by @huurou (packed counting bounds and the ratio symmetry)
-- Source: the mod 9p sieve and the count of multiples of 9 are due to M. Rosenfeld (arXiv:2512.01912) and T. Trakulthongchai (arXiv:2511.22427)

/-!
# Nine lonely runners

`LW.L8`: for eight distinct positive integer speeds there is a time at which every speed is at distance at least `1/9` from the
integers. No gcd, size or gap hypothesis is used. `LW.nine_rat` turns the real time into a rational one, which is the step.

1. *Ladder* (`LW.step`, `LW.L3` ... `LW.L7`). Three to seven speeds have times with separations `6/25`, `49/250`, `4/25`, `281/2000`,
   `49/400`. If the sum of the subset gcds of `K` coprime speeds exceeds `l ^ (K - 1)`, two directions of a zonotope merge and `K - 1`
   speeds suffice, at the loss `1 / (2 l)` (Malikiosis, Santos, Schymura). Otherwise the product of the speeds is at most
   `(l ^ (K - 1) / K) ^ K`, while every prime of a list divides it, or some time `s / p` or `s / (2 p)` is good.
2. *Eight speeds* (`LW.nine`). Here `l = 44`, since `1/9 + 1/88 <= 49/400`. The numbers `8, 9, 5, 7` and the 39 primes `43 .. 251` without
   `227` and `239` divide the product, which exceeds the bound.
3. *Counts* (`LW.counts`). At most five speeds are multiples of 3 and at most four of 9: otherwise a time for these speeds, divided by
   3 or 9, has a shift by a multiple of `1/3` or `1/9` that also serves the others.
4. *Sieve mod `9 p`* (namespace `LR9`). With these counts, if `p` divides no speed, some `s / (9 p)` is a good time. Times `s = 9 t` see only the
   residues mod `p`: `node` lists, in discrete logarithms and up to scaling, the residues for which none of them works. `B.liftOK` treats each
   list with the digits mod 3 (times `s = 3 m`) and the few digit vectors left with digits mod 9.

The finite checks run in the kernel (`decide +kernel`), one definition per part of a search. All big numbers are packed words.
-/

namespace LR9

/-! ### Shared vocabulary of the nine-runner sieve -/

/-- Distance from `y` to the nearest multiple of `p`. -/
def fold (p y : ℕ) : ℕ := min (y % p) (p - y % p)

/-- Time `t` mod `p` is good for the residue `r` at separation `1/9`. -/
def good (p t r : ℕ) : Prop := p ≤ 9 * (t * r % p) ∧ 9 * (t * r % p) ≤ 8 * p

/-- All residues are folded and nonzero. -/
def InRange (p : ℕ) (l : List ℕ) : Prop := ∀ r ∈ l, 1 ≤ r ∧ r ≤ p / 2

/-- The divisibility counts by `3` and `9` allowed by the reduction. -/
def Allowed (ys : List ℕ) : Prop :=
  1 ≤ ys.countP (3 ∣ ·) ∧ ys.countP (3 ∣ ·) ≤ 5 ∧ 1 ≤ ys.countP (9 ∣ ·) ∧ ys.countP (9 ∣ ·) ≤ 4

/-- Some multiple of the speeds mod `9p` is in the middle window. -/
def Win (p : ℕ) (ys : List ℕ) : Prop :=
  ∃ s, ∀ y ∈ ys, p ≤ s * y % (9 * p) ∧ s * y % (9 * p) ≤ 8 * p

/-! ### Glue: from the search and the lift check to the literal statement -/

/-- Every speed list with these folded residues and allowed counts has a time mod `9p`. -/
def Lifts (p : ℕ) (rs : List ℕ) : Prop :=
  ∀ ys : List ℕ, ys.map (fold p) = rs → Allowed ys → Win p ys

theorem Allowed.perm {ys zs : List ℕ} (h : ys.Perm zs) (ha : Allowed ys) : Allowed zs := by
  unfold Allowed at *
  rwa [← h.countP_eq, ← h.countP_eq]

/-- A map that keeps divisibility by `3` and `9` keeps the counts. -/
theorem Allowed.map {f : ℕ → ℕ} (h3 : ∀ y, 3 ∣ f y ↔ 3 ∣ y) (h9 : ∀ y, 9 ∣ f y ↔ 9 ∣ y)
    {ys : List ℕ} (ha : Allowed ys) : Allowed (ys.map f) := by
  have e3 : (ys.map f).countP (3 ∣ ·) = ys.countP (3 ∣ ·) := by
    rw [List.countP_map]; exact List.countP_congr (fun y _ => by simp [h3 y])
  have e9 : (ys.map f).countP (9 ∣ ·) = ys.countP (9 ∣ ·) := by
    rw [List.countP_map]; exact List.countP_congr (fun y _ => by simp [h9 y])
  unfold Allowed at *
  rwa [e3, e9]

theorem Win.perm {p : ℕ} {ys zs : List ℕ} (h : ys.Perm zs) (hw : Win p ys) : Win p zs := by
  obtain ⟨s, hs⟩ := hw
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem Lifts.perm {p : ℕ} (l l' : List ℕ) (h : l.Perm l') (hl : Lifts p l) : Lifts p l' := by
  intro ys hys ha
  subst hys
  obtain ⟨zs, hz, hperm⟩ : ∃ zs : List ℕ, zs.map (fold p) = l ∧ zs.Perm ys := by
    clear hl ha
    induction ys generalizing l with
    | nil => exact ⟨[], by simpa using h.eq_nil.symm, List.Perm.refl _⟩
    | cons y ys ih =>
      have hmem : fold p y ∈ l := h.mem_iff.mpr (by simp)
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
      have h' : (l1 ++ l2).Perm (ys.map (fold p)) := by
        have := (List.perm_middle.symm.trans h)
        simpa using this
      obtain ⟨zs, hz, hp⟩ := ih _ h'
      obtain ⟨z1, z2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hz
      refine ⟨z1 ++ y :: z2, by simp [h1, h2], ?_⟩
      exact List.perm_middle.trans (hp.cons y)
  exact (hl zs hz (ha.perm hperm.symm)).perm hperm

theorem fold_congr {p a b : ℕ} (h : a % p = b % p) : fold p a = fold p b := by
  unfold fold; rw [h]

theorem fold_eq_or {p y : ℕ} : fold p y = y % p ∨ fold p y = p - y % p := by
  unfold fold; omega

/-- Folding is compatible with multiplication. -/
theorem fold_mul_fold {p : ℕ} (hp : 0 < p) (c y : ℕ) : fold p (c * fold p y) = fold p (c * y) := by
  have hy := Nat.mod_lt y hp
  rcases (fold_eq_or (p := p) (y := y)) with h | h
  · rw [h]; exact fold_congr (by simp [Nat.mul_mod])
  · rw [h]
    have hz : (c * (p - y % p) + c * y) % p = 0 := by
      have e : c * (p - y % p) + c * y = p * (c + c * (y / p)) := by
        have h1 := Nat.div_add_mod y p
        have h2 : p - y % p + y % p = p := by omega
        calc c * (p - y % p) + c * y = c * (p - y % p) + c * (p * (y / p) + y % p) := by rw [h1]
          _ = c * (p - y % p + y % p) + c * (p * (y / p)) := by ring
          _ = p * (c + c * (y / p)) := by rw [h2]; ring
      rw [e]; exact Nat.mul_mod_right _ _
    unfold fold
    have a1 := Nat.mod_lt (c * (p - y % p)) hp
    have a2 := Nat.mod_lt (c * y) hp
    rw [Nat.add_mod] at hz
    generalize c * (p - y % p) % p = u at *
    generalize c * y % p = v at *
    rcases Nat.lt_or_ge (u + v) p with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz
      have : u = 0 := by omega
      have : v = 0 := by omega
      simp_all
    · have : (u + v) % p = u + v - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Scaling: a unit `c` mod `p` lifts to a unit mod `9p`. -/
theorem Lifts.scale {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (c : ℕ) (l : List ℕ)
    (h : Lifts p (l.map fun r => fold p (c * r))) : Lifts p l := by
  have hcop : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  obtain ⟨d, hd1, hd2⟩ := Nat.chineseRemainder hcop c 1
  have hd3 : ¬ 3 ∣ d := by
    intro hdv
    have : d % 3 = 1 % 3 := hd2
    omega
  have hcop3 : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3
  have hcop9 : Nat.Coprime 9 d := by
    have := Nat.Coprime.pow_left 2 hcop3
    simpa using this
  intro ys hys ha
  have key : Win p (ys.map (d * ·)) := by
    apply h
    · subst hys
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro y _
      simp only [Function.comp]
      rw [fold_mul_fold hp.pos]
      exact fold_congr (Nat.ModEq.mul_right y hd1)
    · exact ha.map (fun y => hcop3.dvd_mul_left) (fun y => hcop9.dvd_mul_left)
  obtain ⟨s, hs⟩ := key
  refine ⟨s * d, fun y hy => ?_⟩
  have := hs (d * y) (List.mem_map_of_mem hy)
  rwa [← mul_assoc] at this

/-- A common good time mod `p` gives the time `9t` mod `9p`. -/
theorem Lifts.time {p : ℕ} (hp : 0 < p) (t : ℕ) (l : List ℕ) (h : ∀ r ∈ l, good p t r) :
    Lifts p l := by
  intro ys hys _
  refine ⟨9 * t, fun y hy => ?_⟩
  have hg := h (fold p y) (by rw [← hys]; exact List.mem_map_of_mem hy)
  have e : 9 * t * y % (9 * p) = 9 * (t * y % p) := by
    rw [mul_assoc, Nat.mul_mod_mul_left]
  rw [e]
  have hf := fold_mul_fold hp t y
  unfold good at hg
  have a1 := Nat.mod_lt (t * y) hp
  have a2 := Nat.mod_lt (t * fold p y) hp
  unfold fold at hf hg a2
  generalize t * min (y % p) (p - y % p) % p = u at *
  generalize t * y % p = v at *
  omega

theorem card_filter_ofFn (y : Fin 8 → ℕ) (d : ℕ) :
    (List.ofFn y).countP (d ∣ ·) = (Finset.univ.filter (fun i : Fin 8 => d ∣ y i)).card := by
  have e : List.ofFn y = [y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7] := rfl
  rw [Finset.card_filter, Fin.sum_univ_eight, e]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  ring

/-- The statement of the leaf at one prime. -/
def PrimeCase (p : ℕ) : Prop :=
  ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
    ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card ≤ 5 →
      1 ≤ (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card ≤ 4 →
      ∃ s : ℕ, ∀ i : Fin 8,
        p ≤ (s * y i) % (9 * p) ∧ (s * y i) % (9 * p) ≤ 8 * p

/-- If every list of eight folded residues containing `1` lifts, the leaf holds at `p`. -/
theorem primeCase_of_lifts {p : ℕ}
    (h : ∀ l : List ℕ, l.length = 8 → InRange p l → 1 ∈ l → Lifts p l) : PrimeCase p := by
  intro a h0 hmono h7 y hy c1 c2 c3 c4
  have hr : ∀ i, 1 ≤ a i ∧ a i ≤ p / 2 := fun i =>
    ⟨h0 ▸ hmono (Fin.zero_le i), (hmono (Fin.le_last i)).trans h7⟩
  have hl := h (List.ofFn a) (by simp)
    (by intro r hr'; obtain ⟨i, rfl⟩ := (List.mem_ofFn' a r).mp hr'; exact hr i)
    ((List.mem_ofFn' a 1).mpr ⟨0, h0⟩)
  obtain ⟨s, hs⟩ := hl (List.ofFn y)
    (by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp, fold, hy i]
      have := hr i
      omega)
    (by unfold Allowed; simp only [card_filter_ofFn]; exact ⟨c1, c2, c3, c4⟩)
  exact ⟨s, fun i => hs (y i) ((List.mem_ofFn' y (y i)).mpr ⟨i, rfl⟩)⟩

/-! ### Discrete logarithms: residue `i` stands for `g ^ i % p` -/

/-- The powers `g ^ i`, `i < p / 2`, reach every nonzero residue up to sign, and `g ^ (p / 2) = ±1`. -/
def genOK (p g : ℕ) : Bool :=
  ((List.range (p / 2)).all fun r =>
    (List.range (p / 2)).any fun i => fold p (g ^ i % p) == r + 1) && fold p (g ^ (p / 2)) == 1

/-- The logarithm `k` is bad at time `1`. -/
def badLog (p g k : ℕ) : Prop := ¬ good p 1 (g ^ k % p)

/-- What the search engine proves, in log coordinates, for an abstract predicate. -/
def LogSearchSpec (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ P : List ℕ → Prop,
    (∀ l l' : List ℕ, l.Perm l' → P l → P l') →
    (∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l) →
    (∀ t l, t < p / 2 → (∀ i ∈ l, ¬ badLog p g ((i + t) % (p / 2))) → P l) →
    (∀ l, l.length = 8 → (∀ i ∈ l, i < p / 2) → lift l = true → P l) →
    ∀ l : List ℕ, l.length = 8 → (∀ i ∈ l, i < p / 2) → P l

/-- What the lift engine proves, in log coordinates. -/
def LogLiftSpec (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ ls : List ℕ, ls.length = 8 → (∀ i ∈ ls, i < p / 2) → lift ls = true →
    ∀ ys : List ℕ, ys.map (· % p) = ls.map (fun i => g ^ i % p) → Allowed ys → Win p ys

theorem fold_mod (p y : ℕ) : fold p (y % p) = fold p y := fold_congr (Nat.mod_mod _ _)

/-- `good` only depends on the folded product. -/
theorem good_iff {p t r t' r' : ℕ} (hp : 0 < p) (h : fold p (t * r) = fold p (t' * r')) :
    good p t r ↔ good p t' r' := by
  have a1 := Nat.mod_lt (t * r) hp
  have a2 := Nat.mod_lt (t' * r') hp
  unfold fold at h
  unfold good
  generalize t * r % p = u at *
  generalize t' * r' % p = v at *
  omega

theorem fold_mul_congr {p a b c d : ℕ} (hp : 0 < p) (h1 : fold p a = fold p b)
    (h2 : fold p c = fold p d) : fold p (a * c) = fold p (b * d) := by
  rw [← fold_mul_fold hp a c, h2, fold_mul_fold hp, mul_comm a d, ← fold_mul_fold hp d a, h1,
    fold_mul_fold hp, mul_comm]

theorem fold_one {p : ℕ} (h3 : 3 < p) : fold p 1 = 1 := by
  unfold fold; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Exponents may be reduced mod `p / 2` under `fold`. -/
theorem fold_pow_mod {p g : ℕ} (h3 : 3 < p) (hg : fold p (g ^ (p / 2)) = 1) (k : ℕ) :
    fold p (g ^ (k % (p / 2))) = fold p (g ^ k) := by
  have hp : 0 < p := by omega
  have hq : ∀ q, fold p ((g ^ (p / 2)) ^ q) = 1 := by
    intro q
    induction q with
    | zero => simpa using fold_one h3
    | succ q ih =>
      rw [pow_succ, fold_mul_congr hp (b := 1) (d := 1) (by rw [ih, fold_one h3])
        (by rw [hg, fold_one h3]), one_mul, fold_one h3]
  conv_rhs => rw [← Nat.div_add_mod k (p / 2), pow_add, pow_mul]
  rw [fold_mul_congr hp (b := 1) (d := g ^ (k % (p / 2))) (by rw [hq, fold_one h3]) rfl, one_mul]

/-- Reflect `y` mod `9p` when that is needed to reach the residue `r`. -/
def toward (p r y : ℕ) : ℕ := if y % p = r then y else 9 * p * (y + 1) - y

theorem toward_spec {p : ℕ} (hp : 0 < p) (r y : ℕ) :
    toward p r y = y ∨ toward p r y + y = 9 * p * (y + 1) := by
  unfold toward
  split
  · exact Or.inl rfl
  · right
    have : y ≤ 9 * p * (y + 1) := by nlinarith
    omega

theorem toward_mod {p r y : ℕ} (hp : 0 < p) (hr : r < p) (h : fold p y = fold p r) :
    toward p r y % p = r := by
  by_cases hy : y % p = r
  · simp only [toward, hy, if_true]
  · have h2 : toward p r y + y = 9 * p * (y + 1) := by
      have : y ≤ 9 * p * (y + 1) := by nlinarith
      simp only [toward, hy, if_false]; omega
    have hz : (toward p r y + y) % p = 0 := by
      rw [h2, show 9 * p * (y + 1) = p * (9 * (y + 1)) by ring]; exact Nat.mul_mod_right _ _
    rw [Nat.add_mod] at hz
    have a1 := Nat.mod_lt (toward p r y) hp
    have a2 := Nat.mod_lt y hp
    unfold fold at h
    rw [Nat.mod_eq_of_lt hr] at h
    generalize toward p r y % p = u at *
    generalize y % p = v at *
    rcases Nat.lt_or_ge (u + v) p with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz; omega
    · have : (u + v) % p = u + v - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

theorem toward_dvd {p : ℕ} (hp : 0 < p) (r y : ℕ) {d : ℕ} (hd : d ∣ 9) :
    d ∣ toward p r y ↔ d ∣ y := by
  rcases toward_spec hp r y with h | h
  · rw [h]
  · have hdv : d ∣ toward p r y + y := by
      rw [h, mul_assoc]; exact hd.mul_right _
    exact ⟨fun h1 => (Nat.dvd_add_right h1).mp hdv, fun h1 => (Nat.dvd_add_left h1).mp hdv⟩

theorem toward_win {p : ℕ} (hp : 0 < p) (r s y : ℕ)
    (h : p ≤ s * toward p r y % (9 * p) ∧ s * toward p r y % (9 * p) ≤ 8 * p) :
    p ≤ s * y % (9 * p) ∧ s * y % (9 * p) ≤ 8 * p := by
  rcases toward_spec hp r y with e | e
  · rwa [e] at h
  · have hz : (s * toward p r y + s * y) % (9 * p) = 0 := by
      rw [← mul_add, e, show s * (9 * p * (y + 1)) = 9 * p * (s * (y + 1)) by ring]
      exact Nat.mul_mod_right _ _
    rw [Nat.add_mod] at hz
    have a1 := Nat.mod_lt (s * toward p r y) (show 0 < 9 * p by omega)
    have a2 := Nat.mod_lt (s * y) (show 0 < 9 * p by omega)
    generalize s * toward p r y % (9 * p) = u at *
    generalize s * y % (9 * p) = v at *
    rcases Nat.lt_or_ge (u + v) (9 * p) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz; omega
    · have : (u + v) % (9 * p) = u + v - 9 * p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Counts and windows survive a pointwise choice of signs. -/
theorem signs {p : ℕ} (hp : 0 < p) : ∀ (rs ys : List ℕ), (∀ r ∈ rs, r < p) →
    ys.map (fold p) = rs.map (fold p) → ∃ zs : List ℕ, zs.map (· % p) = rs ∧
      zs.countP (3 ∣ ·) = ys.countP (3 ∣ ·) ∧ zs.countP (9 ∣ ·) = ys.countP (9 ∣ ·) ∧
      (Win p zs → Win p ys) := by
  suffices H : ∀ (rs ys : List ℕ), (∀ r ∈ rs, r < p) → ys.map (fold p) = rs.map (fold p) →
      ∃ zs : List ℕ, zs.map (· % p) = rs ∧
        zs.countP (3 ∣ ·) = ys.countP (3 ∣ ·) ∧ zs.countP (9 ∣ ·) = ys.countP (9 ∣ ·) ∧
        ∀ s, (∀ z ∈ zs, p ≤ s * z % (9 * p) ∧ s * z % (9 * p) ≤ 8 * p) →
          ∀ y ∈ ys, p ≤ s * y % (9 * p) ∧ s * y % (9 * p) ≤ 8 * p by
    intro rs ys h1 h2
    obtain ⟨zs, a, b, c, d⟩ := H rs ys h1 h2
    exact ⟨zs, a, b, c, fun ⟨s, hs⟩ => ⟨s, d s hs⟩⟩
  intro rs
  induction rs with
  | nil =>
    intro ys _ h
    have : ys = [] := by simpa using h
    subst this
    exact ⟨[], rfl, rfl, rfl, fun _ h => h⟩
  | cons r rs ih =>
    intro ys hr h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨zs, a, b, c, d⟩ := ih ys (fun x hx => hr x (List.mem_cons_of_mem _ hx)) h.2
      refine ⟨toward p r y :: zs, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, a, toward_mod hp (hr r (by simp)) h.1]
      · simp only [List.countP_cons, b, toward_dvd hp r y (show 3 ∣ 9 by norm_num)]
      · simp only [List.countP_cons, c, toward_dvd hp r y (dvd_refl 9)]
      · intro s hs x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact toward_win hp r s x (hs _ (by simp))
        · exact d s (fun z hz => hs z (List.mem_cons_of_mem _ hz)) x hx

/-- Search and lift in log coordinates give the leaf at one prime. -/
theorem prime_case_log {p g : ℕ} (hp : p.Prime) (h3 : 3 < p) (hg : genOK p g = true)
    {lift : List ℕ → Bool} (hB : LogLiftSpec p g lift) (hA : LogSearchSpec p g lift) :
    PrimeCase p := by
  simp only [genOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at hg
  obtain ⟨hsurj, hper⟩ := hg
  have hpos := hp.pos
  let res : ℕ → ℕ := fun i => g ^ i % p
  have hshift : ∀ i c, fold p (res ((i + c) % (p / 2))) = fold p (g ^ c * fold p (res i)) := by
    intro i c
    simp only [res]
    rw [fold_mod, fold_pow_mod h3 hper, fold_mul_fold hpos, pow_add, mul_comm (g ^ c)]
    exact fold_mul_congr hpos (fold_mod p _).symm rfl
  have main := hA (fun l => Lifts p (l.map fun i => fold p (res i)))
    (fun l l' h hl => Lifts.perm _ _ (h.map _) hl)
    (fun c l hl => by
      apply Lifts.scale hp h3 (g ^ c)
      rw [List.map_map] at hl ⊢
      have e : ((fun i => fold p (res i)) ∘ fun i => (i + c) % (p / 2)) =
          ((fun r => fold p (g ^ c * r)) ∘ fun i => fold p (res i)) := by
        funext i; exact hshift i c
      rwa [e] at hl)
    (fun t l _ hl => by
      apply Lifts.time hpos (g ^ t)
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have := not_not.mp (hl i hi)
      refine (good_iff hpos ?_).mp this
      rw [one_mul]
      exact (hshift i t).trans (by rw [fold_mul_fold hpos]))
    (fun l h1 h2 h ys hys ha => by
      obtain ⟨zs, a, b, c, d⟩ := signs hpos (l.map res) ys
        (by intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact Nat.mod_lt _ hpos)
        (by rw [hys, List.map_map]; rfl)
      apply d
      refine hB l h1 h2 h zs a ?_
      unfold Allowed at *
      rwa [b, c])
  apply primeCase_of_lifts
  intro l hl hr _
  have hlog : ∀ l : List ℕ, InRange p l →
      ∃ ls : List ℕ, (∀ i ∈ ls, i < p / 2) ∧ ls.map (fun i => fold p (res i)) = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], by simp, rfl⟩
    | cons r l ih =>
      intro h
      obtain ⟨ls, h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      obtain ⟨a1, a2⟩ := h r (by simp)
      obtain ⟨i, hi, e⟩ := hsurj (r - 1) (by omega)
      refine ⟨i :: ls, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · exact h1 x hx
      · rw [List.map_cons, h2]
        congr 1
        simp only [res]; omega
  obtain ⟨ls, h1, h2⟩ := hlog l hr
  have := main ls (by rw [← hl, ← h2, List.length_map]) h1
  rwa [h2] at this

/-! ### Packed 8-bit lanes -/

/-- `n` lanes of eight bits, lane `i` holding `f i`. -/
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 256 ^ i

/-- A set of indices below `n` as 0/1 lanes. -/
def enc (n : ℕ) (S : ℕ → Bool) : ℕ := pk n fun i => (S i).toNat

theorem pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = pk n f + f n * 256 ^ n :=
  Finset.sum_range_succ _ _

theorem pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pk n f = pk n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n fun i => f i + g i := by
  simp only [pk, ← Finset.sum_add_distrib, Nat.add_mul]

theorem pk_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) : pk n f < 256 ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    rw [pk_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ h2)]

theorem pow256 (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- Bits of packed lanes; anything above the lanes does not matter. -/
theorem pk_testBit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) (q : ℕ) {i r : ℕ} (hi : i < n)
    (hr : r < 8) : (pk n f + 256 ^ n * q).testBit (8 * i + r) = (f i).testBit r := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    have e : pk (n + 1) f + 256 ^ (n + 1) * q = pk n f + 256 ^ n * (f n + 256 * q) := by
      rw [pk_succ, pow_succ]; ring
    rw [e]
    rcases Nat.lt_or_ge i n with h | h
    · exact ih (fun a ha => hf a (by omega)) _ h
    · obtain rfl : i = n := by omega
      rw [Nat.add_comm, pow256,
        Nat.testBit_two_pow_mul_add _ (by rw [← pow256]; exact pk_lt fun a ha => hf a (by omega)),
        if_neg (by omega), Nat.add_sub_cancel_left, show f i + 256 * q = 2 ^ 8 * q + f i by ring,
        Nat.testBit_two_pow_mul_add _ (hf i (by omega)), if_pos hr]

theorem toNat_lt (b : Bool) : b.toNat < 256 := by cases b <;> decide

theorem toNat_testBit (b : Bool) (r : ℕ) : b.toNat.testBit r = (decide (r = 0) && b) := by
  cases b
  · simp
  · change (1 : ℕ).testBit r = _
    rw [Bool.and_true, Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]

theorem enc_lt (n : ℕ) (S : ℕ → Bool) : enc n S < 256 ^ n := pk_lt fun _ _ => toNat_lt _

theorem enc_testBit (n : ℕ) (S : ℕ → Bool) (m : ℕ) :
    (enc n S).testBit m = (decide (m % 8 = 0) && decide (m / 8 < n) && S (m / 8)) := by
  rcases Nat.lt_or_ge (m / 8) n with h | h
  · have := pk_testBit (f := fun i => (S i).toNat) (fun _ _ => toNat_lt _) 0 h
      (Nat.mod_lt m (by norm_num : 0 < 8))
    rw [Nat.mul_zero, Nat.add_zero, Nat.div_add_mod] at this
    unfold enc
    rw [this, toNat_testBit]; simp [h]
  · rw [Nat.testBit_lt_two_pow]
    · simp [Nat.not_lt.mpr h]
    · refine lt_of_lt_of_le (enc_lt n S) ?_
      rw [pow256]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem enc_bit {n : ℕ} (S : ℕ → Bool) {i : ℕ} (hi : i < n) : (enc n S).testBit (8 * i) = S i := by
  rw [enc_testBit, show 8 * i % 8 = 0 by omega, show 8 * i / 8 = i by omega]; simp [hi]

theorem enc_congr {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, S i = T i) : enc n S = enc n T :=
  pk_congr fun i hi => by rw [h i hi]

/-- Masking a set with any number only reads the lowest bit of each lane. -/
theorem enc_and (n : ℕ) (S : ℕ → Bool) (X : ℕ) :
    enc n S &&& X = enc n fun i => S i && X.testBit (8 * i) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, enc_testBit, enc_testBit]
  by_cases h : m % 8 = 0
  · rw [show 8 * (m / 8) = m by omega, Bool.and_assoc]
  · simp [h]

theorem enc_xor (n : ℕ) (S T : ℕ → Bool) : enc n S ^^^ enc n T = enc n fun i => S i ^^ T i := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, enc_testBit]
  cases decide (m % 8 = 0) <;> cases decide (m / 8 < n) <;> simp

theorem enc_eq_zero {n : ℕ} {S : ℕ → Bool} : enc n S = 0 ↔ ∀ i < n, S i = false := by
  constructor
  · intro h i hi
    rw [← enc_bit S hi, h, Nat.zero_testBit]
  · intro h
    rw [enc_congr (T := fun _ => false) h]; simp [enc, pk]

/-- Removing a subset is subtraction. -/
theorem enc_sub {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, T i = true → S i = true) :
    enc n S - enc n T = enc n fun i => S i && !T i := by
  have : enc n S = (enc n fun i => S i && !T i) + enc n T := by
    unfold enc; rw [pk_add]
    refine pk_congr fun i hi => ?_
    have := h i hi
    cases hS : S i <;> cases hT : T i <;> simp_all
  omega

theorem enc_single {n b : ℕ} (hb : b < n) : enc n (fun i => decide (i = b)) = 256 ^ b := by
  unfold enc pk
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

theorem enc_sub_single {n : ℕ} {S : ℕ → Bool} {b : ℕ} (hb : b < n) (hS : S b = true) :
    enc n S - 256 ^ b = enc n fun i => S i && !decide (i = b) := by
  rw [← enc_single hb]
  exact enc_sub fun i _ hi => by rw [of_decide_eq_true hi]; exact hS

theorem enc_card {n : ℕ} (hn : n < 255) (S : ℕ → Bool) :
    enc n S % 255 = ((Finset.range n).filter fun i => S i = true).card := by
  have h1 : enc n S ≡ ∑ i ∈ Finset.range n, (S i).toNat [MOD 255] := by
    unfold enc pk
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine Nat.ModEq.add (ih (by omega)) ?_
      have : 256 ^ n ≡ 1 ^ n [MOD 255] := Nat.ModEq.pow n (by decide)
      simpa using this.mul_left (S n).toNat
  have h2 : ∑ i ∈ Finset.range n, (S i).toNat = ((Finset.range n).filter fun i => S i = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases S i <;> rfl
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hn)

/-- `gcd` with `256 ^ n` finds the least element of a nonempty set. -/
theorem enc_low {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) :
    ∃ b < n, S b = true ∧ (∀ i < b, S i = false) ∧ Nat.gcd (enc n S) (256 ^ n) = 256 ^ b := by
  have hex : ∃ b, b < n ∧ S b = true := by
    by_contra hc
    apply h
    rw [enc_eq_zero]
    intro i hi
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩
  classical
  let b := Nat.find hex
  obtain ⟨hb, hS⟩ := Nat.find_spec hex
  have hmin : ∀ i < b, S i = false := by
    intro i hi
    by_contra hS'
    exact Nat.find_min hex hi ⟨lt_trans hi hb, by simpa using hS'⟩
  refine ⟨b, hb, hS, hmin, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, enc n S = 256 ^ b * (1 + 2 * u) := by
    have key : ∀ m, b < m → ∃ u, enc m S = 256 ^ b * (1 + 2 * u) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨0, ?_⟩
        unfold enc
        rw [Nat.succ_eq_add_one, pk_succ]
        have : pk b (fun i => (S i).toNat) = 0 := by
          have := enc_eq_zero (n := b) (S := S) |>.mpr hmin
          exact this
        rw [this, show S b = true from hS]; simp
      | succ m hm ih =>
        obtain ⟨u, hu⟩ := ih
        have hm' : b < m := hm
        refine ⟨u + (S m).toNat * 256 ^ (m - b - 1) * 128, ?_⟩
        have e : 256 ^ m = 256 ^ b * (256 ^ (m - b - 1) * 256) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have : enc (m + 1) S = enc m S + (S m).toNat * 256 ^ m := pk_succ _ _
        rw [this, hu, e]; ring
    exact key n hb
  have e : 256 ^ n = 256 ^ b * 256 ^ (n - b) := by rw [← pow_add]; congr 1; omega
  rw [hu, e, Nat.gcd_mul_left]
  have : Nat.Coprime (1 + 2 * u) (256 ^ (n - b)) := by
    rw [pow256]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ⟨u, by ring⟩)
  rw [this.gcd_eq_one, Nat.mul_one]

/-- One period of a two-period word, read after a shift: `γ ((j + n - i) % n)` in lane `j`. -/
theorem shift_bit {n : ℕ} (γ : ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((enc (2 * n) (fun k => γ (k % n)) * 256 ^ i) >>> (8 * n)).testBit (8 * j) =
      γ ((j + n - i) % n) := by
  rw [Nat.testBit_shiftRight, pow256, Nat.mul_comm, Nat.testBit_two_pow_mul]
  rw [show 8 * n + 8 * j - 8 * i = 8 * (j + n - i) by omega, enc_bit _ (by omega)]
  simp; omega

/-- Lanes of a product of two packed words: a convolution, up to multiples of the top. -/
theorem enc_mul (n m : ℕ) (U B : ℕ → Bool) (hnm : n ≤ m) : ∃ q, enc n U * enc m B =
    pk m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) +
      256 ^ m * q := by
  induction n with
  | zero => exact ⟨0, by simp [enc, pk]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    have hstep : ∃ q', 256 ^ n * enc m B =
        pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) + 256 ^ m * q' := by
      refine ⟨pk n (fun i => (B (m - n + i)).toNat), ?_⟩
      have e1 : enc m B = pk (m - n) (fun i => (B i).toNat) +
          256 ^ (m - n) * pk n (fun i => (B (m - n + i)).toNat) := by
        unfold enc pk
        conv_lhs => rw [show m = m - n + n by omega, Finset.sum_range_add]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      have e2 : pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) =
          256 ^ n * pk (m - n) (fun i => (B i).toNat) := by
        unfold pk
        conv_lhs => rw [show m = n + (m - n) by omega, Finset.sum_range_add]
        rw [Finset.sum_eq_zero, Nat.zero_add, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          beta_reduce
          rw [pow_add, show n + i - n = i by omega]
          cases B i <;> simp
        · intro i hi
          have := Finset.mem_range.mp hi
          beta_reduce
          rw [if_neg (by omega), Nat.zero_mul]
      rw [e2, e1, Nat.mul_add, ← Nat.mul_assoc, ← pow_add, show n + (m - n) = m by omega]
    obtain ⟨q', hq'⟩ := hstep
    have e : enc (n + 1) U = enc n U + (U n).toNat * 256 ^ n := pk_succ _ _
    cases hU : U n
    · refine ⟨q, ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      rw [hq]; congr 1
      refine pk_congr fun k _ => ?_
      rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [hU])]
    · refine ⟨q + q', ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_true, Nat.one_mul]
      rw [Nat.add_mul, hq, hq', Nat.mul_add]
      have := pk_add m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card)
        (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0)
      have e3 : pk m (fun k => ((Finset.range (n + 1)).filter
          fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) = pk m (fun k =>
          ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card +
            (if n ≤ k ∧ B (k - n) = true then 1 else 0)) := by
        refine pk_congr fun k _ => ?_
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hk : n ≤ k ∧ B (k - n) = true
        · rw [if_pos ⟨hU, hk⟩, if_pos hk, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg (fun h => hk h.2), if_neg hk, Nat.add_zero]
      rw [e3, ← this]; ring

/-- How many elements `j` of `U` satisfy `β ((i + n - j) % n)`. -/
def killCount (n : ℕ) (β : ℕ → Bool) (U : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => U j = true ∧ β ((i + n - j) % n) = true).card

theorem testBit_seven {z : ℕ} (hz : z < 256) : z.testBit 7 = decide (128 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; norm_num; omega

/-- One multiplication and one addition compare all kill counts with `c`. -/
theorem kill_bit {n : ℕ} (hn : n ≤ 127) (β U : ℕ → Bool) {c i : ℕ} (hc : c ≤ 128) (hi : i < n) :
    ((enc n U * enc (2 * n) (fun k => β (k % n)) +
      (128 - c) * (enc n (fun _ => true) * 256 ^ n)) >>> (8 * n + 7)).testBit (8 * i) =
      decide (c ≤ killCount n β U i) := by
  obtain ⟨q, hq⟩ := enc_mul n (2 * n) U (fun k => β (k % n)) (by omega)
  set t : ℕ → ℕ := fun k => ((Finset.range n).filter
    fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card with ht
  have ht_le : ∀ k, t k ≤ n := fun k => (Finset.card_filter_le _ _).trans (by simp)
  have e1 : (128 - c) * (enc n (fun _ => true) * 256 ^ n) =
      pk (2 * n) (fun k => if n ≤ k then 128 - c else 0) := by
    have h0 : ∑ k ∈ Finset.range n, (if n ≤ k then 128 - c else 0) * 256 ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [if_neg (by omega), Nat.zero_mul]
    unfold enc pk
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, h0, Nat.zero_add,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [if_pos (by omega), pow_add, Bool.toNat_true]; ring
  have e2 : t (i + n) = killCount n β U i := by
    simp only [ht, killCount]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    have := Finset.mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by omega, h.2⟩
  rw [hq, e1, Nat.add_right_comm, pk_add, Nat.testBit_shiftRight,
    show 8 * n + 7 + 8 * i = 8 * (i + n) + 7 by omega,
    pk_testBit _ q (by omega) (by omega)]
  · rw [if_pos (by omega)]
    change (t (i + n) + (128 - c)).testBit 7 = _
    have := ht_le (i + n)
    rw [testBit_seven (by omega), e2]
    rw [e2] at this
    congr 1
    apply propext
    omega
  · intro k _
    have := ht_le k
    change t k + (if n ≤ k then 128 - c else 0) < 256
    split <;> omega

/-! ### Engine A: covers of `Z/n` by 8 translates of a fixed set

Index `i` stands for the residues `±g^i`, `n = p / 2`. Speed `i` is bad at time `j` iff `β ((i + n - j) % n)`. All kill counts of a
search node come from one multiplication of packed words. Big words are passed on unevaluated: the kernel caches their value,
and the hash of a literal would only see its low 64 bits (observation by lr-weak).
The order of the differences is the ratio order of @huurou. -/

/-- candidates of `V` with at least `j` kills, `T` = packed kill counts -/
def cand (O H7 T V j : Nat) : Nat :=
  Nat.land V (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 128 j) O)) H7)

/-- run `child b V` for every element `b` of `C`, removing it from `V` afterwards -/
def loop (P : Nat) (child : Nat → Nat → Bool) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun C _ => Nat.beq C 0)
    (fun _ ih C V => Bool.rec (motive := fun _ => Bool)
      ((fun b => Bool.rec (motive := fun _ => Bool) false (ih (Nat.sub C b) (Nat.sub V b)) (child b V))
        (Nat.gcd C P))
      true (Nat.beq C 0)) fuel

/-- heavy candidates first: thresholds `c + 2 j`, `j` descending -/
def levels (P O H7 T c : Nat) (child : Nat → Nat → Nat → Bool) (k : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun j ih V => (fun C =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (ih (Nat.sub V C))
          (loop P (child (Nat.add c (Nat.succ (Nat.mul 2 j)))) (Nat.mod C 255) C V))
        (ih V) (Nat.beq C 0))
      (cand O H7 T V (Nat.add c (Nat.mul 2 j)))) k

/-- an open time with few killers (as a power of 256), or 0 -/
def pick (P O H7 U E : Nat) (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih j => (fun X =>
      Bool.rec (motive := fun _ => Nat) (Nat.gcd X P) (ih (Nat.succ j)) (Nat.beq X 0))
      (Nat.xor U (cand O H7 E U j))) fuel

/-- the indices of the chosen powers of 256, as literals -/
def leafL (lift : List Nat → Bool) (acc : List Nat) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun b _ ih k => Nat.rec (motive := fun _ => Bool) false (fun m _ => ih (fun l => k (List.cons m l)))
      (Nat.div (Nat.add (Nat.mod b 65025) 254) 255)) acc lift

/-- `r` elements are still to be chosen from `V` such that they kill all times in `U` -/
def node (P H H7 O B2 R2 G2 N2 : Nat) (lift : List Nat → Bool) (r : Nat) :
    Nat → Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Bool) (fun _ _ _ acc => leafL lift acc)
    (fun r ih J U V acc =>
      (fun T c =>
      (fun C =>
      Bool.rec (motive := fun _ => Bool)
      ((fun child =>
      Bool.rec (motive := fun _ => Bool)
        ((fun t => Bool.rec (motive := fun _ => Bool)
          ((fun D => loop P (child J) (Nat.mod D 255) D V)
            (Nat.land V (Nat.shiftRight (Nat.mul B2 t) H)))
          (levels P O H7 T c child (Nat.succ (Nat.div (Nat.sub J c) 2)) V)
          (Nat.beq t 0))
        (pick P O H7 U (Nat.mul V R2) (Nat.sub (Nat.mod C 255) 1) 1))
        (loop P (child J) (Nat.mod C 255) C V)
        (Nat.ble r 1))
        (fun j b V => ih j (Nat.land U (Nat.shiftRight (Nat.mul G2 b) H))
          (Nat.land V (Nat.shiftRight (Nat.mul N2 b) H)) (List.cons b acc)))
      true (Nat.beq C 0))
      (cand O H7 T V c))
      (Nat.mul U B2) (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) r

def forceN {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x

def bitAt (m k : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1

/-- packed set, built by a loop -/
def mkE (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.mul (Bool.toNat (f k)) (Nat.pow 256 k))) n

/-- all differences `±d`, `d` in the list, as a bit mask -/
def forb (n : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.lor ih (Nat.lor (Nat.pow 2 d) (Nat.pow 2 (Nat.mod (Nat.sub n d) n)))) ds

/-- all covers that contain `0` and `d` and no difference from `pre` -/
def cls (n BM : Nat) (lift : List Nat → Bool) (pre : List Nat) (d : Nat) : Bool :=
  forceN (forb n pre) fun F =>
  forceN (Nat.pow 256 n) fun P =>
  forceN (Nat.mul (mkE n fun _ => true) P) fun O =>
  forceN (mkE (Nat.mul 2 n) fun k => bitAt BM (Nat.mod k n)) fun B2 =>
  forceN (mkE (Nat.mul 2 n) fun k => bitAt BM (Nat.mod (Nat.sub n (Nat.mod k n)) n)) fun R2 =>
  forceN (mkE (Nat.mul 2 n) fun k => Bool.not (bitAt BM (Nat.mod (Nat.sub n (Nat.mod k n)) n))) fun G2 =>
  forceN (mkE (Nat.mul 2 n) fun k => Bool.not (bitAt F (Nat.mod k n))) fun N2 =>
  forceN (Nat.land (Nat.land (mkE n fun _ => true) (Nat.shiftRight (Nat.mul G2 (Nat.pow 256 0)) (Nat.mul 8 n)))
    (Nat.shiftRight (Nat.mul G2 (Nat.pow 256 d)) (Nat.mul 8 n))) fun U =>
  forceN (Nat.land (Nat.land (mkE n fun _ => true) (Nat.shiftRight (Nat.mul N2 (Nat.pow 256 0)) (Nat.mul 8 n)))
    (Nat.shiftRight (Nat.mul N2 (Nat.pow 256 d)) (Nat.mul 8 n))) fun V =>
  node P (Nat.mul 8 n) (Nat.add (Nat.mul 8 n) 7) O B2 R2 G2 N2 lift 6 (Nat.div (Nat.mod B2 255) 2) U V
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

/-- the classes of the differences number `a, ..., a + m - 1` of `ds` -/
def seg (n BM : Nat) (lift : List Nat → Bool) (ds : List Nat) (a m : Nat) : Bool :=
  (List.range m).all fun k => bif Nat.blt (a + k) ds.length then cls n BM lift (ds.take (a + k)) (ds.getD (a + k) 0) else true

/-! #### Soundness -/

theorem forceN_eq {α : Type} (x : Nat) (f : Nat → α) : forceN x f = f x := by cases x <;> rfl

theorem mkE_eq (n : Nat) (f : Nat → Bool) : mkE n f = enc n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (· + (f n).toNat * 256 ^ n) ih).trans (pk_succ n _).symm

theorem bitAt_eq (m k : Nat) : bitAt m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bitAt, ← Nat.shiftRight_eq_div_pow]
  change Nat.beq ((m >>> k) % 2) 1 = _
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem beq0 (x : Nat) : Nat.beq x 0 = decide (x = 0) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem killCount_le (n : ℕ) (β U : ℕ → Bool) (i : ℕ) : killCount n β U i ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem cand_eq {n : ℕ} (hn : n ≤ 127) (β U V : ℕ → Bool) (j : ℕ) :
    cand (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) (enc n U * enc (2 * n) fun k => β (k % n)) (enc n V) j =
      enc n fun i => V i && decide (j ≤ killCount n β U i) := by
  change enc n V &&& ((enc n U * enc (2 * n) (fun k => β (k % n)) +
      (128 - j) * (enc n (fun _ => true) * 256 ^ n)) >>> (8 * n + 7)) = _
  rw [enc_and]
  refine enc_congr fun i hi => ?_
  congr 1
  rcases Nat.lt_or_ge 128 j with h | h
  · have := kill_bit hn β U (c := 128) (i := i) le_rfl hi
    rw [show 128 - j = 128 - 128 by omega, this]
    have := killCount_le n β U i
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · exact kill_bit hn β U h hi

/-- `M` lies in the set `V` of indices below `n` -/
def Sub (n : ℕ) (M : List ℕ) (V : ℕ → Bool) : Prop := ∀ y ∈ M, y < n ∧ V y = true

theorem loop_spec {n : ℕ} (child : Nat → Nat → Bool) (M : List ℕ) (fuel : ℕ) :
    ∀ C V : ℕ → Bool, (∀ i < n, C i = true → V i = true) → Sub n M V →
      loop (256 ^ n) child fuel (enc n C) (enc n V) = true →
      (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ ∀ y ∈ M, C y = false := by
  induction fuel with
  | zero =>
    intro C V _ hM h
    right
    have h' : Nat.beq (enc n C) 0 = true := h
    rw [Nat.beq_eq, enc_eq_zero] at h'
    exact fun y hy => h' y (hM y hy).1
  | succ f ih =>
    intro C V hCV hM h
    by_cases h0 : enc n C = 0
    · right
      rw [enc_eq_zero] at h0
      exact fun y hy => h0 y (hM y hy).1
    · obtain ⟨b, hb, hCb, _, hg⟩ := enc_low h0
      have h' : (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (loop (256 ^ n) child f (enc n C - Nat.gcd (enc n C) (256 ^ n)) (enc n V - Nat.gcd (enc n C) (256 ^ n)))
          (child (Nat.gcd (enc n C) (256 ^ n)) (enc n V))) true (Nat.beq (enc n C) 0) : Bool) = true := h
      rw [beq0, decide_eq_false h0, hg] at h'
      by_cases hbM : b ∈ M
      · left
        refine ⟨b, hbM, V, ?_, hM⟩
        cases hc : child (256 ^ b) (enc n V)
        · rw [hc] at h'; exact Bool.noConfusion (show false = true from h')
        · rfl
      · cases hc : child (256 ^ b) (enc n V)
        · rw [hc] at h'; exact Bool.noConfusion (show false = true from h')
        · rw [hc] at h'
          have h2 : loop (256 ^ n) child f (enc n C - 256 ^ b) (enc n V - 256 ^ b) = true := h'
          rw [enc_sub_single hb hCb, enc_sub_single hb (hCV b hb hCb)] at h2
          have hne : ∀ y ∈ M, y ≠ b := fun y hy e => hbM (e ▸ hy)
          rcases ih _ _ (fun i hi hC => by
              simp only [Bool.and_eq_true] at hC ⊢; exact ⟨hCV i hi hC.1, hC.2⟩)
            (fun y hy => ⟨(hM y hy).1, by simp [(hM y hy).2, hne y hy]⟩) h2 with h3 | h3
          · exact Or.inl h3
          · right
            intro y hy
            have := h3 y hy
            simpa [hne y hy] using this

theorem levels_spec {n : ℕ} (hn : n ≤ 127) (β U : ℕ → Bool) (c : ℕ) (child : Nat → Nat → Nat → Bool) (M : List ℕ) (k : ℕ) :
    ∀ V : ℕ → Bool, Sub n M V →
      levels (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) (enc n U * enc (2 * n) fun k => β (k % n)) c child
        k (enc n V) = true →
      (∃ x ∈ M, ∃ j V1, child j (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ k = 0 ∨
        ∀ y ∈ M, killCount n β U y < c := by
  induction k with
  | zero => intro V _ _; exact Or.inr (Or.inl rfl)
  | succ k ih =>
    intro V hM h
    set C := enc n fun i => V i && decide (c + 2 * k ≤ killCount n β U i) with hC
    have h' : (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (levels (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) (enc n U * enc (2 * n) fun k => β (k % n)) c child
            k (enc n V - C))
          (loop (256 ^ n) (child (c + (2 * k).succ)) (C % 255) C (enc n V)))
        (levels (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) (enc n U * enc (2 * n) fun k => β (k % n)) c child
            k (enc n V)) (Nat.beq C 0) : Bool) = true := by
      rw [hC, ← cand_eq hn]; exact h
    have done : ∀ V' : ℕ → Bool, Sub n M V' →
        levels (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) (enc n U * enc (2 * n) fun k => β (k % n)) c child
          k (enc n V') = true → (∀ y ∈ M, killCount n β U y < c + 2 * k) →
        (∃ x ∈ M, ∃ j V1, child j (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ k + 1 = 0 ∨
          ∀ y ∈ M, killCount n β U y < c := by
      intro V' hM' hl hlt
      rcases ih V' hM' hl with h1 | h1 | h1
      · exact Or.inl h1
      · subst h1; exact Or.inr (Or.inr hlt)
      · exact Or.inr (Or.inr h1)
    have hnot : (∀ y ∈ M, (V y && decide (c + 2 * k ≤ killCount n β U y)) = false) →
        ∀ y ∈ M, killCount n β U y < c + 2 * k := by
      intro hh y hy
      have := hh y hy
      rw [(hM y hy).2, Bool.true_and, decide_eq_false_iff_not] at this
      omega
    rw [beq0] at h'
    by_cases h0 : C = 0
    · rw [decide_eq_true h0] at h'
      rw [hC, enc_eq_zero] at h0
      exact done V hM h' (hnot fun y hy => h0 y (hM y hy).1)
    · rw [decide_eq_false h0] at h'
      cases hlo : loop (256 ^ n) (child (c + (2 * k).succ)) (C % 255) C (enc n V)
      · rw [hlo] at h'; exact Bool.noConfusion (show false = true from h')
      · rw [hlo] at h'
        rcases loop_spec (child (c + (2 * k).succ)) M (C % 255) _ V
          (fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1) hM hlo with ⟨x, hx, V1, h1, h2⟩ | h1
        · exact Or.inl ⟨x, hx, _, V1, h1, h2⟩
        · have h2 : levels (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7)
              (enc n U * enc (2 * n) fun k => β (k % n)) c child k (enc n V - C) = true := h'
          rw [hC, enc_sub (fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1)] at h2
          exact done _ (fun y hy => ⟨(hM y hy).1, by rw [h1 y hy, (hM y hy).2]; rfl⟩) h2 (hnot h1)

theorem pick_spec {n : ℕ} (O H7 E : ℕ) (U : ℕ → Bool) (fuel : ℕ) : ∀ j,
    pick (256 ^ n) O H7 (enc n U) E fuel j = 0 ∨
      ∃ b < n, U b = true ∧ pick (256 ^ n) O H7 (enc n U) E fuel j = 256 ^ b := by
  induction fuel with
  | zero => intro j; exact Or.inl rfl
  | succ f ih =>
    intro j
    set S : ℕ → Bool := fun i => U i ^^ (U i && ((E + (128 - j) * O) >>> H7).testBit (8 * i)) with hS
    have e : pick (256 ^ n) O H7 (enc n U) E (f + 1) j = (Bool.rec (motive := fun _ => Nat)
        (Nat.gcd (enc n S) (256 ^ n)) (pick (256 ^ n) O H7 (enc n U) E f (j + 1)) (Nat.beq (enc n S) 0) : Nat) := by
      rw [hS, ← enc_xor, ← enc_and]; rfl
    rw [e, beq0]
    by_cases h0 : enc n S = 0
    · rw [decide_eq_true h0]; exact ih (j + 1)
    · rw [decide_eq_false h0]
      obtain ⟨b, hb, hSb, _, hg⟩ := enc_low h0
      refine Or.inr ⟨b, hb, ?_, hg⟩
      simp only [hS] at hSb
      cases hU : U b
      · rw [hU] at hSb; exact absurd hSb (by simp)
      · rfl

theorem leafL_spec (A : List ℕ) (hA : ∀ i ∈ A, i ≤ 127) :
    ∀ lift : List ℕ → Bool, leafL lift (A.map fun i => 256 ^ i) = true → lift A = true := by
  induction A with
  | nil => exact fun lift h => h
  | cons a A ih =>
    intro lift h
    have key : ∀ a < 128, Nat.div (Nat.add (Nat.mod (256 ^ a) 65025) 254) 255 = a + 1 := by decide +kernel
    have h' : (Nat.rec (motive := fun _ => Bool) false
        (fun m _ => leafL (fun l => lift (m :: l)) (A.map fun i => 256 ^ i))
        (Nat.div (Nat.add (Nat.mod (256 ^ a) 65025) 254) 255) : Bool) = true := h
    rw [key a (by have := hA a (List.mem_cons_self ..); omega)] at h'
    exact ih (fun i hi => hA i (List.mem_cons_of_mem _ hi)) (fun l => lift (a :: l)) h'

theorem flip_mod {n i j : ℕ} (hi : i < n) (hj : j < n) : (n - (j + n - i) % n) % n = (i + n - j) % n := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [Nat.mod_eq_of_lt (show j + n - i < n by omega), show n - (j + n - i) = i - j by omega,
      show i + n - j = (i - j) + n by omega, Nat.add_mod_right]
  · rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - i < n by omega),
      show n - (j - i) = i + n - j by omega]

/-- some member of `M` kills at least the average number of open times -/
theorem heavy {n : ℕ} (β U : ℕ → Bool) (M : List ℕ)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ((Finset.range n).filter fun j => U j = true).card ≤ (M.map (killCount n β U)).sum := by
  induction M generalizing U with
  | nil =>
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [Finset.filter_eq_empty_iff]
      intro j hj hU
      obtain ⟨x, hx, _⟩ := hcov j (Finset.mem_range.mp hj) hU
      exact absurd hx (List.not_mem_nil)
  | cons a M ih =>
    let U' : ℕ → Bool := fun j => U j && !β ((a + n - j) % n)
    have h1 := ih U' (by
      intro j hj hU
      simp only [U', Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj hU.1
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩)
    have h2 : (M.map (killCount n β U')).sum ≤ (M.map (killCount n β U)).sum := by
      refine List.sum_le_sum fun x _ => Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, U', Bool.and_eq_true] at hj ⊢
      exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
    have h3 : ((Finset.range n).filter fun j => U j = true).card ≤
        killCount n β U a + ((Finset.range n).filter fun j => U' j = true).card := by
      unfold killCount
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_filter, U', Bool.and_eq_true, Bool.not_eq_true'] at hj ⊢
      cases hb : β ((a + n - j) % n)
      · exact Or.inr ⟨hj.1, hj.2, rfl⟩
      · exact Or.inl ⟨hj.1, hj.2, rfl⟩
    rw [List.map_cons, List.sum_cons]
    omega

theorem heavy_ex {n : ℕ} (β U : ℕ → Bool) (M : List ℕ) (r : ℕ) (hr : M.length = r + 1)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ∃ x ∈ M, (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) ≤ killCount n β U x := by
  by_contra hc
  have hc' : ∀ x ∈ M, killCount n β U x + 1 ≤ (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) := by
    intro x hx
    by_contra h
    exact hc ⟨x, hx, by omega⟩
  have h1 := heavy β U M hcov
  set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hcdef
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, killCount n β U x + 1 ≤ c) → (L.map (killCount n β U)).sum + L.length ≤ L.length * c := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have h3 := hL a (List.mem_cons_self ..)
      have h4 := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h3 := h2 M hc'
  rw [hr] at h3
  have h4 : (r + 1) * c ≤ ((Finset.range n).filter fun j => U j = true).card + r := Nat.mul_div_le _ _
  omega

theorem node_spec {n : ℕ} (hn : n ≤ 127) (β ν : ℕ → Bool) (R2 : ℕ) (lift : List ℕ → Bool) (r : ℕ) :
    ∀ (J : ℕ) (U V : ℕ → Bool) (A M : List ℕ), (∀ i ∈ A, i < n) →
      node (256 ^ n) (8 * n) (8 * n + 7) (enc n (fun _ => true) * 256 ^ n) (enc (2 * n) fun k => β (k % n)) R2
        (enc (2 * n) fun k => !β ((n - k % n) % n)) (enc (2 * n) fun k => ν (k % n)) lift r J (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true →
      M.length = r → Sub n M V → (∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) →
      (∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) →
      ∃ L : List ℕ, L.Perm (A ++ M) ∧ lift L = true := by
  induction r with
  | zero =>
    intro J U V A M hA h hM _ _ _
    rw [List.length_eq_zero_iff] at hM
    subst hM
    exact ⟨A, by rw [List.append_nil], leafL_spec A (fun i hi => by have := hA i hi; omega) lift h⟩
  | succ r ih =>
    intro J U V A M hA h hlen hMV hcov hν
    set P := 256 ^ n with hP
    set B2 := enc (2 * n) fun k => β (k % n) with hB2
    set G2 := enc (2 * n) fun k => !β ((n - k % n) % n) with hG2
    set N2 := enc (2 * n) fun k => ν (k % n) with hN2
    set O := enc n (fun _ => true) * 256 ^ n with hO
    set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hc
    set Cs : ℕ → Bool := fun i => V i && decide (c ≤ killCount n β U i) with hCs
    let child : Nat → Nat → Nat → Bool := fun j b W =>
      node P (8 * n) (8 * n + 7) O B2 R2 G2 N2 lift r j (enc n U &&& ((G2 * b) >>> (8 * n)))
        (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i)
    -- a successful child for some member of `M` is enough
    have fin : (∃ x ∈ M, ∃ j V1, child j (256 ^ x) (enc n V1) = true ∧ Sub n M V1) →
        ∃ L : List ℕ, L.Perm (A ++ M) ∧ lift L = true := by
      rintro ⟨x, hx, j, V1, h1, h2⟩
      have hxn := (hMV x hx).1
      have h3 : node P (8 * n) (8 * n + 7) O B2 R2 G2 N2 lift r j
          (enc n fun i => U i && !β ((n - (i + n - x) % n) % n))
          (enc n fun i => V1 i && ν ((i + n - x) % n)) ((x :: A).map fun i => 256 ^ i) = true := by
        have e1 : (enc n U &&& ((G2 * 256 ^ x) >>> (8 * n))) =
            enc n fun i => U i && !β ((n - (i + n - x) % n) % n) := by
          rw [enc_and]
          refine enc_congr fun i hi => ?_
          rw [hG2, shift_bit (fun k => !β ((n - k) % n)) hxn hi]
        have e2 : (enc n V1 &&& ((N2 * 256 ^ x) >>> (8 * n))) = enc n fun i => V1 i && ν ((i + n - x) % n) := by
          rw [enc_and]
          refine enc_congr fun i hi => ?_
          rw [hN2, shift_bit ν hxn hi]
        rw [← e1, ← e2]; exact h1
      obtain ⟨L, hL, hl⟩ := ih j _ _ (x :: A) (M.erase x)
        (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h3
        (by rw [List.length_erase_of_mem hx, hlen]; rfl)
        (fun y hy => by
          have hy' := List.mem_of_mem_erase hy
          refine ⟨(h2 y hy').1, ?_⟩
          rw [(h2 y hy').2, hν x hx y hy]; rfl)
        (fun j hj hU => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
          rw [flip_mod hxn hj] at hU
          obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
          refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
          rintro rfl
          rw [hU.2] at hb; exact absurd hb (by decide))
        (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
          rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
      refine ⟨L, hL.trans ?_, hl⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
    obtain ⟨x0, hx0, hheavy⟩ := heavy_ex β U M r hlen hcov
    -- the unfolded node
    have hcard : enc n U % 255 = ((Finset.range n).filter fun j => U j = true).card := enc_card (by omega) U
    have hcand : cand O (8 * n + 7) (enc n U * B2) (enc n V) c = enc n Cs := cand_eq hn β U V c
    have h' : (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          ((fun t => (Bool.rec (motive := fun _ => Bool)
            (loop P (child J) ((enc n V &&& ((B2 * t) >>> (8 * n))) % 255) (enc n V &&& ((B2 * t) >>> (8 * n))) (enc n V))
            (levels P O (8 * n + 7) (enc n U * B2) c child ((J - c) / 2).succ (enc n V)) (Nat.beq t 0) : Bool))
            (pick P O (8 * n + 7) (enc n U) (enc n V * R2) (enc n Cs % 255 - 1) 1))
          (loop P (child J) (enc n Cs % 255) (enc n Cs) (enc n V)) (Nat.ble r 1))
        true (Nat.beq (enc n Cs) 0) : Bool) = true := by
      rw [← hcand, hc, ← hcard]; exact h
    have hx0C : Cs x0 = true := by
      simp only [hCs, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(hMV x0 hx0).2, hheavy⟩
    have hne : enc n Cs ≠ 0 := by
      intro h0
      rw [enc_eq_zero] at h0
      rw [h0 x0 (hMV x0 hx0).1] at hx0C; exact absurd hx0C (by decide)
    have hCV : ∀ i < n, Cs i = true → V i = true := by
      intro i _ hi; simp only [hCs, Bool.and_eq_true] at hi; exact hi.1
    rw [beq0, decide_eq_false hne] at h'
    cases hb : Nat.ble r 1
    · rw [hb] at h'
      set t := pick P O (8 * n + 7) (enc n U) (enc n V * R2) (enc n Cs % 255 - 1) 1 with ht
      cases h0 : Nat.beq t 0
      · -- branch on an open time
        have h2 : loop P (child J) ((enc n V &&& ((B2 * t) >>> (8 * n))) % 255) (enc n V &&& ((B2 * t) >>> (8 * n)))
            (enc n V) = true := by
          have h3 : (Bool.rec (motive := fun _ => Bool)
            (loop P (child J) ((enc n V &&& ((B2 * t) >>> (8 * n))) % 255) (enc n V &&& ((B2 * t) >>> (8 * n))) (enc n V))
            (levels P O (8 * n + 7) (enc n U * B2) c child ((J - c) / 2).succ (enc n V)) (Nat.beq t 0) : Bool) = true := h'
          rw [h0] at h3; exact h3
        rcases pick_spec O (8 * n + 7) (enc n V * R2) U (enc n Cs % 255 - 1) 1 with h3 | ⟨b, hbn, hUb, h3⟩
        · rw [ht, h3] at h0; exact absurd h0 (by decide)
        · have h3' : t = 256 ^ b := h3
          rw [h3', enc_and] at h2
          have e : (enc n fun i => V i && ((B2 * 256 ^ b) >>> (8 * n)).testBit (8 * i)) =
              enc n fun i => V i && β ((i + n - b) % n) := by
            refine enc_congr fun i hi => ?_
            rw [hB2, shift_bit β hbn hi]
          rw [e] at h2
          rcases loop_spec (child J) M _ _ V (fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1) hMV h2 with
            ⟨x, hx, V1, h4, h5⟩ | h4
          · exact fin ⟨x, hx, J, V1, h4, h5⟩
          · obtain ⟨y, hy, hby⟩ := hcov b hbn hUb
            have := h4 y hy
            rw [(hMV y hy).2, hby] at this; exact absurd this (by decide)
      · have h2 : levels P O (8 * n + 7) (enc n U * B2) c child ((J - c) / 2).succ (enc n V) = true := by
          have h3 : (Bool.rec (motive := fun _ => Bool)
            (loop P (child J) ((enc n V &&& ((B2 * t) >>> (8 * n))) % 255) (enc n V &&& ((B2 * t) >>> (8 * n))) (enc n V))
            (levels P O (8 * n + 7) (enc n U * B2) c child ((J - c) / 2).succ (enc n V)) (Nat.beq t 0) : Bool) = true := h'
          rw [h0] at h3; exact h3
        rcases levels_spec hn β U c child M _ V hMV h2 with h3 | h3 | h3
        · exact fin h3
        · exact absurd h3 (Nat.succ_ne_zero _)
        · exact absurd (h3 x0 hx0) (by omega)
    · rw [hb] at h'
      have h2 : loop P (child J) (enc n Cs % 255) (enc n Cs) (enc n V) = true := h'
      rcases loop_spec (child J) M _ _ V hCV hMV h2 with ⟨x, hx, V1, h4, h5⟩ | h4
      · exact fin ⟨x, hx, J, V1, h4, h5⟩
      · rw [h4 x0 hx0] at hx0C; exact absurd hx0C (by decide)

theorem forb_bit (n : ℕ) (pre : List ℕ) (m : ℕ) :
    bitAt (forb n pre) m = true ↔ ∃ d ∈ pre, m = d ∨ m = (n - d) % n := by
  rw [bitAt_eq]
  induction pre with
  | nil => simp [forb]
  | cons d ds ih =>
    have e : forb n (d :: ds) = forb n ds ||| (2 ^ d ||| 2 ^ ((n - d) % n)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h.symm)
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inl h

/-- The check of one class: no uncovered case is left among the lists that contain `0, d` and avoid the differences `±pre`. -/
theorem cls_spec {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 127) (BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) (hd : d < n)
    (h : cls n BM lift pre d = true) (M : List ℕ) (hM : M.length = 6) (hMn : ∀ y ∈ M, y < n)
    (hcov : ∀ j < n, ∃ x ∈ 0 :: d :: M, bitAt BM ((x + n - j) % n) = true)
    (hν : ∀ x y R, (0 :: d :: M).Perm (x :: y :: R) → bitAt (forb n pre) ((y + n - x) % n) = false) :
    ∃ L : List ℕ, L.Perm (d :: 0 :: M) ∧ lift L = true := by
  set β := bitAt BM with hβ
  let ν : ℕ → Bool := fun k => !bitAt (forb n pre) k
  have rG : ∀ x < n, ∀ i < n, ((enc (2 * n) (fun k => !β ((n - k % n) % n)) * 256 ^ x) >>> (8 * n)).testBit (8 * i) =
      !β ((x + n - i) % n) := by
    intro x hx i hi
    rw [shift_bit (fun k => !β ((n - k) % n)) hx hi, flip_mod hx hi]
  have rN : ∀ x < n, ∀ i < n, ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ x) >>> (8 * n)).testBit (8 * i) =
      ν ((i + n - x) % n) := fun x hx i hi => shift_bit ν hx hi
  have h' : node (256 ^ n) (8 * n) (8 * n + 7) (enc n (fun _ => true) * 256 ^ n) (enc (2 * n) fun k => β (k % n))
      (enc (2 * n) fun k => β ((n - k % n) % n))
      (enc (2 * n) fun k => !β ((n - k % n) % n)) (enc (2 * n) fun k => ν (k % n)) lift 6
      ((enc (2 * n) fun k => β (k % n)) % 255 / 2)
      ((enc n (fun _ => true) &&& ((enc (2 * n) (fun k => !β ((n - k % n) % n)) * 256 ^ 0) >>> (8 * n))) &&&
        ((enc (2 * n) (fun k => !β ((n - k % n) % n)) * 256 ^ d) >>> (8 * n)))
      ((enc n (fun _ => true) &&& ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ 0) >>> (8 * n))) &&&
        ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ d) >>> (8 * n)))
      ([d, 0].map fun i => 256 ^ i) = true := by
    unfold cls at h
    simp only [forceN_eq, mkE_eq] at h
    exact h
  rw [enc_and, enc_and, enc_and, enc_and] at h'
  have hperm : ∀ y ∈ M, ν ((y + n - 0) % n) = true ∧ ν ((y + n - d) % n) = true := by
    intro y hy
    have p1 := List.perm_cons_erase hy
    have h1 := hν 0 y (d :: M.erase y) (((p1.cons d).trans (List.Perm.swap y d _)).cons 0)
    have h2 := hν d y (0 :: M.erase y) ((List.Perm.swap d 0 M).trans (((p1.cons 0).trans (List.Perm.swap y 0 _)).cons d))
    exact ⟨by simp only [ν, h1]; rfl, by simp only [ν, h2]; rfl⟩
  refine node_spec hn β ν _ lift 6 _ _ _ [d, 0] M ?_ h' hM ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption
  · intro y hy
    have hyn := hMn y hy
    refine ⟨hyn, ?_⟩
    simp only [rN 0 hn0 y hyn, rN d hd y hyn, (hperm y hy).1, (hperm y hy).2, Bool.and_self]
  · intro j hj hU
    simp only [rG 0 hn0 j hj, rG d hd j hj, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨x, hx, hb⟩ := hcov j hj
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hU.1] at hb; exact absurd hb (by decide)
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩
  · intro x hx y hy
    have p1 := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy).cons x)
    have h1 := hν x y (0 :: d :: (M.erase x).erase y) (((p1.cons d).cons 0).trans
      ((((List.Perm.swap x d _).trans ((List.Perm.swap y d _).cons x)).cons 0).trans
        ((List.Perm.swap x 0 _).trans ((List.Perm.swap y 0 _).cons x))))
    simp only [ν, h1]; rfl

/-- `ds` names every difference up to sign -/
def dsOK (n : ℕ) (ds : List ℕ) : Bool :=
  (ds.all fun d => Nat.blt d n) &&
    (List.range n).all fun j => ds.any fun d => Nat.beq j d || Nat.beq j (Nat.mod (Nat.sub n d) n)

/-- `BM` contains every bad logarithm -/
def bmOK (p g BM : ℕ) : Bool :=
  (List.range (p / 2)).all fun k => bitAt BM k ||
    (Nat.ble p (9 * (g ^ k % p)) && Nat.ble (9 * (g ^ k % p)) (8 * p))

/-- What the check of the class `d` gives: every cover with `0`, `d` and no difference from `±pre` passes `lift`. -/
def ClsOK (n BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) : Prop :=
  ∀ M : List ℕ, M.length = 6 → (∀ y ∈ M, y < n) →
    (∀ j < n, ∃ x ∈ 0 :: d :: M, bitAt BM ((x + n - j) % n) = true) →
    (∀ x y R, (0 :: d :: M).Perm (x :: y :: R) → bitAt (forb n pre) ((y + n - x) % n) = false) →
    ∃ L : List ℕ, L.Perm (d :: 0 :: M) ∧ lift L = true

/-- `lift` for the lists with sum `i` mod `q`; used to split the lifts of one class over `q` checks -/
def part (q i : ℕ) (lift : List ℕ → Bool) (L : List ℕ) : Bool :=
  bif Nat.beq (Nat.mod (List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a ih) L) q) i then lift L else true

/-- part `i` of `q` of class number `a` -/
def segP (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) (a q i : ℕ) : Bool :=
  cls n BM (part q i lift) (ds.take a) (ds.getD a 0)

theorem lsum_eq (L : List ℕ) : (List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a ih) L : ℕ) = L.sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.sum_cons, ← ih]; rfl

theorem parts_ok {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 127) (BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) (hd : d < n)
    (q : ℕ) (hq : 0 < q) (h : ∀ i < q, cls n BM (part q i lift) pre d = true) : ClsOK n BM lift pre d := by
  intro M h1 h2 h3 h4
  obtain ⟨L, hL, hl⟩ := cls_spec hn0 hn BM _ pre d hd (h ((d :: 0 :: M).sum % q) (Nat.mod_lt _ hq)) M h1 h2 h3 h4
  refine ⟨L, hL, ?_⟩
  have e : Nat.beq (Nat.mod L.sum q) ((d :: 0 :: M).sum % q) = true := by
    rw [Nat.beq_eq, ← hL.sum_eq]; rfl
  unfold part at hl
  rw [lsum_eq, e] at hl
  exact hl

/-- parts `0, ..., i - 1` of `q` of class number `a` are checked -/
def Parts (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) (a q : ℕ) : ℕ → Prop
  | 0 => True
  | i + 1 => segP n BM lift ds a q i = true ∧ Parts n BM lift ds a q i

theorem Parts.get {n BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} {a q : ℕ} : ∀ (m : ℕ), Parts n BM lift ds a q m →
    ∀ i < m, segP n BM lift ds a q i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, h, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact Parts.get m h.2 i h1
    · exact h.1

/-- All classes from number `a` on are checked: `(m, 0)` = the next `m` classes in one check, `(_, q + 1)` = the next class
in `q + 1` parts. -/
def Blocks (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | a, [] => ds.length ≤ a
  | a, (m, 0) :: ms => seg n BM lift ds a m = true ∧ Blocks n BM lift ds (a + m) ms
  | a, (_, q + 1) :: ms => Parts n BM lift ds a (q + 1) (q + 1) ∧ Blocks n BM lift ds (a + 1) ms

theorem Blocks.get {n BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (hn0 : 0 < n) (hn : n ≤ 127) (hds : ∀ d ∈ ds, d < n) :
    ∀ (ms : List (ℕ × ℕ)) (a : ℕ), Blocks n BM lift ds a ms →
    ∀ k, a ≤ k → ∀ hk : k < ds.length, ClsOK n BM lift (ds.take k) ds[k]
  | [], a, h, k, hak, hk => by have h' : ds.length ≤ a := h; omega
  | (m, 0) :: ms, a, h, k, hak, hk => by
    rcases Nat.lt_or_ge k (a + m) with h1 | h1
    · have h2 := List.all_eq_true.mp h.1 (k - a) (List.mem_range.mpr (by omega))
      rw [show a + (k - a) = k by omega, show Nat.blt k ds.length = true from Nat.ble_eq.mpr hk] at h2
      have h3 : cls n BM lift (ds.take k) (ds.getD k 0) = true := h2
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact cls_spec hn0 hn BM lift _ _ (hds _ (List.getElem_mem hk)) h3
    · exact Blocks.get hn0 hn hds ms (a + m) h.2 k h1 hk
  | (_, q + 1) :: ms, a, h, k, hak, hk => by
    rcases Nat.eq_or_lt_of_le hak with rfl | h1
    · refine parts_ok hn0 hn BM lift _ _ (hds _ (List.getElem_mem hk)) (q + 1) (Nat.succ_pos q) fun i hi => ?_
      have h3 := Parts.get (q + 1) h.1 i hi
      unfold segP at h3
      rwa [List.getD_eq_getElem _ _ hk] at h3
    · exact Blocks.get hn0 hn hds ms (a + 1) h.2 k h1 hk

theorem shift_shift (n i a b : ℕ) : ((i + a) % n + b) % n = (i + (a + b)) % n := by rw [Nat.mod_add_mod, Nat.add_assoc]

theorem search_spec {p g BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (ms : List (ℕ × ℕ)) (hn0 : 0 < p / 2) (hn : p / 2 ≤ 127)
    (hb : bmOK p g BM = true) (hds : dsOK (p / 2) ds = true) (hc : Blocks (p / 2) BM lift ds 0 ms) :
    LogSearchSpec p g lift := by
  intro P hperm hshift htime hlift l hlen hl
  set n := p / 2 with hndef
  by_cases hgood : ∃ t < n, ∀ i ∈ l, ¬ badLog p g ((i + t) % n)
  · obtain ⟨t, ht, h⟩ := hgood
    exact htime t l ht h
  have hbad : ∀ t < n, ∃ i ∈ l, bitAt BM ((i + t) % n) = true := by
    intro t ht
    by_contra hcon
    refine hgood ⟨t, ht, fun i hi hbl => hcon ⟨i, hi, ?_⟩⟩
    have h1 := List.all_eq_true.mp hb ((i + t) % n) (List.mem_range.mpr (Nat.mod_lt _ hn0))
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (show good p 1 (g ^ ((i + t) % n) % p) by
        unfold good; rw [Nat.one_mul, Nat.mod_mod]; exact h1) hbl
  simp only [dsOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at hds
  obtain ⟨hdn, hdall⟩ := hds
  have hdn' : ∀ d ∈ ds, d < n := fun d hd => Nat.ble_eq.mp (hdn d hd)
  -- a translate of `l` contains `0` and the `k`-th difference
  let Q : ℕ → Prop := fun k => ∃ hk : k < ds.length, ∃ c M, (l.map fun i => (i + c) % n).Perm (0 :: ds[k] :: M)
  have pair : ∀ c x y M, (l.map fun i => (i + c) % n).Perm (x :: y :: M) → ∀ k, ∀ hk : k < ds.length,
      (y + n - x) % n = ds[k] ∨ (y + n - x) % n = (n - ds[k]) % n → Q k := by
    intro c x y M h k hk hor
    have hmem : ∀ z ∈ x :: y :: M, z < n := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (h.mem_iff.mpr hz)
      exact Nat.mod_lt _ hn0
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    have hdk := hdn' _ (List.getElem_mem hk)
    have main : ∀ x y, x < n → y < n → (l.map fun i => (i + c) % n).Perm (x :: y :: M) → (y + n - x) % n = ds[k] → Q k := by
      intro x y hx hy h he
      refine ⟨hk, c + (n - x), M.map fun i => (i + (n - x)) % n, ?_⟩
      have h1 := h.map fun i => (i + (n - x)) % n
      rw [List.map_map] at h1
      have e : ((fun i => (i + (n - x)) % n) ∘ fun i => (i + c) % n) = fun i => (i + (c + (n - x))) % n := by
        funext i; exact shift_shift n i c (n - x)
      rw [e, List.map_cons, List.map_cons, show x + (n - x) = n by omega, Nat.mod_self,
        show y + (n - x) = y + n - x by omega, he] at h1
      exact h1
    rcases hor with he | he
    · exact main x y hx hy h he
    · refine main y x hy hx (h.trans (List.Perm.swap y x M)) ?_
      have := flip_mod (n := n) hy hx
      have h2 := flip_mod (n := n) hx hy
      rw [← h2, he]
      rcases Nat.eq_zero_or_pos ds[k] with h0 | h0
      · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show n - ds[k] < n by omega), show n - (n - ds[k]) = ds[k] by omega, Nat.mod_eq_of_lt hdk]
  have hex : ∃ k, Q k := by
    obtain ⟨x, y, M, hlM⟩ : ∃ x y M, l = x :: y :: M := by
      match l, hlen with
      | x :: y :: M, _ => exact ⟨x, y, M, rfl⟩
    have e : (l.map fun i => (i + 0) % n) = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun i hi => by rw [Nat.add_zero, Nat.mod_eq_of_lt (hl i hi)]; rfl
    obtain ⟨d, hd, hor⟩ := hdall ((y + n - x) % n) (Nat.mod_lt _ hn0)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    exact ⟨k, pair 0 x y M (by rw [e, hlM]) k hk hor⟩
  classical
  obtain ⟨hk, c, M, hM⟩ := Nat.find_spec hex
  have hmin := fun k' (h : k' < Nat.find hex) => Nat.find_min hex h
  set k := Nat.find hex with hkdef
  have hMn : ∀ z ∈ 0 :: ds[k] :: M, z < n := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hM.mem_iff.mpr hz)
    exact Nat.mod_lt _ hn0
  obtain ⟨L, hL, hlL⟩ := Blocks.get hn0 hn hdn' ms 0 hc k (Nat.zero_le _) hk M
    (by have := hM.length_eq; rw [List.length_map, hlen] at this; simp only [List.length_cons] at this; omega)
    (fun y hy => hMn y (by simp [hy]))
    (by
      intro j hj
      obtain ⟨i, hi, hb⟩ := hbad ((c + (n - j)) % n) (Nat.mod_lt _ hn0)
      refine ⟨(i + c) % n, hM.mem_iff.mp (List.mem_map.mpr ⟨i, hi, rfl⟩), ?_⟩
      rw [show (i + c) % n + n - j = (i + c) % n + (n - j) by omega, shift_shift]
      rwa [Nat.add_mod_mod] at hb)
    (by
      intro x y R hR
      by_contra hcon
      rw [Bool.not_eq_false, forb_bit] at hcon
      obtain ⟨d, hd, hor⟩ := hcon
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hd
      rw [List.length_take] at hk'
      rw [List.getElem_take] at hor
      exact hmin k' (by omega) (pair c x y R (hM.trans hR) k' (by omega) hor))
  apply hshift c
  refine hperm L _ (hL.trans ((List.Perm.swap 0 ds[k] M).trans hM.symm)) (hlift L ?_ ?_ hlL)
  · have := hM.length_eq
    rw [List.length_map, hlen] at this
    rw [hL.length_eq]; simpa using this.symm
  · intro i hi
    refine hMn i ?_
    have := hL.mem_iff.mp hi
    simp only [List.mem_cons] at this ⊢
    tauto

/-! ### Engine B: the lift mod `9p`

A multiset of eight residues `g ^ i` without a common good time mod `p` is lifted at once for all digit vectors.
One packed number has a lane for every vector of digits mod 3 (`3 ^ 8` lanes); a lane holds the good times `s = 3 m`
that are left after intersecting the rows of the eight speeds. Lanes that end up empty are listed by `walk` and go
through the same test with the digits mod 9 and the times prime to 3. -/

namespace B

/-- bits `f 0 .. f (n-1)` packed in one number -/
def bitsR (f : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => Nat.add acc (bif f k then Nat.pow 2 k else 0)) n

/-- `n` lanes of width `W`, each holding 1 -/
def rep (W n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- the number below `9 p` that is `r` mod `p` and `e` mod 9 lies in `[p, 8 p]` -/
def gv (p r e : ℕ) : Bool :=
  (fun v => Nat.ble p v && Nat.ble v (Nat.mul 8 p))
    (Nat.add r (Nat.mul p (Nat.mod (Nat.mul (Nat.add e (Nat.mul 8 r)) (Nat.pow p 5)) 9)))

/-- base word: bit `k` says whether a product `g ^ k` mod `p`, `e` mod 9 is good (two periods) -/
def base (p g e : ℕ) : ℕ :=
  bitsR (fun k => gv p (Nat.mod (Nat.pow g k) p) e) (Nat.mul 2 (Nat.sub p 1))

/-- one period of the base word, shifted by the logarithm `i` -/
def seg (p g i e : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (base p g (Nat.mod e 9)) i) (Nat.pow 2 (Nat.sub p 1))

/-- good times `s = 3 m` for a speed `g ^ i` mod `p`, `d` mod 3; the top bit is the time `3 p` -/
def row3 (p g i d : ℕ) : ℕ :=
  Nat.add (seg p g i (Nat.mul 3 d)) (bif Nat.beq d 0 then 0 else Nat.pow 2 (Nat.sub p 1))

/-- good times prime to 3 for a speed `g ^ i` mod `p`, `c` mod 9; the top bit is the time `p` -/
def row9 (p g i c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (seg p g i c)
    (Nat.mul (seg p g i (Nat.mul 2 c)) (Nat.pow 2 (Nat.sub p 1))))
    (Nat.mul (seg p g i (Nat.mul 4 c)) (Nat.pow 2 (Nat.mul 2 (Nat.sub p 1)))))
    (bif Nat.beq c 0 then 0 else Nat.pow 2 (Nat.mul 3 (Nat.sub p 1)))

/-- lanes `v < 3 ^ 8` (first `N` of them): lane `v` holds `r_d`, `d` = ternary digit of `v` with weight `q` -/
def blk (W N q m r0 r1 r2 : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.add (Nat.add (Nat.mul r0 (rep W q))
    (Nat.mul (Nat.mul r1 (rep W q)) (Nat.pow 2 (Nat.mul W q))))
    (Nat.mul (Nat.mul r2 (rep W q)) (Nat.pow 2 (Nat.mul (Nat.mul W q) 2))))
    (rep (Nat.mul (Nat.mul W q) 3) m)) (Nat.pow 2 (Nat.mul W N))

def pw3 (k : ℕ) : ℕ := Nat.pow 3 k

def L3 : ℕ := 4374
def L9 : ℕ := 6561

def blk3 (p g k a : ℕ) : ℕ :=
  blk (Nat.succ p) L3 (pw3 (Nat.sub 7 k)) (pw3 k)
    (row3 p g a 0) (row3 p g a 1) (row3 p g a 2)

def W9 (p : ℕ) : ℕ := Nat.sub (Nat.mul 3 p) 1

def blk9 (p g k a v : ℕ) : ℕ :=
  blk (W9 p) L9 (pw3 (Nat.sub 7 k)) (pw3 k)
    (row9 p g a v) (row9 p g a (Nat.add v 3)) (row9 p g a (Nat.add v 6))

/-- evaluate a small number to a literal before it is used -/
def force (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- common good times mod-3 level, all digit vectors at once -/
def all3 (p g n : ℕ) (l : List ℕ) : ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ) (fun _ => Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ p) L3)) 1)
    (fun k ih l => List.rec (motive := fun _ => ℕ) 0 (fun x t _ => Nat.land (force x (blk3 p g k)) (ih t)) l) n l

def all9 (p g n : ℕ) (l v : List ℕ) : ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ)
    (fun _ _ => Nat.sub (Nat.pow 2 (Nat.mul (W9 p) L9)) 1)
    (fun k ih l v => List.rec (motive := fun _ => ℕ) 0 (fun x t _ =>
      List.rec (motive := fun _ => ℕ) 0 (fun d u _ => Nat.land (force x (fun y => blk9 p g k y d)) (ih t u)) v) l) n l v

def full3 (p : ℕ) : ℕ := Nat.mul (rep (Nat.succ p) L3) (Nat.sub (Nat.pow 2 p) 1)
def full9 (p : ℕ) : ℕ := Nat.mul (rep (W9 p) L9) (Nat.sub (Nat.pow 2 (Nat.sub (W9 p) 1)) 1)
def grd9 (p : ℕ) : ℕ := Nat.mul (rep (W9 p) L9) (Nat.pow 2 (Nat.sub (W9 p) 1))

/-- guard bits of the digit vectors with at most 5 zeros (`z` zeros so far, `k` digits to go) -/
def grdz (p k z : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun z => bif Nat.ble z 5 then Nat.pow 2 p else 0)
    (fun k ih z => Nat.add (Nat.add (ih (Nat.succ z)) (Nat.mul (ih z) (Nat.pow 2 (Nat.mul (Nat.succ p) (pw3 k)))))
      (Nat.mul (ih z) (Nat.pow 2 (Nat.mul (Nat.mul (Nat.succ p) (pw3 k)) 2)))) k z
def grd3 (p : ℕ) : ℕ := Nat.mod (grdz p 8 0) (Nat.pow 2 (Nat.mul (Nat.succ p) L3))

def ok9 (p g : ℕ) (l v : List ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.add (all9 p g 8 l v) (full9 p)) (grd9 p)) (grd9 p)

/-- every lane whose guard bit is set in `U` passes the mod-9 test -/
def walk (p g : ℕ) (l : List ℕ) (k U : ℕ) (v : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool)
    (fun U v => bif Nat.beq U 0 then true else ok9 p g l v)
    (fun k ih U v => bif Nat.beq U 0 then true else
      ih (Nat.mod U (Nat.pow 2 (Nat.mul (Nat.succ p) (pw3 k)))) (0 :: v) &&
      (ih (Nat.mod (Nat.shiftRight U (Nat.mul (Nat.succ p) (pw3 k))) (Nat.pow 2 (Nat.mul (Nat.succ p) (pw3 k)))) (1 :: v) &&
       ih (Nat.shiftRight U (Nat.mul (Nat.mul (Nat.succ p) (pw3 k)) 2)) (2 :: v))) k U v

def left3 (p g : ℕ) (l : List ℕ) : ℕ :=
  Nat.land (Nat.add (all3 p g 8 l) (full3 p)) (grd3 p)

def liftOK (p g : ℕ) (l : List ℕ) : Bool :=
  bif Nat.beq (left3 p g l) (grd3 p) then true
  else walk p g l 8 (Nat.xor (left3 p g l) (grd3 p)) []

/-! ### Facts about the lift tables -/

theorem bitsR_succ (f : ℕ → Bool) (n : ℕ) :
    bitsR f (n + 1) = bitsR f n + (bif f n then 2 ^ n else 0) := rfl

theorem bitsR_lt (f : ℕ → Bool) (n : ℕ) : bitsR f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [bitsR_succ, pow_succ]
    cases f n <;> simp <;> omega

theorem bitsR_testBit (f : ℕ → Bool) {n k : ℕ} (hk : k < n) : (bitsR f n).testBit k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : bitsR f (n + 1) = 2 ^ n * (f n).toNat + bitsR f n := by
      rw [bitsR_succ]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ (bitsR_lt f n)]
    rcases Nat.lt_or_ge k n with h | h
    · rw [if_pos h, ih h]
    · obtain rfl : k = n := by omega
      rw [if_neg (by omega), Nat.sub_self]
      cases f k <;> rfl

theorem pow_six_mod {p : ℕ} (h3 : ¬ 3 ∣ p) : p ^ 6 % 9 = 1 := by
  have h : p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 4 ∨ p % 9 = 5 ∨ p % 9 = 7 ∨ p % 9 = 8 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h | h | h <;> rw [h]

/-- The window test by residues mod `p` and mod `9`. -/
theorem gv_spec {p : ℕ} (hp : 0 < p) (h3 : ¬ 3 ∣ p) (x : ℕ) :
    gv p (x % p) (x % 9) = true ↔ p ≤ x % (9 * p) ∧ x % (9 * p) ≤ 8 * p := by
  have key : x % p + p * ((x % 9 + 8 * (x % p)) * p ^ 5 % 9) = x % (9 * p) := by
    have h1 : x % (9 * p) % p = x % p := Nat.mod_mul_left_mod x 9 p
    have h2 : x % (9 * p) % 9 = x % 9 := Nat.mod_mul_right_mod x 9 p
    have h4 : x % (9 * p) < 9 * p := Nat.mod_lt _ (by omega)
    generalize x % (9 * p) = v at *
    have h5 : v / p < 9 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
    have h6 := Nat.div_add_mod v p
    rw [← h1, ← h2]
    have h7 : (v % 9 + 8 * (v % p)) * p ^ 5 % 9 = v / p := by
      have e1 : (v % 9 + 8 * (v % p)) * p ^ 5 ≡ (v + 8 * (v % p)) * p ^ 5 [MOD 9] :=
        Nat.ModEq.mul_right _ (Nat.ModEq.add_right _ (Nat.mod_modEq v 9))
      have e2 : (v + 8 * (v % p)) * p ^ 5 = v / p * p ^ 6 + 9 * (v % p * p ^ 5) := by
        conv_lhs => rw [← h6]
        rw [show p * (v / p) + v % p + 8 * ((p * (v / p) + v % p) % p) =
          p * (v / p) + v % p + 8 * (v % p) by rw [h6]]
        ring
      have e3 : v / p * p ^ 6 ≡ v / p * 1 [MOD 9] :=
        Nat.ModEq.mul_left _ (pow_six_mod h3)
      have e4 : (v % 9 + 8 * (v % p)) * p ^ 5 ≡ v / p [MOD 9] := by
        refine e1.trans ?_
        rw [e2]
        have := e3.add_right (9 * (v % p * p ^ 5))
        refine this.trans ?_
        unfold Nat.ModEq; omega
      rw [e4, Nat.mod_eq_of_lt h5]
    rw [h7]; omega
  change (Nat.ble p (x % p + p * ((x % 9 + 8 * (x % p)) * p ^ 5 % 9)) &&
    Nat.ble (x % p + p * ((x % 9 + 8 * (x % p)) * p ^ 5 % 9)) (8 * p)) = true ↔ _
  rw [key, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]

theorem seg_lt (p g i e : ℕ) : seg p g i e < 2 ^ (p - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem seg_testBit {p g i e k : ℕ} (hi : i < p / 2) (hk : k < p - 1) :
    (seg p g i e).testBit k = gv p (g ^ (i + k) % p) (e % 9) := by
  change ((base p g (e % 9) >>> i) % 2 ^ (p - 1)).testBit k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hk, Bool.true_and]
  exact bitsR_testBit _ (show i + k < 2 * (p - 1) by omega)

/-- A time with prescribed residues mod `p` and mod `9`, read off the table. -/
theorem seg_time {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (g c k : ℕ) (hk : k < p - 1) :
    ∃ s, ∀ i y e, i < p / 2 → y % p = g ^ i % p → c * y % 9 = e % 9 →
      (seg p g i e).testBit k = true → p ≤ s * y % (9 * p) ∧ s * y % (9 * p) ≤ 8 * p := by
  have h3' : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have hcop : Nat.Coprime p 9 := by
    have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3'
    have h9 := (Nat.Coprime.pow_left 2 this).symm
    simpa using h9
  obtain ⟨s, hs1, hs2⟩ := Nat.chineseRemainder hcop (g ^ k) c
  refine ⟨s, fun i y e hi hy he hb => ?_⟩
  rw [seg_testBit hi hk] at hb
  rw [← gv_spec hp.pos h3']
  have e1 : s * y % p = g ^ (i + k) % p := by
    rw [pow_add, mul_comm (g ^ i)]
    exact Nat.ModEq.mul hs1 hy
  have e2 : s * y % 9 = e % 9 := by
    rw [← he]; exact Nat.ModEq.mul_right y hs2
  rw [e1, e2]; exact hb

/-- The time `c * p` only sees `y` mod `9`. -/
theorem top_time {p : ℕ} (c y : ℕ) (h : 1 ≤ c * y % 9) (h' : c * y % 9 ≤ 8) :
    p ≤ c * p * y % (9 * p) ∧ c * p * y % (9 * p) ≤ 8 * p := by
  have e : c * p * y % (9 * p) = p * (c * y % 9) := by
    rw [show c * p * y = p * (c * y) by ring, show 9 * p = p * 9 by ring, Nat.mul_mod_mul_left]
  rw [e]
  constructor <;> nlinarith

/-- Good times divisible by `3`, read off `row3`. -/
theorem row3_time {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (g : ℕ) {k : ℕ} (hk : k < p) :
    ∃ s, ∀ i y, i < p / 2 → y % p = g ^ i % p → (row3 p g i (y % 3)).testBit k = true →
      p ≤ s * y % (9 * p) ∧ s * y % (9 * p) ≤ 8 * p := by
  have hrow : ∀ i d, row3 p g i d = 2 ^ (p - 1) * (bif Nat.beq d 0 then 0 else 1) +
      seg p g i (3 * d) := by
    intro i d
    change seg p g i (3 * d) + (bif Nat.beq d 0 then 0 else 2 ^ (p - 1)) = _
    cases Nat.beq d 0 <;> simp [Nat.add_comm]
  rcases Nat.lt_or_ge k (p - 1) with h | h
  · obtain ⟨s, hs⟩ := seg_time hp h3 g 3 k h
    refine ⟨s, fun i y hi hy hb => hs i y (3 * (y % 3)) hi hy (by omega) ?_⟩
    rwa [hrow, Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_pos h] at hb
  · refine ⟨3 * p, fun i y _ _ hb => ?_⟩
    rw [hrow, Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      show k - (p - 1) = 0 by omega] at hb
    have : y % 3 ≠ 0 := by
      intro h0
      rw [h0] at hb
      exact absurd hb (by decide)
    exact top_time 3 y (by omega) (by omega)

/-- Good times prime to `3`, read off `row9`. -/
theorem row9_time {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (g : ℕ) {k : ℕ}
    (hk : k < 3 * (p - 1) + 1) :
    ∃ s, ∀ i y, i < p / 2 → y % p = g ^ i % p → (row9 p g i (y % 9)).testBit k = true →
      p ≤ s * y % (9 * p) ∧ s * y % (9 * p) ≤ 8 * p := by
  have hrow : ∀ i c, row9 p g i c = 2 ^ (p - 1) * (2 ^ (p - 1) * (2 ^ (p - 1) *
      (bif Nat.beq c 0 then 0 else 1) + seg p g i (4 * c)) + seg p g i (2 * c)) + seg p g i c := by
    intro i c
    change seg p g i c + seg p g i (2 * c) * 2 ^ (p - 1) + seg p g i (4 * c) * 2 ^ (2 * (p - 1)) +
      (bif Nat.beq c 0 then 0 else 2 ^ (3 * (p - 1))) = _
    rw [show 2 * (p - 1) = (p - 1) + (p - 1) by ring,
      show 3 * (p - 1) = (p - 1) + ((p - 1) + (p - 1)) by ring, pow_add, pow_add, pow_add]
    cases Nat.beq c 0 <;> simp <;> ring
  rcases Nat.lt_or_ge k (p - 1) with h | h
  · obtain ⟨s, hs⟩ := seg_time hp h3 g 1 k h
    refine ⟨s, fun i y hi hy hb => hs i y (y % 9) hi hy (by omega) ?_⟩
    rwa [hrow, Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_pos h] at hb
  rcases Nat.lt_or_ge k (2 * (p - 1)) with h' | h'
  · obtain ⟨s, hs⟩ := seg_time hp h3 g 2 (k - (p - 1)) (by omega)
    refine ⟨s, fun i y hi hy hb => hs i y (2 * (y % 9)) hi hy (by omega) ?_⟩
    rwa [hrow, Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_pos (by omega)] at hb
  rcases Nat.lt_or_ge k (3 * (p - 1)) with h'' | h''
  · obtain ⟨s, hs⟩ := seg_time hp h3 g 4 (k - (p - 1) - (p - 1)) (by omega)
    refine ⟨s, fun i y hi hy hb => hs i y (4 * (y % 9)) hi hy (by omega) ?_⟩
    rwa [hrow, Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_pos (by omega)] at hb
  · refine ⟨1 * p, fun i y _ _ hb => ?_⟩
    rw [hrow, Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      Nat.testBit_two_pow_mul_add _ (seg_lt _ _ _ _), if_neg (by omega),
      show k - (p - 1) - (p - 1) - (p - 1) = 0 by omega] at hb
    have : y % 9 ≠ 0 := by
      intro h0
      rw [h0] at hb
      exact absurd hb (by decide)
    exact top_time 1 y (by omega) (by omega)

/-- `n` lanes of width `W`, lane `i` holding `f i`. -/
def pkW (W n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)

theorem pkW_lt {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) : pkW W n f < 2 ^ (W * n) := by
  induction n with
  | zero => simp [pkW]
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    have e : pkW W (n + 1) f = pkW W n f + f n * 2 ^ (W * n) := Finset.sum_range_succ _ _
    rw [e, Nat.mul_succ, pow_add]
    nlinarith [Nat.mul_le_mul_right (2 ^ (W * n)) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h2)),
      Nat.mul_le_mul_right (2 ^ (W * n)) (Nat.succ_le_of_lt h2)]

theorem pkW_testBit {W n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) {i r : ℕ} (hi : i < n)
    (hr : r < W) : (pkW W n f).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : pkW W (n + 1) f = 2 ^ (W * n) * f n + pkW W n f := by
      unfold pkW; rw [Finset.sum_range_succ]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (pkW_lt fun a ha => hf a (by omega))]
    rcases Nat.lt_or_ge i n with h | h
    · have : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      rw [Nat.mul_succ] at this
      rw [if_pos (by omega)]
      exact ih (fun a ha => hf a (by omega)) h
    · obtain rfl : i = n := by omega
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem rep_eq {W : ℕ} (hW : 0 < W) (n : ℕ) : rep W n = ∑ i ∈ Finset.range n, 2 ^ (W * i) := by
  change (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have : (∑ i ∈ Finset.range n, 2 ^ (W * i)) * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih, Nat.mul_succ, pow_add, Nat.mul_sub]
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h4 : 2 ^ (W * n) * 1 ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_le_mul_left _ (by omega)
      omega
  rw [← this]
  exact Nat.mul_div_cancel _ (by omega)

/-- Repeating a block of `A` lanes `m` times. -/
theorem pkW_mul_rep {W A : ℕ} (hW : 0 < W) (hA : 0 < A) (m : ℕ) (f : ℕ → ℕ) :
    pkW W A f * rep (W * A) m = pkW W (A * m) fun i => f (i % A) := by
  rw [rep_eq (Nat.mul_pos hW hA)]
  induction m with
  | zero => simp [pkW]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    unfold pkW
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    beta_reduce
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add, pow_add, Nat.mul_assoc W A m]
    ring

/-- Lane `v` of a block word holds the row of the ternary digit of `v` with weight `q`. -/
theorem blk_bit {W N q m r0 r1 r2 v j : ℕ} (hW : 0 < W) (hq : 0 < q) (h0 : r0 < 2 ^ W)
    (h1 : r1 < 2 ^ W) (h2 : r2 < 2 ^ W) (hv : v < N) (hN : N ≤ 3 * q * m) (hj : j < W) :
    (blk W N q m r0 r1 r2).testBit (W * v + j) =
      ((if v / q % 3 = 0 then r0 else if v / q % 3 = 1 then r1 else r2) : ℕ).testBit j := by
  let f : ℕ → ℕ := fun d => if d = 0 then r0 else if d = 1 then r1 else r2
  have hf : ∀ d, f d < 2 ^ W := by
    intro d; simp only [f]; split
    · exact h0
    · split
      · exact h1
      · exact h2
  have hc : ∀ r, r * rep W q = pkW W q fun _ => r := by
    intro r; rw [rep_eq hW]; unfold pkW; rw [Finset.mul_sum]
  have e1 : r0 * rep W q + r1 * rep W q * 2 ^ (W * q) + r2 * rep W q * 2 ^ (W * q * 2) =
      pkW W (q * 3) fun i => f (i / q) := by
    rw [hc, hc, hc]
    unfold pkW
    rw [show q * 3 = q + q + q by ring, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        simp only [f, Nat.div_eq_of_lt this, if_true]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        have hd : (q + i) / q = 1 := by
          rw [Nat.add_div_left _ hq, Nat.div_eq_of_lt this]
        simp only [f, hd]
        rw [Nat.mul_add, pow_add]; simp; ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      have hd : (q + q + i) / q = 2 := by
        rw [Nat.add_assoc, Nat.add_div_left _ hq, Nat.add_div_left _ hq, Nat.div_eq_of_lt this]
      simp only [f, hd]
      rw [show W * (q + q + i) = W * q * 2 + W * i by ring, pow_add]; simp; ring
  have e2 : blk W N q m r0 r1 r2 = (pkW W (q * 3 * m) fun i => f (i % (q * 3) / q)) %
      2 ^ (W * N) := by
    rw [← pkW_mul_rep hW (by omega : 0 < q * 3) m (fun i => f (i / q)), ← e1]
    change (_ * rep (W * q * 3) m) % 2 ^ (W * N) = _
    rw [Nat.mul_assoc W q 3]
    rfl
  have hlt : W * v + j < W * N := by
    have : W * (v + 1) ≤ W * N := Nat.mul_le_mul_left W hv
    rw [Nat.mul_succ] at this; omega
  have hv' : v < q * 3 * m := by
    have : 3 * q * m = q * 3 * m := by ring
    omega
  rw [e2, Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and,
    pkW_testBit (fun i _ => hf _) hv' hj]
  have : v % (q * 3) / q = v / q % 3 := Nat.mod_mul_right_div_self v q 3
  rw [this]

/-! ### Soundness of the lift check -/

theorem force_eq (x : ℕ) (f : ℕ → ℕ) : force x f = f x := by cases x <;> rfl

theorem row3_lt {p : ℕ} (hp : 0 < p) (g i d : ℕ) : row3 p g i d < 2 ^ p := by
  have h := seg_lt p g i (3 * d)
  have e : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
    conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ]
    ring
  change seg p g i (3 * d) + (bif Nat.beq d 0 then 0 else 2 ^ (p - 1)) < _
  cases Nat.beq d 0 <;> simp <;> omega

theorem row9_lt (p g i c : ℕ) : row9 p g i c < 2 ^ (3 * (p - 1) + 1) := by
  have h1 := seg_lt p g i c
  have h2 := seg_lt p g i (2 * c)
  have h4 := seg_lt p g i (4 * c)
  change seg p g i c + seg p g i (2 * c) * 2 ^ (p - 1) + seg p g i (4 * c) * 2 ^ (2 * (p - 1)) +
    (bif Nat.beq c 0 then 0 else 2 ^ (3 * (p - 1))) < _
  rw [pow_succ, show 2 * (p - 1) = (p - 1) + (p - 1) by ring,
    show 3 * (p - 1) = (p - 1) + ((p - 1) + (p - 1)) by ring]
  simp only [pow_add]
  generalize 2 ^ (p - 1) = q at *
  have h5 : (bif Nat.beq c 0 then 0 else q * (q * q)) ≤ q * (q * q) := by
    cases Nat.beq c 0 <;> simp
  have h6 : seg p g i (2 * c) * q + q ≤ q * q := by nlinarith
  have h7 : seg p g i (4 * c) * (q * q) + q * q ≤ q * (q * q) := by nlinarith
  omega

/-- Ternary digits of `v`, highest weight `3 ^ (k - 1)` first. -/
def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => v / 3 ^ k % 3 :: digs k v

theorem digs_add (k a i : ℕ) : ∀ n, k ≤ n → digs k (a * 3 ^ n + i) = digs k i := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro n hn
    have e : a * 3 ^ n + i = 3 ^ k * (3 * (a * 3 ^ (n - k - 1))) + i := by
      have : 3 ^ n = 3 ^ k * (3 * 3 ^ (n - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [this]; ring
    simp only [digs]
    rw [ih n (by omega), e, Nat.mul_add_div (by positivity), Nat.mul_add_mod]

theorem exists_digs : ∀ ds : List ℕ, (∀ d ∈ ds, d < 3) → ∃ v < 3 ^ ds.length, digs ds.length v = ds
  | [], _ => ⟨0, by simp, rfl⟩
  | d :: ds, h => by
    obtain ⟨v, hv, he⟩ := exists_digs ds fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hd := h d (by simp)
    refine ⟨d * 3 ^ ds.length + v, ?_, ?_⟩
    · rw [List.length_cons, pow_succ]; nlinarith
    · simp only [List.length_cons, digs]
      rw [digs_add _ _ _ _ le_rfl, he]
      congr 1
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hv, Nat.add_zero,
        Nat.mod_eq_of_lt hd]

/-- The last `n` of the eight ternary digits of `v` in the order of the speeds (lowest weight first). -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v / 3 ^ (7 - n) % 3 :: dg n v

theorem dg_eight (v : ℕ) : dg 8 v = (digs 8 v).reverse := rfl

/-- Lanes of a number. -/
theorem eq_pkW (W : ℕ) : ∀ (N X : ℕ), X % 2 ^ (W * N) = pkW W N fun v => X / 2 ^ (W * v) % 2 ^ W
  | 0, X => by simp [pkW, Nat.mod_one]
  | N + 1, X => by
    have e : ∀ f : ℕ → ℕ, pkW W (N + 1) f = pkW W N f + f N * 2 ^ (W * N) :=
      fun f => Finset.sum_range_succ _ _
    rw [e, ← eq_pkW W N X, Nat.mul_succ, pow_add, Nat.mod_mul]; ring

theorem rep_mul {W : ℕ} (hW : 0 < W) (N c : ℕ) : rep W N * c = pkW W N fun _ => c := by
  rw [rep_eq hW, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- The guard bit of a lane says that the lane is not empty. -/
theorem guard_bit {w N X v : ℕ} (hX : X < 2 ^ ((w + 1) * N))
    (htop : ∀ v < N, X.testBit ((w + 1) * v + w) = false) (hv : v < N)
    (h : (X + rep (w + 1) N * (2 ^ w - 1)).testBit ((w + 1) * v + w) = true) :
    ∃ j < w, X.testBit ((w + 1) * v + j) = true := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hX' : X = pkW (w + 1) N fun v => X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) := by
    rw [← eq_pkW, Nat.mod_eq_of_lt hX]
  have hlane : ∀ v j, j < w + 1 → (X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1)).testBit j =
      X.testBit ((w + 1) * v + j) := by
    intro v j hj
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm]
  have hsmall : ∀ v < N, X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) < 2 ^ w := by
    intro v hv
    have h1 := hlane v w (by omega)
    rw [htop v hv, Nat.testBit_eq_decide_div_mod_eq] at h1
    have h2 : X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) < 2 ^ (w + 1) := Nat.mod_lt _ (by positivity)
    generalize X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) = x at *
    by_contra hge
    have h3 : x / 2 ^ w = 1 := by
      rw [pow_succ] at h2
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h3] at h1
    exact absurd h1 (by decide)
  have hsum : X + rep (w + 1) N * (2 ^ w - 1) =
      pkW (w + 1) N fun v => X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) + (2 ^ w - 1) := by
    rw [rep_mul (by omega)]
    conv_lhs => rw [hX']
    unfold pkW
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, pkW_testBit (fun i hi => by
    have h1 := hsmall i hi
    have h2 : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
    omega) hv (by omega)] at h
  have hne : X / 2 ^ ((w + 1) * v) % 2 ^ (w + 1) ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega)] at h
    exact absurd h (by decide)
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  have hjw : j < w := by
    by_contra hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hsmall v hv)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    exact absurd hj (by decide)
  exact ⟨j, hjw, by rw [← hlane v j (by omega)]; exact hj⟩

theorem pw3_mul {k : ℕ} (hk : k < 8) : 3 * pw3 (7 - k) * pw3 k = 6561 := by
  change 3 * 3 ^ (7 - k) * 3 ^ k = 6561
  rw [← pow_succ', ← pow_add, show 7 - k + 1 + k = 8 by omega]; norm_num

theorem all3_lt (p g : ℕ) : ∀ (n : ℕ) (l : List ℕ), all3 p g n l < 2 ^ ((p + 1) * 4374)
  | 0, _ => Nat.sub_lt (Nat.two_pow_pos _) one_pos
  | _ + 1, [] => Nat.two_pow_pos _
  | n + 1, x :: t => by
    change force x (blk3 p g n) &&& all3 p g n t < _
    exact lt_of_le_of_lt Nat.and_le_right (all3_lt p g n t)

theorem all3_bit {p : ℕ} (hp : 0 < p) (g : ℕ) {v j : ℕ} (hv : v < 4374) (hj : j < p + 1) :
    ∀ (n : ℕ) (l : List ℕ), n ≤ 8 → l.length = n →
      (all3 p g n l).testBit ((p + 1) * v + j) = true →
      List.Forall₂ (fun i d => (row3 p g i d).testBit j = true) l (dg n v)
  | 0, [], _, _, _ => List.Forall₂.nil
  | n + 1, x :: t, hn, hl, h => by
    change (force x (blk3 p g n) &&& all3 p g n t).testBit _ = true at h
    rw [force_eq, Nat.testBit_and, Bool.and_eq_true] at h
    refine List.Forall₂.cons ?_ (all3_bit hp g hv hj n t (by omega) (by simpa using hl) h.2)
    have hr : ∀ d, row3 p g x d < 2 ^ (p + 1) := fun d =>
      (row3_lt hp g x d).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h1 := h.1
    change (blk (p + 1) 4374 (3 ^ (7 - n)) (3 ^ n) (row3 p g x 0) (row3 p g x 1)
      (row3 p g x 2)).testBit _ = true at h1
    rw [blk_bit (by omega) (by positivity) (hr 0) (hr 1) (hr 2) hv
      (by have := pw3_mul (show n < 8 by omega); change 3 * 3 ^ (7 - n) * 3 ^ n = 6561 at this; omega)
      hj] at h1
    have hd := Nat.mod_lt (v / 3 ^ (7 - n)) (show 0 < 3 by norm_num)
    generalize v / 3 ^ (7 - n) % 3 = d at *
    interval_cases d <;> simpa using h1

theorem W9_eq {p : ℕ} (hp : 0 < p) : W9 p = 3 * (p - 1) + 1 + 1 := by
  change 3 * p - 1 = _; omega

theorem all9_lt (p g : ℕ) : ∀ (n : ℕ) (l ds : List ℕ), all9 p g n l ds < 2 ^ (W9 p * 6561)
  | 0, _, _ => Nat.sub_lt (Nat.two_pow_pos _) one_pos
  | _ + 1, [], _ => Nat.two_pow_pos _
  | _ + 1, _ :: _, [] => Nat.two_pow_pos _
  | n + 1, x :: t, d :: u => by
    change force x (fun y => blk9 p g n y d) &&& all9 p g n t u < _
    exact lt_of_le_of_lt Nat.and_le_right (all9_lt p g n t u)

theorem all9_bit {p : ℕ} (hp : 0 < p) (g : ℕ) {v j : ℕ} (hv : v < 6561) (hj : j < W9 p) :
    ∀ (n : ℕ) (l ds : List ℕ), n ≤ 8 → l.length = n → ds.length = n →
      (all9 p g n l ds).testBit (W9 p * v + j) = true →
      List.Forall₂ (fun i c => (row9 p g i c).testBit j = true) l
        (List.zipWith (fun d w => d + 3 * w) ds (dg n v))
  | 0, [], [], _, _, _, _ => List.Forall₂.nil
  | n + 1, x :: t, d :: u, hn, hl, hd, h => by
    change (force x (fun y => blk9 p g n y d) &&& all9 p g n t u).testBit _ = true at h
    rw [force_eq, Nat.testBit_and, Bool.and_eq_true] at h
    refine List.Forall₂.cons ?_
      (all9_bit hp g hv hj n t u (by omega) (by simpa using hl) (by simpa using hd) h.2)
    have hr : ∀ c, row9 p g x c < 2 ^ W9 p := fun c =>
      (row9_lt p g x c).trans (Nat.pow_lt_pow_right (by norm_num) (by rw [W9_eq hp]; omega))
    have h1 := h.1
    change (blk (W9 p) 6561 (3 ^ (7 - n)) (3 ^ n) (row9 p g x d) (row9 p g x (d + 3))
      (row9 p g x (d + 6))).testBit _ = true at h1
    rw [blk_bit (by rw [W9_eq hp]; omega) (by positivity) (hr _) (hr _) (hr _) hv
      (by have := pw3_mul (show n < 8 by omega); change 3 * 3 ^ (7 - n) * 3 ^ n = 6561 at this; omega)
      hj] at h1
    have hd := Nat.mod_lt (v / 3 ^ (7 - n)) (show 0 < 3 by norm_num)
    generalize v / 3 ^ (7 - n) % 3 = e at *
    interval_cases e <;> simpa using h1

theorem forall₂_head_false {R : ℕ → ℕ → Prop} {l ds : List ℕ} {n : ℕ} (hl : l.length = n + 1)
    (h : List.Forall₂ R l ds) (hR : ∀ i d, ¬ R i d) : False := by
  cases h with
  | nil => simp at hl
  | cons h _ => exact hR _ _ h

/-- The mod-9 test: every refinement of the digits `ds` has a common good time. -/
theorem ok9_spec {p : ℕ} (hp : 0 < p) (g : ℕ) {l ds : List ℕ} (hl : l.length = 8)
    (hd : ds.length = 8) (h : ok9 p g l ds = true) (v : ℕ) (hv : v < 6561) :
    ∃ j < 3 * (p - 1) + 1, List.Forall₂ (fun i c => (row9 p g i c).testBit j = true) l
      (List.zipWith (fun d w => d + 3 * w) ds (dg 8 v)) := by
  have hW := W9_eq hp
  have h' : (all9 p g 8 l ds + rep (W9 p) 6561 * (2 ^ (W9 p - 1) - 1)) &&&
      (rep (W9 p) 6561 * 2 ^ (W9 p - 1)) = rep (W9 p) 6561 * 2 ^ (W9 p - 1) :=
    Nat.eq_of_beq_eq_true h
  have hb : (rep (W9 p) 6561 * 2 ^ (W9 p - 1)).testBit (W9 p * v + (W9 p - 1)) = true := by
    rw [rep_mul (by omega), pkW_testBit (fun _ _ => Nat.pow_lt_pow_right (by norm_num) (by omega))
      hv (by omega), Nat.testBit_two_pow_self]
  rw [← h', Nat.testBit_and, Bool.and_eq_true] at hb
  have htop : ∀ v < 6561, (all9 p g 8 l ds).testBit (W9 p * v + (3 * (p - 1) + 1)) = false := by
    intro v hv
    by_contra hc
    refine forall₂_head_false hl (all9_bit hp g hv (by omega) 8 l ds le_rfl hl hd
      (Bool.eq_true_of_not_eq_false hc)) fun i c hic => ?_
    rw [Nat.testBit_lt_two_pow (row9_lt p g i c)] at hic
    exact absurd hic (by decide)
  have hlt := all9_lt p g 8 l ds
  have h1 := hb.1
  rw [hW] at h1 hlt htop
  obtain ⟨j, hj, hjb⟩ := guard_bit hlt htop hv (by simpa using h1)
  rw [← hW] at hjb
  exact ⟨j, hj, all9_bit hp g hv (by omega) 8 l ds le_rfl hl hd hjb⟩

theorem grdz_eq (p : ℕ) : ∀ k z, grdz p k z =
    pkW (p + 1) (3 ^ k) fun v => if (digs k v).count 0 + z ≤ 5 then 2 ^ p else 0
  | 0, z => by
    change (bif Nat.ble z 5 then 2 ^ p else 0) = _
    simp only [pkW, digs, pow_zero, Finset.sum_range_one, List.count_nil, Nat.zero_add,
      Nat.mul_zero, Nat.mul_one]
    by_cases h : z ≤ 5
    · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
    · rw [if_neg h]
      cases hb : Nat.ble z 5
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
  | k + 1, z => by
    have hd : ∀ a i, a < 3 → i < 3 ^ k → digs (k + 1) (a * 3 ^ k + i) = a :: digs k i := by
      intro a i ha hi
      simp only [digs]
      rw [digs_add _ _ _ _ le_rfl]
      congr 1
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, Nat.add_zero,
        Nat.mod_eq_of_lt ha]
    change grdz p k (z + 1) + grdz p k z * 2 ^ ((p + 1) * 3 ^ k) +
      grdz p k z * 2 ^ ((p + 1) * 3 ^ k * 2) = _
    rw [grdz_eq p k (z + 1), grdz_eq p k z]
    unfold pkW
    rw [show 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k by ring, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := hd 0 i (by norm_num) (Finset.mem_range.mp hi)
        rw [Nat.zero_mul, Nat.zero_add] at this
        beta_reduce
        rw [this, List.count_cons_self, Nat.add_assoc, Nat.add_comm 1 z]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have := hd 1 i (by norm_num) (Finset.mem_range.mp hi)
        rw [Nat.one_mul] at this
        beta_reduce
        rw [this, List.count_cons_of_ne (by norm_num), Nat.mul_add, pow_add]; ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := hd 2 i (by norm_num) (Finset.mem_range.mp hi)
      beta_reduce
      rw [show 3 ^ k + 3 ^ k = 2 * 3 ^ k by ring, this, List.count_cons_of_ne (by norm_num),
        show (p + 1) * (2 * 3 ^ k + i) = (p + 1) * 3 ^ k * 2 + (p + 1) * i by ring, pow_add]; ring

theorem grd3_bit (p : ℕ) {v : ℕ} (hv : v < 4374) (h : (digs 8 v).count 0 ≤ 5) :
    (grd3 p).testBit ((p + 1) * v + p) = true := by
  change (grdz p 8 0 % 2 ^ ((p + 1) * 4374)).testBit _ = true
  have hlt : (p + 1) * v + p < (p + 1) * 4374 := by
    have : (p + 1) * (v + 1) ≤ (p + 1) * 4374 := Nat.mul_le_mul_left _ hv
    rw [Nat.mul_succ] at this; omega
  rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and, grdz_eq,
    pkW_testBit _ (show v < 3 ^ 8 by norm_num; omega) (by omega), Nat.add_zero, if_pos h,
    Nat.testBit_two_pow_self]
  intro i _
  split
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · positivity

/-- `walk` runs the mod-9 test for every lane with its guard bit set. -/
theorem walk_spec (p g : ℕ) (l : List ℕ) : ∀ (k U : ℕ) (acc : List ℕ),
    walk p g l k U acc = true → ∀ v < 3 ^ k, U.testBit ((p + 1) * v + p) = true →
      ok9 p g l ((digs k v).reverse ++ acc) = true
  | 0, U, acc, h, v, hv, hU => by
    have hne : Nat.beq U 0 = false := by
      cases hb : Nat.beq U 0
      · rfl
      · rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at hU; exact absurd hU (by decide)
    change (bif Nat.beq U 0 then true else ok9 p g l acc) = true at h
    rw [hne] at h
    simpa [digs] using h
  | k + 1, U, acc, h, v, hv, hU => by
    have hne : Nat.beq U 0 = false := by
      cases hb : Nat.beq U 0
      · rfl
      · rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at hU; exact absurd hU (by decide)
    change (bif Nat.beq U 0 then true else
      walk p g l k (U % 2 ^ ((p + 1) * 3 ^ k)) (0 :: acc) &&
      (walk p g l k ((U >>> ((p + 1) * 3 ^ k)) % 2 ^ ((p + 1) * 3 ^ k)) (1 :: acc) &&
       walk p g l k (U >>> ((p + 1) * 3 ^ k * 2)) (2 :: acc))) = true at h
    rw [hne, cond_false, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h0, h1, h2⟩ := h
    have hq : 0 < 3 ^ k := by positivity
    have hi : v % 3 ^ k < 3 ^ k := Nat.mod_lt _ hq
    have ha : v / 3 ^ k < 3 := by
      rw [Nat.div_lt_iff_lt_mul hq]; rw [pow_succ] at hv; omega
    have hdv : digs (k + 1) v = v / 3 ^ k :: digs k (v % 3 ^ k) := by
      have e : v = v / 3 ^ k * 3 ^ k + v % 3 ^ k := by
        have := Nat.div_add_mod v (3 ^ k); rw [Nat.mul_comm] at this; exact this.symm
      simp only [digs]
      rw [Nat.mod_eq_of_lt ha]
      congr 1
      conv_lhs => rw [e]
      exact digs_add _ _ _ _ le_rfl
    have hlt : (p + 1) * (v % 3 ^ k) + p < (p + 1) * 3 ^ k := by
      have : (p + 1) * (v % 3 ^ k + 1) ≤ (p + 1) * 3 ^ k := Nat.mul_le_mul_left _ hi
      rw [Nat.mul_succ] at this; omega
    have hpos : (p + 1) * v + p = (p + 1) * 3 ^ k * (v / 3 ^ k) + ((p + 1) * (v % 3 ^ k) + p) := by
      conv_lhs => rw [← Nat.div_add_mod v (3 ^ k)]
      ring
    rw [hpos] at hU
    rw [hdv]
    have fin : ∀ a : ℕ, (digs k (v % 3 ^ k)).reverse ++ a :: acc =
        (a :: digs k (v % 3 ^ k)).reverse ++ acc := by intro a; simp
    generalize v / 3 ^ k = a at *
    interval_cases a
    · have := walk_spec p g l k _ _ h0 _ hi (by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]; simpa using hU)
      rwa [fin] at this
    · have := walk_spec p g l k _ _ h1 _ hi (by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and, Nat.testBit_shiftRight]
        simpa using hU)
      rwa [fin] at this
    · have := walk_spec p g l k _ _ h2 _ hi (by
        rw [Nat.testBit_shiftRight]; exact hU)
      rwa [fin] at this

/-- The lift check on digit vectors. -/
theorem liftOK_digits {p : ℕ} (hp : 0 < p) (g : ℕ) {l : List ℕ} (hl : l.length = 8)
    (h : liftOK p g l = true) {v : ℕ} (hv : v < 4374) (hz : (digs 8 v).count 0 ≤ 5) :
    (∃ j < p, List.Forall₂ (fun i d => (row3 p g i d).testBit j = true) l (dg 8 v)) ∨
      ok9 p g l (dg 8 v) = true := by
  have hg := grd3_bit p hv hz
  by_cases hS : (all3 p g 8 l + rep (p + 1) 4374 * (2 ^ p - 1)).testBit ((p + 1) * v + p) = true
  · left
    have htop : ∀ v < 4374, (all3 p g 8 l).testBit ((p + 1) * v + p) = false := by
      intro v hv
      by_contra hc
      refine forall₂_head_false hl (all3_bit hp g hv (by omega) 8 l le_rfl hl
        (Bool.eq_true_of_not_eq_false hc)) fun i d hid => ?_
      rw [Nat.testBit_lt_two_pow (row3_lt hp g i d)] at hid
      exact absurd hid (by decide)
    obtain ⟨j, hj, hjb⟩ := guard_bit (all3_lt p g 8 l) htop hv hS
    exact ⟨j, hj, all3_bit hp g hv (by omega) 8 l le_rfl hl hjb⟩
  · right
    have hS' := Bool.eq_false_of_not_eq_true hS
    have hleft : (left3 p g l).testBit ((p + 1) * v + p) = false := by
      change ((all3 p g 8 l + rep (p + 1) 4374 * (2 ^ p - 1)) &&& grd3 p).testBit _ = false
      rw [Nat.testBit_and, hS', Bool.false_and]
    have hne : Nat.beq (left3 p g l) (grd3 p) = false := by
      cases hb : Nat.beq (left3 p g l) (grd3 p)
      · rfl
      · rw [Nat.eq_of_beq_eq_true hb, hg] at hleft; exact absurd hleft (by decide)
    change (bif Nat.beq (left3 p g l) (grd3 p) then true
      else walk p g l 8 (left3 p g l ^^^ grd3 p) []) = true at h
    rw [hne, cond_false] at h
    have := walk_spec p g l 8 _ _ h v (by norm_num; omega)
      (by rw [Nat.testBit_xor, hleft, hg]; rfl)
    rwa [List.append_nil] at this

/-- Engine B: the lift check is sound. -/
theorem logLift_of_liftOK {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (g : ℕ) :
    LogLiftSpec p g (liftOK p g) := by
  intro ls hlen hlt hlift
  have h3' : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  -- a common good table column gives a common time
  have fin : ∀ (T : ℕ → Prop) (Q : ℕ → ℕ → Prop) (f : ℕ → ℕ),
      (∀ i y, i < p / 2 → y % p = g ^ i % p → Q i (f y) → T y) →
      ∀ ls ys : List ℕ, (∀ i ∈ ls, i < p / 2) → ys.map (· % p) = ls.map (fun i => g ^ i % p) →
        List.Forall₂ Q ls (ys.map f) → ∀ y ∈ ys, T y := by
    intro T Q f hT ls
    induction ls with
    | nil => intro ys _ h _ y hy; simp at h; simp [h] at hy
    | cons i ls ih =>
      intro ys hi h hQ y hy
      cases ys with
      | nil => simp at hy
      | cons z ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [List.map_cons, List.forall₂_cons] at hQ
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hT i _ (hi i (by simp)) h.1 hQ.1
        · exact ih ys (fun x hx => hi x (List.mem_cons_of_mem _ hx)) h.2 hQ.2 y hy
  -- the case where the first digit mod 3 is not 2
  have main : ∀ ys : List ℕ, ys.map (· % p) = ls.map (fun i => g ^ i % p) → Allowed ys →
      (∀ y ∈ ys.getLast?, y % 3 ≠ 2) → Win p ys := by
    intro ys hys ha hhead
    have hylen : ys.length = 8 := by
      have := congrArg List.length hys
      simpa [hlen] using this
    obtain ⟨v, hv, hdr⟩ := exists_digs (ys.map (· % 3)).reverse (by
      intro d hd
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
      exact Nat.mod_lt _ (by norm_num))
    rw [List.length_reverse, List.length_map, hylen] at hv hdr
    have hdv : dg 8 v = ys.map (· % 3) := by rw [dg_eight, hdr, List.reverse_reverse]
    have hv2 : v < 4374 := by
      have h0 : (digs 8 v).head? = some (v / 3 ^ 7 % 3) := rfl
      rw [hdr, List.head?_reverse, List.getLast?_map] at h0
      obtain ⟨y, hy, h1⟩ := Option.map_eq_some_iff.mp h0
      have h2 := hhead y hy
      norm_num at hv h1
      omega
    have hz : (digs 8 v).count 0 ≤ 5 := by
      rw [hdr, List.count_reverse, List.count, List.countP_map]
      refine le_trans (le_of_eq (List.countP_congr fun y _ => ?_)) ha.2.1
      simp [Nat.dvd_iff_mod_eq_zero]
    rcases liftOK_digits hp.pos g hlen hlift hv2 hz with ⟨j, hj, hF⟩ | h9
    · obtain ⟨s, hs⟩ := row3_time hp h3 g hj
      rw [hdv] at hF
      exact ⟨s, fin _ _ (· % 3) (fun i y hi hy hb => hs i y hi hy hb) ls ys hlt hys hF⟩
    · obtain ⟨u, hu, hdu⟩ := exists_digs (ys.map (fun y => y % 9 / 3)).reverse (by
        intro d hd; obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd); omega)
      rw [List.length_reverse, List.length_map, hylen] at hu hdu
      have hdu' : dg 8 u = ys.map (fun y => y % 9 / 3) := by rw [dg_eight, hdu, List.reverse_reverse]
      obtain ⟨j, hj, hF⟩ := ok9_spec hp.pos g hlen (by rw [hdv, List.length_map, hylen]) h9 u
        (by norm_num at hu; exact hu)
      obtain ⟨s, hs⟩ := row9_time hp h3 g hj
      have hzip : List.zipWith (fun d w => d + 3 * w) (dg 8 v) (dg 8 u) = ys.map (· % 9) := by
        rw [hdv, hdu', List.zipWith_map, List.zipWith_self]
        exact List.map_congr_left fun y _ => by omega
      rw [hzip] at hF
      exact ⟨s, fin _ _ (· % 9) (fun i y hi hy hb => hs i y hi hy hb) ls ys hlt hys hF⟩
  intro ys hys ha
  by_cases hhead : ∀ y ∈ ys.getLast?, y % 3 ≠ 2
  · exact main ys hys ha hhead
  · -- multiply by `c = 1` mod `p`, `c = -1` mod `9`
    have hcop : Nat.Coprime p 9 := by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3'
      have h9 := (Nat.Coprime.pow_left 2 this).symm
      simpa using h9
    obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop 1 8
    have hc9 : c % 9 = 8 := hc2
    have hcop3 : Nat.Coprime 3 c :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
    have hcop9 : Nat.Coprime 9 c := by
      have := Nat.Coprime.pow_left 2 hcop3
      simpa using this
    obtain ⟨s, hs⟩ := main (ys.map (c * ·))
      (by
        rw [← hys, List.map_map]
        refine List.map_congr_left fun y _ => ?_
        have := Nat.ModEq.mul_right y hc1
        rw [one_mul] at this
        exact this)
      (ha.map (fun y => hcop3.dvd_mul_left) (fun y => hcop9.dvd_mul_left))
      (by
        intro z hz
        rw [List.getLast?_map] at hz
        obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hz
        have : y % 3 = 2 := by
          by_contra hne
          apply hhead
          intro y' hy'
          rw [Option.mem_def] at hy hy'
          rw [hy] at hy'
          cases hy'
          exact hne
        change c * y % 3 ≠ 2
        rw [Nat.mul_mod, this, show c % 3 = 2 by omega]; norm_num)
    refine ⟨s * c, fun y hy => ?_⟩
    have := hs (c * y) (List.mem_map_of_mem hy)
    rwa [← mul_assoc] at this

theorem liftOK_spec {p g : ℕ} (hp : p.Prime) (h3 : 3 < p) : LogLiftSpec p g (liftOK p g) :=
  logLift_of_liftOK hp h3 g

end B

/-! ### The sieve mod `9 p`, prime by prime -/

/-! ### p = 43 -/

def ds43 : List ℕ := [0, 2, 3, 4, 7, 8, 1, 5, 9, 10, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch43_0 : PLift (seg 21 4163 ((B.liftOK 43 3)) ds43 0 11 = true) := ⟨by decide +kernel⟩
theorem case43 : PrimeCase 43 :=
  prime_case_log (g := 3) (lift := (B.liftOK 43 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 4163) (ds := ds43) [(11, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch43_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 47 -/

def ds47 : List ℕ := [0, 3, 11, 2, 4, 5, 6, 7, 8, 9, 10, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch47_0 : PLift (seg 23 524807 ((B.liftOK 47 45)) ds47 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch47_1_0 : PLift (segP 23 524807 ((B.liftOK 47 45)) ds47 1 4 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch47_1_1 : PLift (segP 23 524807 ((B.liftOK 47 45)) ds47 1 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch47_1_2 : PLift (segP 23 524807 ((B.liftOK 47 45)) ds47 1 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch47_1_3 : PLift (segP 23 524807 ((B.liftOK 47 45)) ds47 1 4 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch47_2 : PLift (seg 23 524807 ((B.liftOK 47 45)) ds47 2 10 = true) := ⟨by decide +kernel⟩
theorem case47 : PrimeCase 47 :=
  prime_case_log (g := 45) (lift := (B.liftOK 47 45)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 524807) (ds := ds47) [(1, 0), (1, 4), (10, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch47_0.down, ⟨srch47_1_3.down, srch47_1_2.down, srch47_1_1.down, srch47_1_0.down, trivial⟩, srch47_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 53 -/

def ds53 : List ℕ := [0, 3, 8, 12, 13, 2, 4, 5, 6, 7, 9, 10, 11, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch53_0 : PLift (seg 26 2228231 ((B.liftOK 53 2)) ds53 0 14 = true) := ⟨by decide +kernel⟩
theorem case53 : PrimeCase 53 :=
  prime_case_log (g := 2) (lift := (B.liftOK 53 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 2228231) (ds := ds53) [(14, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch53_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 59 -/

def ds59 : List ℕ := [0, 3, 11, 12, 2, 4, 5, 6, 7, 10, 13, 14, 8, 9, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch59_0 : PLift (seg 29 6291527 ((B.liftOK 59 2)) ds59 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch59_1_0 : PLift (segP 29 6291527 ((B.liftOK 59 2)) ds59 1 2 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch59_1_1 : PLift (segP 29 6291527 ((B.liftOK 59 2)) ds59 1 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch59_2 : PLift (seg 29 6291527 ((B.liftOK 59 2)) ds59 2 13 = true) := ⟨by decide +kernel⟩
theorem case59 : PrimeCase 59 :=
  prime_case_log (g := 2) (lift := (B.liftOK 59 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 6291527) (ds := ds59) [(1, 0), (1, 2), (13, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch59_0.down, ⟨srch59_1_1.down, srch59_1_0.down, trivial⟩, srch59_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 61 -/

def ds61 : List ℕ := [0, 3, 11, 12, 13, 2, 4, 7, 8, 9, 10, 14, 5, 6, 15, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch61_0 : PLift (seg 30 4194503 ((B.liftOK 61 2)) ds61 0 16 = true) := ⟨by decide +kernel⟩
theorem case61 : PrimeCase 61 :=
  prime_case_log (g := 2) (lift := (B.liftOK 61 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 4194503) (ds := ds61) [(16, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch61_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 67 -/

def ds67 : List ℕ := [0, 3, 2, 4, 7, 9, 10, 11, 12, 13, 14, 15, 5, 6, 8, 16, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch67_0 : PLift (seg 33 8421575 ((B.liftOK 67 2)) ds67 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch67_1_0 : PLift (segP 33 8421575 ((B.liftOK 67 2)) ds67 1 2 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch67_1_1 : PLift (segP 33 8421575 ((B.liftOK 67 2)) ds67 1 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch67_2 : PLift (seg 33 8421575 ((B.liftOK 67 2)) ds67 2 15 = true) := ⟨by decide +kernel⟩
theorem case67 : PrimeCase 67 :=
  prime_case_log (g := 2) (lift := (B.liftOK 67 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 8421575) (ds := ds67) [(1, 0), (1, 2), (15, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch67_0.down, ⟨srch67_1_1.down, srch67_1_0.down, trivial⟩, srch67_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 71 -/

def ds71 : List ℕ := [0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 11, 15, 16, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch71_0 : PLift (seg 35 268632135 ((B.liftOK 71 69)) ds71 0 18 = true) := ⟨by decide +kernel⟩
theorem case71 : PrimeCase 71 :=
  prime_case_log (g := 69) (lift := (B.liftOK 71 69)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 268632135) (ds := ds71) [(18, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch71_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 73 -/

def ds73 : List ℕ := [0, 1, 3, 4, 5, 7, 11, 12, 14, 15, 2, 6, 9, 10, 13, 16, 17, 18, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch73_0 : PLift (seg 36 8606794051 ((B.liftOK 73 5)) ds73 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch73_1_0 : PLift (segP 36 8606794051 ((B.liftOK 73 5)) ds73 1 3 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch73_1_1 : PLift (segP 36 8606794051 ((B.liftOK 73 5)) ds73 1 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch73_1_2 : PLift (segP 36 8606794051 ((B.liftOK 73 5)) ds73 1 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch73_2 : PLift (seg 36 8606794051 ((B.liftOK 73 5)) ds73 2 17 = true) := ⟨by decide +kernel⟩
theorem case73 : PrimeCase 73 :=
  prime_case_log (g := 5) (lift := (B.liftOK 73 5)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 8606794051) (ds := ds73) [(1, 0), (1, 3), (17, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch73_0.down, ⟨srch73_1_2.down, srch73_1_1.down, srch73_1_0.down, trivial⟩, srch73_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 79 -/

def ds79 : List ℕ := [0, 3, 4, 5, 6, 11, 13, 14, 15, 16, 17, 18, 19, 2, 7, 8, 9, 10, 12, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch79_0 : PLift (seg 39 34368130063 ((B.liftOK 79 77)) ds79 0 20 = true) := ⟨by decide +kernel⟩
theorem case79 : PrimeCase 79 :=
  prime_case_log (g := 77) (lift := (B.liftOK 79 77)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 34368130063) (ds := ds79) [(20, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch79_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 83 -/

def ds83 : List ℕ := [0, 3, 4, 7, 8, 9, 14, 15, 16, 2, 5, 6, 12, 13, 17, 18, 19, 20, 10, 11, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch83_0 : PLift (seg 41 6578766095 ((B.liftOK 83 2)) ds83 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch83_1_0 : PLift (segP 41 6578766095 ((B.liftOK 83 2)) ds83 1 2 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch83_1_1 : PLift (segP 41 6578766095 ((B.liftOK 83 2)) ds83 1 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch83_2 : PLift (seg 41 6578766095 ((B.liftOK 83 2)) ds83 2 19 = true) := ⟨by decide +kernel⟩
theorem case83 : PrimeCase 83 :=
  prime_case_log (g := 2) (lift := (B.liftOK 83 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 6578766095) (ds := ds83) [(1, 0), (1, 2), (19, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch83_0.down, ⟨srch83_1_1.down, srch83_1_0.down, trivial⟩, srch83_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 89 -/

def ds89 : List ℕ := [0, 3, 4, 5, 6, 7, 8, 10, 17, 18, 19, 21, 2, 9, 11, 12, 13, 14, 20, 22, 1, 15, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_0 : PLift (seg 44 141801226263 ((B.liftOK 89 3)) ds89 0 23 = true) := ⟨by decide +kernel⟩
theorem case89 : PrimeCase 89 :=
  prime_case_log (g := 3) (lift := (B.liftOK 89 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 141801226263) (ds := ds89) [(23, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch89_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 97 -/

def ds97 : List ℕ := [0, 3, 6, 7, 8, 11, 16, 17, 18, 1, 2, 4, 5, 9, 10, 15, 19, 20, 21, 23, 24, 12, 13, 22, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_0 : PLift (seg 48 17645878378819 ((B.liftOK 97 5)) ds97 0 25 = true) := ⟨by decide +kernel⟩
theorem case97 : PrimeCase 97 :=
  prime_case_log (g := 5) (lift := (B.liftOK 97 5)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 17645878378819) (ds := ds97) [(25, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch97_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 101 -/

def ds101 : List ℕ := [0, 3, 8, 9, 20, 2, 4, 5, 7, 10, 14, 15, 16, 17, 21, 22, 23, 24, 6, 11, 12, 13, 18, 19, 25, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch101_0 : PLift (seg 50 274929820175 ((B.liftOK 101 2)) ds101 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch101_1 : PLift (seg 50 274929820175 ((B.liftOK 101 2)) ds101 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch101_2 : PLift (seg 50 274929820175 ((B.liftOK 101 2)) ds101 2 24 = true) := ⟨by decide +kernel⟩
theorem case101 : PrimeCase 101 :=
  prime_case_log (g := 2) (lift := (B.liftOK 101 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 274929820175) (ds := ds101) [(1, 0), (1, 0), (24, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch101_0.down, srch101_1.down, srch101_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 103 -/

def ds103 : List ℕ := [0, 3, 10, 13, 14, 2, 4, 5, 6, 7, 11, 12, 15, 18, 19, 20, 22, 23, 24, 8, 9, 16, 17, 21, 25, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch103_0 : PLift (seg 51 35970631183 ((B.liftOK 103 101)) ds103 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch103_1 : PLift (seg 51 35970631183 ((B.liftOK 103 101)) ds103 2 24 = true) := ⟨by decide +kernel⟩
theorem case103 : PrimeCase 103 :=
  prime_case_log (g := 101) (lift := (B.liftOK 103 101)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 35970631183) (ds := ds103) [(2, 0), (24, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch103_0.down, srch103_1.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 107 -/

def ds107 : List ℕ := [0, 3, 10, 11, 18, 24, 2, 4, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 23, 25, 26, 5, 16, 17, 21, 22, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch107_0 : PLift (seg 53 431025742544911 ((B.liftOK 107 2)) ds107 0 27 = true) := ⟨by decide +kernel⟩
theorem case107 : PrimeCase 107 :=
  prime_case_log (g := 2) (lift := (B.liftOK 107 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 431025742544911) (ds := ds107) [(27, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch107_0.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 109 -/

def ds109 : List ℕ := [0, 9, 12, 14, 17, 1, 7, 10, 11, 13, 15, 16, 19, 20, 22, 24, 27, 4, 6, 8, 18, 21, 23, 26, 2, 5, 25, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_0 : PLift (seg 54 5630599620461147 ((B.liftOK 109 6)) ds109 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_1_0 : PLift (segP 54 5630599620461147 ((B.liftOK 109 6)) ds109 1 2 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_1_1 : PLift (segP 54 5630599620461147 ((B.liftOK 109 6)) ds109 1 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_2 : PLift (seg 54 5630599620461147 ((B.liftOK 109 6)) ds109 2 26 = true) := ⟨by decide +kernel⟩
theorem case109 : PrimeCase 109 :=
  prime_case_log (g := 6) (lift := (B.liftOK 109 6)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 5630599620461147) (ds := ds109) [(1, 0), (1, 2), (26, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch109_0.down, ⟨srch109_1_1.down, srch109_1_0.down, trivial⟩, srch109_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 113 -/

def ds113 : List ℕ := [0, 4, 8, 20, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 19, 21, 22, 26, 27, 28, 6, 17, 18, 23, 24, 25, 1, 11, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_0 : PLift (seg 56 618660114695 ((B.liftOK 113 3)) ds113 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_1 : PLift (seg 56 618660114695 ((B.liftOK 113 3)) ds113 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_2 : PLift (seg 56 618660114695 ((B.liftOK 113 3)) ds113 2 27 = true) := ⟨by decide +kernel⟩
theorem case113 : PrimeCase 113 :=
  prime_case_log (g := 3) (lift := (B.liftOK 113 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 618660114695) (ds := ds113) [(1, 0), (1, 0), (27, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch113_0.down, srch113_1.down, srch113_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 127 -/

def ds127 : List ℕ := [0, 27, 6, 10, 11, 15, 16, 20, 23, 24, 25, 2, 3, 5, 7, 12, 13, 14, 17, 18, 19, 22, 26, 28, 29, 31, 1, 4, 8, 21, 30, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_0 : PLift (seg 63 2310346619730265639 ((B.liftOK 127 3)) ds127 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_1 : PLift (seg 63 2310346619730265639 ((B.liftOK 127 3)) ds127 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_2 : PLift (seg 63 2310346619730265639 ((B.liftOK 127 3)) ds127 2 30 = true) := ⟨by decide +kernel⟩
theorem case127 : PrimeCase 127 :=
  prime_case_log (g := 3) (lift := (B.liftOK 127 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 2310346619730265639) (ds := ds127) [(1, 0), (1, 0), (30, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch127_0.down, srch127_1.down, srch127_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 131 -/

def ds131 : List ℕ := [0, 3, 4, 8, 12, 13, 19, 20, 21, 22, 26, 30, 31, 2, 5, 10, 11, 14, 15, 16, 17, 23, 24, 25, 27, 28, 29, 32, 6, 7, 9, 18, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_0 : PLift (seg 65 72268706713191311 ((B.liftOK 131 2)) ds131 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_1 : PLift (seg 65 72268706713191311 ((B.liftOK 131 2)) ds131 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_2 : PLift (seg 65 72268706713191311 ((B.liftOK 131 2)) ds131 2 31 = true) := ⟨by decide +kernel⟩
theorem case131 : PrimeCase 131 :=
  prime_case_log (g := 2) (lift := (B.liftOK 131 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 72268706713191311) (ds := ds131) [(1, 0), (1, 0), (31, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch131_0.down, srch131_1.down, srch131_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 137 -/

def ds137 : List ℕ := [0, 30, 11, 26, 28, 29, 32, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 31, 33, 17, 22, 24, 34, 1, 9, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_0 : PLift (seg 68 22522397293940103 ((B.liftOK 137 3)) ds137 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_1 : PLift (seg 68 22522397293940103 ((B.liftOK 137 3)) ds137 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_2 : PLift (seg 68 22522397293940103 ((B.liftOK 137 3)) ds137 2 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_3 : PLift (seg 68 22522397293940103 ((B.liftOK 137 3)) ds137 5 30 = true) := ⟨by decide +kernel⟩
theorem case137 : PrimeCase 137 :=
  prime_case_log (g := 3) (lift := (B.liftOK 137 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 22522397293940103) (ds := ds137) [(1, 0), (1, 0), (3, 0), (30, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch137_0.down, srch137_1.down, srch137_2.down, srch137_3.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 139 -/

def ds139 : List ℕ := [0, 3, 4, 9, 19, 20, 27, 31, 32, 2, 5, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 30, 33, 34, 6, 7, 8, 18, 28, 29, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_0 : PLift (seg 69 18738367542744981647 ((B.liftOK 139 2)) ds139 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_1 : PLift (seg 69 18738367542744981647 ((B.liftOK 139 2)) ds139 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_2 : PLift (seg 69 18738367542744981647 ((B.liftOK 139 2)) ds139 2 33 = true) := ⟨by decide +kernel⟩
theorem case139 : PrimeCase 139 :=
  prime_case_log (g := 2) (lift := (B.liftOK 139 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 18738367542744981647) (ds := ds139) [(1, 0), (1, 0), (33, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch139_0.down, srch139_1.down, srch139_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 149 -/

def ds149 : List ℕ := [0, 3, 6, 7, 14, 19, 24, 37, 4, 5, 8, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 30, 32, 33, 36, 2, 9, 10, 11, 22, 31, 34, 35, 12, 13, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_0 : PLift (seg 74 885452731571054370847 ((B.liftOK 149 2)) ds149 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_1 : PLift (seg 74 885452731571054370847 ((B.liftOK 149 2)) ds149 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_2 : PLift (seg 74 885452731571054370847 ((B.liftOK 149 2)) ds149 2 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_3 : PLift (seg 74 885452731571054370847 ((B.liftOK 149 2)) ds149 4 34 = true) := ⟨by decide +kernel⟩
theorem case149 : PrimeCase 149 :=
  prime_case_log (g := 2) (lift := (B.liftOK 149 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 885452731571054370847) (ds := ds149) [(1, 0), (1, 0), (2, 0), (34, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch149_0.down, srch149_1.down, srch149_2.down, srch149_3.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 151 -/

def ds151 : List ℕ := [0, 2, 6, 16, 30, 34, 1, 3, 4, 5, 7, 8, 9, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 28, 29, 31, 33, 35, 36, 11, 20, 27, 32, 37, 12, 22, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_0 : PLift (seg 75 9767553240067113815299 ((B.liftOK 151 146)) ds151 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_1 : PLift (seg 75 9767553240067113815299 ((B.liftOK 151 146)) ds151 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_2 : PLift (seg 75 9767553240067113815299 ((B.liftOK 151 146)) ds151 2 36 = true) := ⟨by decide +kernel⟩
theorem case151 : PrimeCase 151 :=
  prime_case_log (g := 146) (lift := (B.liftOK 151 146)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 9767553240067113815299) (ds := ds151) [(1, 0), (1, 0), (36, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch151_0.down, srch151_1.down, srch151_2.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 157 -/

def ds157 : List ℕ := [0, 6, 9, 11, 33, 1, 2, 3, 5, 7, 8, 13, 16, 17, 18, 20, 21, 23, 25, 31, 37, 38, 10, 12, 22, 24, 26, 27, 28, 29, 30, 32, 34, 35, 36, 39, 4, 14, 19, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_0 : PLift (seg 78 765562679640497324339 ((B.liftOK 157 5)) ds157 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_1 : PLift (seg 78 765562679640497324339 ((B.liftOK 157 5)) ds157 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_2 : PLift (seg 78 765562679640497324339 ((B.liftOK 157 5)) ds157 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_3 : PLift (seg 78 765562679640497324339 ((B.liftOK 157 5)) ds157 3 37 = true) := ⟨by decide +kernel⟩
theorem case157 : PrimeCase 157 :=
  prime_case_log (g := 5) (lift := (B.liftOK 157 5)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 765562679640497324339) (ds := ds157) [(1, 0), (1, 0), (1, 0), (37, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch157_0.down, srch157_1.down, srch157_2.down, srch157_3.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 163 -/

def ds163 : List ℕ := [0, 3, 8, 9, 4, 5, 7, 13, 14, 15, 21, 23, 24, 28, 29, 30, 2, 10, 11, 12, 17, 18, 22, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 6, 16, 19, 20, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_0 : PLift (seg 81 28334345408276151238687 ((B.liftOK 163 2)) ds163 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_1 : PLift (seg 81 28334345408276151238687 ((B.liftOK 163 2)) ds163 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_2 : PLift (seg 81 28334345408276151238687 ((B.liftOK 163 2)) ds163 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_3 : PLift (seg 81 28334345408276151238687 ((B.liftOK 163 2)) ds163 3 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_4 : PLift (seg 81 28334345408276151238687 ((B.liftOK 163 2)) ds163 6 35 = true) := ⟨by decide +kernel⟩
theorem case163 : PrimeCase 163 :=
  prime_case_log (g := 2) (lift := (B.liftOK 163 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 28334345408276151238687) (ds := ds163) [(1, 0), (1, 0), (1, 0), (3, 0), (35, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch163_0.down, srch163_1.down, srch163_2.down, srch163_3.down, srch163_4.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 167 -/

def ds167 : List ℕ := [0, 3, 31, 32, 4, 15, 16, 20, 21, 23, 24, 25, 26, 27, 30, 34, 38, 39, 40, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 22, 29, 33, 37, 41, 28, 35, 36, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_0 : PLift (seg 83 37778933837693333824031 ((B.liftOK 167 165)) ds167 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_1 : PLift (seg 83 37778933837693333824031 ((B.liftOK 167 165)) ds167 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_2 : PLift (seg 83 37778933837693333824031 ((B.liftOK 167 165)) ds167 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_3 : PLift (seg 83 37778933837693333824031 ((B.liftOK 167 165)) ds167 3 39 = true) := ⟨by decide +kernel⟩
theorem case167 : PrimeCase 167 :=
  prime_case_log (g := 165) (lift := (B.liftOK 167 165)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 37778933837693333824031) (ds := ds167) [(1, 0), (1, 0), (1, 0), (39, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch167_0.down, srch167_1.down, srch167_2.down, srch167_3.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 173 -/

def ds173 : List ℕ := [0, 3, 8, 9, 12, 13, 14, 18, 20, 28, 37, 38, 39, 2, 4, 5, 7, 10, 15, 16, 17, 19, 21, 24, 25, 30, 31, 32, 34, 35, 36, 41, 42, 43, 6, 11, 22, 23, 29, 33, 40, 26, 27, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_0 : PLift (seg 86 9518574004480648414751 ((B.liftOK 173 2)) ds173 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_1 : PLift (seg 86 9518574004480648414751 ((B.liftOK 173 2)) ds173 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_2 : PLift (seg 86 9518574004480648414751 ((B.liftOK 173 2)) ds173 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_3 : PLift (seg 86 9518574004480648414751 ((B.liftOK 173 2)) ds173 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_4 : PLift (seg 86 9518574004480648414751 ((B.liftOK 173 2)) ds173 5 39 = true) := ⟨by decide +kernel⟩
theorem case173 : PrimeCase 173 :=
  prime_case_log (g := 2) (lift := (B.liftOK 173 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 9518574004480648414751) (ds := ds173) [(1, 0), (1, 0), (1, 0), (2, 0), (39, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch173_0.down, srch173_1.down, srch173_2.down, srch173_3.down, srch173_4.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 179 -/

def ds179 : List ℕ := [0, 3, 7, 8, 26, 9, 12, 13, 20, 22, 30, 31, 32, 40, 41, 42, 2, 4, 5, 6, 10, 11, 16, 17, 21, 23, 24, 25, 27, 28, 33, 34, 36, 37, 38, 43, 44, 14, 15, 29, 35, 39, 18, 19, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_0 : PLift (seg 89 14658520730436631136862239 ((B.liftOK 179 2)) ds179 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_1 : PLift (seg 89 14658520730436631136862239 ((B.liftOK 179 2)) ds179 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_2 : PLift (seg 89 14658520730436631136862239 ((B.liftOK 179 2)) ds179 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_3 : PLift (seg 89 14658520730436631136862239 ((B.liftOK 179 2)) ds179 3 42 = true) := ⟨by decide +kernel⟩
theorem case179 : PrimeCase 179 :=
  prime_case_log (g := 2) (lift := (B.liftOK 179 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 14658520730436631136862239) (ds := ds179) [(1, 0), (1, 0), (1, 0), (42, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch179_0.down, srch179_1.down, srch179_2.down, srch179_3.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 181 -/

def ds181 : List ℕ := [0, 3, 14, 15, 4, 5, 31, 33, 41, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 24, 25, 26, 27, 30, 32, 37, 38, 39, 40, 42, 43, 2, 6, 11, 12, 17, 22, 28, 29, 36, 44, 23, 34, 35, 45, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_0 : PLift (seg 90 38705037318558041411518495 ((B.liftOK 181 2)) ds181 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_1 : PLift (seg 90 38705037318558041411518495 ((B.liftOK 181 2)) ds181 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_2 : PLift (seg 90 38705037318558041411518495 ((B.liftOK 181 2)) ds181 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_3 : PLift (seg 90 38705037318558041411518495 ((B.liftOK 181 2)) ds181 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_4 : PLift (seg 90 38705037318558041411518495 ((B.liftOK 181 2)) ds181 4 42 = true) := ⟨by decide +kernel⟩
theorem case181 : PrimeCase 181 :=
  prime_case_log (g := 2) (lift := (B.liftOK 181 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 38705037318558041411518495) (ds := ds181) [(1, 0), (1, 0), (1, 0), (1, 0), (42, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch181_0.down, srch181_1.down, srch181_2.down, srch181_3.down, srch181_4.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 191 -/

def ds191 : List ℕ := [0, 3, 5, 18, 19, 4, 9, 10, 11, 14, 15, 16, 20, 22, 23, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 2, 8, 12, 13, 17, 21, 24, 29, 30, 42, 45, 47, 6, 7, 41, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_0 : PLift (seg 95 4361804513984928802217140255 ((B.liftOK 191 189)) ds191 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_1 : PLift (seg 95 4361804513984928802217140255 ((B.liftOK 191 189)) ds191 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_2 : PLift (seg 95 4361804513984928802217140255 ((B.liftOK 191 189)) ds191 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_3 : PLift (seg 95 4361804513984928802217140255 ((B.liftOK 191 189)) ds191 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_4 : PLift (seg 95 4361804513984928802217140255 ((B.liftOK 191 189)) ds191 4 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_5 : PLift (seg 95 4361804513984928802217140255 ((B.liftOK 191 189)) ds191 7 41 = true) := ⟨by decide +kernel⟩
theorem case191 : PrimeCase 191 :=
  prime_case_log (g := 189) (lift := (B.liftOK 191 189)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 4361804513984928802217140255) (ds := ds191) [(1, 0), (1, 0), (1, 0), (1, 0), (3, 0), (41, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch191_0.down, srch191_1.down, srch191_2.down, srch191_3.down, srch191_4.down, srch191_5.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 193 -/

def ds193 : List ℕ := [0, 6, 8, 17, 22, 26, 31, 1, 2, 3, 10, 11, 13, 15, 18, 19, 20, 21, 24, 25, 29, 30, 32, 33, 36, 37, 40, 41, 42, 44, 45, 48, 4, 5, 7, 9, 14, 16, 23, 27, 28, 38, 39, 43, 47, 35, 12, 46, 34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_0 : PLift (seg 96 5164536709276555521661338947 ((B.liftOK 193 5)) ds193 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_1 : PLift (seg 96 5164536709276555521661338947 ((B.liftOK 193 5)) ds193 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_2 : PLift (seg 96 5164536709276555521661338947 ((B.liftOK 193 5)) ds193 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_3 : PLift (seg 96 5164536709276555521661338947 ((B.liftOK 193 5)) ds193 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_4 : PLift (seg 96 5164536709276555521661338947 ((B.liftOK 193 5)) ds193 4 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_5 : PLift (seg 96 5164536709276555521661338947 ((B.liftOK 193 5)) ds193 10 39 = true) := ⟨by decide +kernel⟩
theorem case193 : PrimeCase 193 :=
  prime_case_log (g := 5) (lift := (B.liftOK 193 5)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 5164536709276555521661338947) (ds := ds193) [(1, 0), (1, 0), (1, 0), (1, 0), (6, 0), (39, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch193_0.down, srch193_1.down, srch193_2.down, srch193_3.down, srch193_4.down, srch193_5.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 197 -/

def ds197 : List ℕ := [0, 3, 14, 18, 19, 26, 37, 38, 39, 47, 48, 4, 5, 6, 9, 10, 11, 12, 20, 21, 22, 24, 25, 27, 30, 31, 34, 35, 43, 44, 45, 46, 49, 2, 7, 13, 17, 23, 28, 29, 32, 33, 36, 40, 41, 42, 8, 15, 16, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_0 : PLift (seg 98 4400509760685642249911926815 ((B.liftOK 197 2)) ds197 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_1 : PLift (seg 98 4400509760685642249911926815 ((B.liftOK 197 2)) ds197 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_2 : PLift (seg 98 4400509760685642249911926815 ((B.liftOK 197 2)) ds197 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_3 : PLift (seg 98 4400509760685642249911926815 ((B.liftOK 197 2)) ds197 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_4 : PLift (seg 98 4400509760685642249911926815 ((B.liftOK 197 2)) ds197 5 45 = true) := ⟨by decide +kernel⟩
theorem case197 : PrimeCase 197 :=
  prime_case_log (g := 2) (lift := (B.liftOK 197 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 4400509760685642249911926815) (ds := ds197) [(1, 0), (1, 0), (1, 0), (2, 0), (45, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch197_0.down, srch197_1.down, srch197_2.down, srch197_3.down, srch197_4.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 199 -/

def ds199 : List ℕ := [0, 3, 4, 8, 9, 13, 7, 11, 17, 18, 19, 29, 30, 31, 33, 34, 37, 38, 39, 40, 45, 46, 47, 48, 2, 5, 6, 10, 12, 16, 20, 21, 23, 24, 25, 28, 32, 35, 36, 41, 42, 43, 44, 22, 26, 27, 14, 15, 49, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_0 : PLift (seg 99 7698597967311979154350538783 ((B.liftOK 199 197)) ds199 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_1 : PLift (seg 99 7698597967311979154350538783 ((B.liftOK 199 197)) ds199 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_2 : PLift (seg 99 7698597967311979154350538783 ((B.liftOK 199 197)) ds199 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_3 : PLift (seg 99 7698597967311979154350538783 ((B.liftOK 199 197)) ds199 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_4 : PLift (seg 99 7698597967311979154350538783 ((B.liftOK 199 197)) ds199 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_5 : PLift (seg 99 7698597967311979154350538783 ((B.liftOK 199 197)) ds199 6 44 = true) := ⟨by decide +kernel⟩
theorem case199 : PrimeCase 199 :=
  prime_case_log (g := 197) (lift := (B.liftOK 199 197)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 7698597967311979154350538783) (ds := ds199) [(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (44, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch199_0.down, srch199_1.down, srch199_2.down, srch199_3.down, srch199_4.down, srch199_5.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 211 -/

def ds211 : List ℕ := [0, 3, 11, 33, 34, 44, 4, 5, 9, 12, 16, 25, 26, 27, 35, 40, 46, 51, 52, 2, 6, 7, 8, 10, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 30, 31, 32, 36, 37, 38, 39, 41, 45, 47, 50, 14, 29, 48, 28, 42, 43, 49, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_0 : PLift (seg 105 20039306682684136435056902175 ((B.liftOK 211 2)) ds211 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_1 : PLift (seg 105 20039306682684136435056902175 ((B.liftOK 211 2)) ds211 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_2 : PLift (seg 105 20039306682684136435056902175 ((B.liftOK 211 2)) ds211 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_3 : PLift (seg 105 20039306682684136435056902175 ((B.liftOK 211 2)) ds211 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_4 : PLift (seg 105 20039306682684136435056902175 ((B.liftOK 211 2)) ds211 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_5 : PLift (seg 105 20039306682684136435056902175 ((B.liftOK 211 2)) ds211 6 47 = true) := ⟨by decide +kernel⟩
theorem case211 : PrimeCase 211 :=
  prime_case_log (g := 2) (lift := (B.liftOK 211 2)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 20039306682684136435056902175) (ds := ds211) [(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (47, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch211_0.down, srch211_1.down, srch211_2.down, srch211_3.down, srch211_4.down, srch211_5.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 223 -/

def ds223 : List ℕ := [0, 12, 15, 30, 2, 6, 13, 20, 21, 22, 23, 33, 34, 39, 40, 41, 44, 49, 53, 54, 3, 7, 8, 9, 10, 11, 14, 16, 17, 18, 24, 25, 29, 31, 32, 35, 36, 37, 45, 46, 48, 51, 52, 55, 4, 5, 19, 26, 27, 28, 38, 50, 47, 1, 43, 42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_0 : PLift (seg 111 164400294131328865354685031120935 ((B.liftOK 223 3)) ds223 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_1 : PLift (seg 111 164400294131328865354685031120935 ((B.liftOK 223 3)) ds223 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_2 : PLift (seg 111 164400294131328865354685031120935 ((B.liftOK 223 3)) ds223 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_3 : PLift (seg 111 164400294131328865354685031120935 ((B.liftOK 223 3)) ds223 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_4 : PLift (seg 111 164400294131328865354685031120935 ((B.liftOK 223 3)) ds223 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_5 : PLift (seg 111 164400294131328865354685031120935 ((B.liftOK 223 3)) ds223 6 50 = true) := ⟨by decide +kernel⟩
theorem case223 : PrimeCase 223 :=
  prime_case_log (g := 3) (lift := (B.liftOK 223 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 164400294131328865354685031120935) (ds := ds223) [(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (50, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch223_0.down, srch223_1.down, srch223_2.down, srch223_3.down, srch223_4.down, srch223_5.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 229 -/

def ds229 : List ℕ := [0, 7, 28, 51, 1, 24, 30, 36, 54, 57, 2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 29, 31, 32, 33, 34, 37, 38, 39, 40, 43, 44, 45, 47, 49, 50, 53, 55, 56, 8, 17, 25, 26, 35, 42, 46, 52, 5, 22, 27, 48, 20, 41, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_0 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_1 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_2 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_3 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_4 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_5 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_6 : PLift (seg 114 811677848920909610281382069682219 ((B.liftOK 229 6)) ds229 7 51 = true) := ⟨by decide +kernel⟩
theorem case229 : PrimeCase 229 :=
  prime_case_log (g := 6) (lift := (B.liftOK 229 6)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 811677848920909610281382069682219) (ds := ds229) [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (51, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch229_0.down, srch229_1.down, srch229_2.down, srch229_3.down, srch229_4.down, srch229_5.down, srch229_6.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 233 -/

def ds233 : List ℕ := [0, 10, 16, 34, 2, 7, 11, 13, 22, 31, 43, 58, 3, 4, 8, 12, 14, 15, 17, 18, 19, 21, 23, 25, 26, 30, 32, 33, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 6, 20, 24, 27, 28, 29, 36, 5, 9, 35, 1, 45, 44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_0 : PLift (seg 116 5449946845633243871882874385858599 ((B.liftOK 233 3)) ds233 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_1 : PLift (seg 116 5449946845633243871882874385858599 ((B.liftOK 233 3)) ds233 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_2 : PLift (seg 116 5449946845633243871882874385858599 ((B.liftOK 233 3)) ds233 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_3 : PLift (seg 116 5449946845633243871882874385858599 ((B.liftOK 233 3)) ds233 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_4 : PLift (seg 116 5449946845633243871882874385858599 ((B.liftOK 233 3)) ds233 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_5 : PLift (seg 116 5449946845633243871882874385858599 ((B.liftOK 233 3)) ds233 6 53 = true) := ⟨by decide +kernel⟩
theorem case233 : PrimeCase 233 :=
  prime_case_log (g := 3) (lift := (B.liftOK 233 3)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 5449946845633243871882874385858599) (ds := ds233) [(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (53, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch233_0.down, srch233_1.down, srch233_2.down, srch233_3.down, srch233_4.down, srch233_5.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 241 -/

def ds241 : List ℕ := [0, 1, 30, 51, 9, 12, 19, 40, 59, 2, 3, 4, 5, 10, 13, 14, 16, 17, 18, 22, 24, 26, 28, 29, 33, 34, 36, 41, 44, 46, 48, 49, 52, 53, 54, 55, 56, 6, 7, 11, 15, 20, 21, 23, 27, 31, 37, 39, 42, 43, 45, 47, 57, 60, 25, 32, 35, 38, 8, 58, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_0 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_1 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_2 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_3 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_4 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_5 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 5 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_6 : PLift (seg 120 168749689108640904711985609659650067 ((B.liftOK 241 7)) ds241 8 53 = true) := ⟨by decide +kernel⟩
theorem case241 : PrimeCase 241 :=
  prime_case_log (g := 7) (lift := (B.liftOK 241 7)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 168749689108640904711985609659650067) (ds := ds241) [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 0), (53, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch241_0.down, srch241_1.down, srch241_2.down, srch241_3.down, srch241_4.down, srch241_5.down, srch241_6.down, Nat.le_of_ble_eq_true rfl⟩)

/-! ### p = 251 -/

def ds251 : List ℕ := [0, 5, 7, 47, 11, 29, 39, 48, 4, 8, 9, 10, 13, 17, 23, 30, 32, 33, 35, 36, 37, 38, 51, 54, 55, 56, 57, 59, 60, 62, 2, 3, 6, 12, 14, 16, 19, 20, 22, 24, 25, 26, 27, 28, 31, 34, 42, 43, 44, 45, 49, 50, 52, 53, 58, 15, 18, 21, 46, 61, 1, 41, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_0 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_1 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_2 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_3 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_4 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_5 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_6 : PLift (seg 125 27341957305968815759586866248319087 ((B.liftOK 251 248)) ds251 7 56 = true) := ⟨by decide +kernel⟩
theorem case251 : PrimeCase 251 :=
  prime_case_log (g := 248) (lift := (B.liftOK 251 248)) (by norm_num) (by norm_num) (by decide +kernel) (B.liftOK_spec (by norm_num) (by norm_num)) (search_spec (BM := 27341957305968815759586866248319087) (ds := ds251) [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (56, 0)] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) ⟨srch251_0.down, srch251_1.down, srch251_2.down, srch251_3.down, srch251_4.down, srch251_5.down, srch251_6.down, Nat.le_of_ble_eq_true rfl⟩)

end LR9

noncomputable section

namespace LW
open Finset
open LR9 (pk enc pk_succ pk_congr pk_add pk_lt pow256 pk_testBit toNat_lt toNat_testBit enc_lt enc_testBit enc_bit enc_congr enc_and enc_xor enc_eq_zero enc_sub enc_single enc_sub_single enc_card enc_low shift_bit enc_mul)

open Finset

theorem unitAddCircle_dist_neg (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right, QuotientAddGroup.mk_neg, norm_neg]

theorem unitAddCircle_dist_abs_single (x : ℝ) :
    dist ((|x| : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, unitAddCircle_dist_neg]

theorem unitAddCircle_dist_eq_abs_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    dist (x : UnitAddCircle) 0 = |x| := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  have hround_zero : round x = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have hint : (1 : ℤ) ≤ |round x| := Int.one_le_abs hne
      exact_mod_cast hint
    have h2 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have h3 : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
      calc
        |(round x : ℝ)| = |((round x : ℝ) - x) + x| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x| := by rw [abs_sub_comm]
    linarith
  rw [hround_zero, Int.cast_zero, sub_zero]

theorem unitAddCircle_int_cast_eq_zero (z : ℤ) :
    (((z : ℝ) : UnitAddCircle)) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

theorem unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

theorem unitAddCircle_dist_ge_of_Icc_zero (x δ : ℝ)
    (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  refine unitAddCircle_dist_ge_of_Icc x δ 0 ?_ ?_
  · simp [h1]
  · simp [h2]

theorem exists_subinterval_dist_ge (A B δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hLδ : L + 2 * δ ≤ 1) (hBA : 2 * L + 2 * δ ≤ B - A) :
    ∃ C D : ℝ, ∃ m : ℤ,
      A ≤ C ∧ D ≤ B ∧ D - C = L ∧ (m : ℝ) + δ ≤ C ∧ D ≤ (m : ℝ) + 1 - δ := by
  set k : ℤ := ⌊A⌋
  have hk1 : (k : ℝ) ≤ A := Int.floor_le A
  have hk2 : A < (k : ℝ) + 1 := Int.lt_floor_add_one A
  rcases le_or_gt A ((k : ℝ) + δ) with hA1 | hA1
  · refine ⟨(k : ℝ) + δ, (k : ℝ) + δ + L, k, hA1, ?_, by ring, le_rfl, ?_⟩
    · linarith
    · linarith
  · rcases le_or_gt (A + L) ((k : ℝ) + 1 - δ) with hA2 | hA2
    · refine ⟨A, A + L, k, le_rfl, ?_, by ring, hA1.le, hA2⟩
      linarith
    · refine ⟨(k : ℝ) + 1 + δ, (k : ℝ) + 1 + δ + L, k + 1, ?_, ?_, by ring, ?_, ?_⟩
      · linarith
      · linarith
      · push_cast; linarith
      · push_cast; linarith

theorem lrc_pos_one (v : Fin 1 → ℝ) (hv : ∀ i : Fin 1, 0 < v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 1, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((1 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  refine ⟨1 / (2 * v 0), by positivity, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  have hmul : 1 / (2 * v 0) * v 0 = (1 : ℝ) / 2 := by field_simp [ne_of_gt hv0]
  rw [hmul]
  have hcast : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  exact unitAddCircle_dist_ge_of_Icc_zero (1 / 2) (1 / 2) (by norm_num) (by norm_num)

theorem lrc_pos_two (v : Fin 2 → ℝ) (hv : ∀ i : Fin 2, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 2, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((2 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  have hv1 : 0 < v 1 := hv 1
  have hv01 : v 0 < v 1 := hmono (by decide)
  have hcast : (1 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [hcast]
  rcases lt_or_ge (v 1) (2 * v 0) with hlt | hge
  · refine ⟨1 / (3 * v 0), by positivity, fun i => ?_⟩
    fin_cases i
    · change dist ((1 / (3 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have hmul : 1 / (3 * v 0) * v 0 = (1 : ℝ) / 3 := by field_simp [ne_of_gt hv0]
      rw [hmul]
      exact unitAddCircle_dist_ge_of_Icc_zero (1 / 3) (1 / 3) (by norm_num) (by norm_num)
    · change dist ((1 / (3 * v 0) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h_eq : 1 / (3 * v 0) * v 1 = v 1 / (3 * v 0) := one_div_mul_eq_div (3 * v 0) (v 1)
      rw [h_eq]
      have hlo : (1 : ℝ) / 3 ≤ v 1 / (3 * v 0) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hhi : v 1 / (3 * v 0) ≤ 1 - 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
  · have hlen : 2 * (0 : ℝ) + 2 * (1 / 3 : ℝ) ≤
        (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) := by
      have hsub : (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) = v 1 / (3 * v 0) := by ring
      rw [hsub, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨C, D, m, hAC, hDB, hDC, hm1, hm2⟩ :=
      exists_subinterval_dist_ge (v 1 / (3 * v 0)) ((2 * v 1) / (3 * v 0)) (1 / 3) 0
        (by norm_num) le_rfl (by norm_num) hlen
    have hCD : C = D := by linarith
    refine ⟨C / v 1, le_div_iff₀ hv1 |>.mpr (by linarith [show (0 : ℝ) ≤ v 1 / (3 * v 0) by positivity]), fun i => ?_⟩
    fin_cases i
    · change dist ((C / v 1 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h1 : v 1 ≤ C * (3 * v 0) := (div_le_iff₀ (by positivity)).mp hAC
      have h2 : C * (3 * v 0) ≤ 2 * v 1 := (le_div_iff₀ (by positivity)).mp (hCD.symm ▸ hDB)
      rw [div_mul_eq_mul_div C (v 1) (v 0)]
      have hlo : (1 : ℝ) / 3 ≤ (C * v 0) / v 1 := by rw [le_div_iff₀ hv1]; linarith
      have hhi : (C * v 0) / v 1 ≤ 1 - 1 / 3 := by rw [div_le_iff₀ hv1]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
    · change dist ((C / v 1 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      rw [div_mul_cancel₀ C (ne_of_gt hv1)]
      exact unitAddCircle_dist_ge_of_Icc C (1 / 3) m hm1 (hCD ▸ hm2)

theorem lrc_nat_gcd_reduction_gen (m : ℕ) (δ : ℝ) (hm : 1 ≤ m) (w : Fin m → ℕ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (h_prim : ∀ (w' : Fin m → ℕ), (∀ i : Fin m, 0 < w' i) → StrictMono w' →
      Finset.univ.gcd w' = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (w' i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ := by
  let g : ℕ := Finset.univ.gcd w
  have i0_mem : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hg_ne : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos ⟨0, by omega⟩) ((Finset.gcd_eq_zero_iff.mp hg0) _ i0_mem)
  let w' : Fin m → ℕ := fun i => w i / g
  have hw_mul : ∀ i : Fin m, g * w' i = w i :=
    fun i => Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw'_pos : ∀ i : Fin m, 0 < w' i := by
    intro i
    rcases Nat.eq_zero_or_pos (w' i) with hw'0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos i) (by rw [← hw_mul i, hw'0, mul_zero])
    · exact hpos
  have hw'_mono : StrictMono w' := fun i j hij =>
    lt_of_mul_lt_mul_left' (by rw [hw_mul i, hw_mul j]; exact hw_mono hij)
  have hw'_gcd : Finset.univ.gcd w' = 1 := by
    apply Nat.dvd_one.mp
    have hdvd_g : g * Finset.univ.gcd w' ∣ g * 1 := by
      rw [mul_one]; refine Finset.dvd_gcd fun i hi => ?_
      rw [← hw_mul i]; exact mul_dvd_mul_left g (Finset.gcd_dvd hi)
    exact (mul_dvd_mul_iff_left hg_ne).mp hdvd_g
  obtain ⟨t', ht'0, ht'⟩ := h_prim w' hw'_pos hw'_mono hw'_gcd
  refine ⟨t' / (g : ℝ), by positivity, fun i => ?_⟩
  have hwi_cast : (w i : ℝ) = (g : ℝ) * (w' i : ℝ) := by exact_mod_cast (hw_mul i).symm
  have h_scale : t' / (g : ℝ) * (w i : ℝ) = t' * (w' i : ℝ) := by
    rw [hwi_cast]; field_simp [Nat.cast_ne_zero.mpr hg_ne]
  rw [h_scale]; exact ht' i

theorem mss_gcd_eq_nat_gcd (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)
  · exact GCDMonoid.dvd_gcd (Nat.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)

theorem finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ) :
    ∃ c : ι → ℤ, ((s.gcd w : ℕ) : ℤ) = ∑ i ∈ s, c i * (w i : ℤ) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | cons a s has ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_cons, mss_gcd_eq_nat_gcd]
    let A := Nat.gcdA (w a) (s.gcd w)
    let B := Nat.gcdB (w a) (s.gcd w)
    refine ⟨fun i => if i = a then A else B * c i, ?_⟩
    rw [Finset.sum_cons]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ x ∈ s, (if x = a then A else B * c x) * (w x : ℤ) =
        B * ∑ x ∈ s, c x * (w x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => has (h ▸ hx)
      rw [if_neg hne, mul_assoc]
    rw [hsum, ← hc]
    have hbez := Nat.gcd_eq_gcd_ab (w a) (s.gcd w)
    linarith

theorem exists_short_nonproportional_vec_gen {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ_pos : 0 < ℓ)
    {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (hsum : ℓ ^ (k - 1) < ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) :
    ∃ (q : Fin k → ℤ) (β : ℝ),
      (¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) ∧
      (∀ i : Fin k, |(q i : ℝ) + β * (w i : ℝ)| ≤ 1 / (ℓ : ℝ)) := by
  obtain ⟨c, hc0⟩ := finset_gcd_bezout (Finset.univ : Finset (Fin k)) w
  rw [hgcd] at hc0
  have hc : ∑ i : Fin k, c i * (w i : ℤ) = 1 := hc0.symm
  have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ_pos⟩
  let bLin : (Fin k → ZMod ℓ) → ZMod ℓ := fun y => ∑ i : Fin k, (c i : ZMod ℓ) * y i
  have hbLin_w : bLin (fun i => (w i : ZMod ℓ)) = 1 := by
    have h := congr_arg (Int.cast : ℤ → ZMod ℓ) hc
    simpa [bLin, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h
  have hbLin_add : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i + t * (w i : ZMod ℓ)) = bLin y + t := by
    intro y t
    dsimp [bLin]
    have h1 : ∑ i : Fin k, (c i : ZMod ℓ) * (y i + t * (w i : ZMod ℓ)) =
        (∑ i : Fin k, (c i : ZMod ℓ) * y i) +
        t * (∑ i : Fin k, (c i : ZMod ℓ) * (w i : ZMod ℓ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    change bLin y + t * bLin (fun i => (w i : ZMod ℓ)) = bLin y + t
    rw [hbLin_w, mul_one]
  have hbLin_sub : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i - t * (w i : ZMod ℓ)) = bLin y - t := by
    intro y t
    have h := hbLin_add y (-t)
    simpa [sub_eq_add_neg, neg_mul] using h
  let kerEquiv : { u : Fin k → ZMod ℓ // bLin u = 0 } × ZMod ℓ ≃ (Fin k → ZMod ℓ) :=
    { toFun := fun p i => p.1.1 i + p.2 * (w i : ZMod ℓ)
      invFun := fun y => (⟨fun i => y i - bLin y * (w i : ZMod ℓ), by
        rw [hbLin_sub, sub_self]⟩, bLin y)
      left_inv := by
        rintro ⟨⟨u, hu⟩, t⟩
        have hL : bLin (fun i => u i + t * (w i : ZMod ℓ)) = t := by
          rw [hbLin_add, hu, zero_add]
        ext i
        · dsimp; rw [hL]; ring
        · dsimp; exact hL
      right_inv := by
        intro y; ext i; dsimp; ring }
  have hcard_ker : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } = ℓ ^ (k - 1) := by
    have hcard := Fintype.card_congr kerEquiv
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    have hk_eq : ℓ ^ k = ℓ ^ (k - 1) * ℓ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hk_eq] at hcard
    exact Nat.mul_right_cancel hℓ_pos hcard
  let NP : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let Idx : Type := Σ S : { S : Finset (Fin k) // S ∈ NP }, Fin (S.1.gcd w)
  have hcard_idx : Fintype.card Idx = ∑ S ∈ NP, S.gcd w := by
    dsimp [Idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach NP (fun S => S.gcd w)
  have hsub_ne : ∀ {S : Finset (Fin k)}, S ∈ NP → S.Nonempty :=
    fun hS => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have hsub_gcd_pos : ∀ {S : Finset (Fin k)}, S ∈ NP → 0 < S.gcd w := by
    intro S hS
    obtain ⟨i₀, hi₀⟩ := hsub_ne hS
    have hdvd : S.gcd w ∣ w i₀ := Finset.gcd_dvd hi₀
    rcases Nat.eq_zero_or_pos (S.gcd w) with h0 | hpos
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd (Nat.ne_of_gt (hw i₀))
    · exact hpos
  let alphaVal : Idx → ℝ := fun x => (x.2.val : ℝ) / ((x.1.1.gcd w : ℕ) : ℝ)
  have halpha_nonneg : ∀ x : Idx, 0 ≤ alphaVal x := fun x => by dsimp [alphaVal]; positivity
  have halpha_lt_one : ∀ x : Idx, alphaVal x < 1 := by
    intro x
    dsimp [alphaVal]
    have hg : (0 : ℝ) < ((x.1.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    rw [div_lt_one hg]
    exact Nat.cast_lt.mpr x.2.isLt
  let zVec : Idx → Fin k → ℤ := fun x i =>
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    if i ∈ x.1.1 then - ((x.2.val : ℤ) * (q_div : ℤ))
    else ⌊(1 : ℝ) - alphaVal x * (w i : ℝ)⌋
  have hz_mem : ∀ (x : Idx) {i : Fin k}, i ∈ x.1.1 →
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 := by
    intro x i hi
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    have hz : zVec x i = - ((x.2.val : ℤ) * (q_div : ℤ)) := by simp [zVec, hi, g, q_div]
    have hdvd : g ∣ w i := Finset.gcd_dvd hi
    have hmul : q_div * g = w i := Nat.div_mul_cancel hdvd
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    have hmul_real : (q_div : ℝ) * (g : ℝ) = (w i : ℝ) := by exact_mod_cast hmul
    have ha : alphaVal x = (x.2.val : ℝ) / (g : ℝ) := rfl
    rw [hz, ha, ← hmul_real]
    push_cast
    field_simp [ne_of_gt hg_pos]
    ring
  have hz_not_mem : ∀ (x : Idx) {i : Fin k}, i ∉ x.1.1 →
      0 < (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i hi
    dsimp [zVec]
    simp only [hi, ↓reduceIte]
    have h1 := Int.sub_one_lt_floor ((1 : ℝ) - alphaVal x * (w i : ℝ))
    have h2 := Int.floor_le ((1 : ℝ) - alphaVal x * (w i : ℝ))
    constructor <;> linarith
  have hz_Icc : ∀ (x : Idx) (i : Fin k),
      0 ≤ (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i
    by_cases hi : i ∈ x.1.1
    · rw [hz_mem x hi]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨hpos, hle⟩ := hz_not_mem x hi; exact ⟨le_of_lt hpos, hle⟩
  have hz_zero_iff : ∀ (x : Idx) (i : Fin k),
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 ↔ i ∈ x.1.1 := by
    intro x i
    constructor
    · intro h0
      by_contra hi
      have hpos := (hz_not_mem x hi).1
      linarith
    · exact hz_mem x
  have hz_inj : ∀ {x₁ x₂ : Idx} {m : ℤ},
      (∀ i : Fin k, zVec x₁ i - zVec x₂ i = m * (w i : ℤ)) → x₁ = x₂ := by
    intro x₁ x₂ m hmod
    obtain ⟨i₁, hi₁⟩ := hsub_ne x₁.1.2
    obtain ⟨i₂, hi₂⟩ := hsub_ne x₂.1.2
    have hm_le : (m : ℝ) ≤ alphaVal x₂ - alphaVal x₁ := by
      have hz1 := hz_mem x₁ hi₁
      have hz2 := (hz_Icc x₂ i₁).1
      have hdiff : (zVec x₁ i₁ : ℝ) - (zVec x₂ i₁ : ℝ) = (m : ℝ) * (w i₁ : ℝ) := by
        exact_mod_cast hmod i₁
      have hw1 : (0 : ℝ) < (w i₁ : ℝ) := Nat.cast_pos.mpr (hw i₁)
      have hprod : 0 ≤ (alphaVal x₂ - alphaVal x₁ - (m : ℝ)) * (w i₁ : ℝ) := by linarith
      have hnonneg : 0 ≤ alphaVal x₂ - alphaVal x₁ - (m : ℝ) :=
        nonneg_of_mul_nonneg_left hprod hw1
      linarith
    have hm_ge : alphaVal x₂ - alphaVal x₁ ≤ (m : ℝ) := by
      have hz2 := hz_mem x₂ hi₂
      have hz1 := (hz_Icc x₁ i₂).1
      have hdiff : (zVec x₁ i₂ : ℝ) - (zVec x₂ i₂ : ℝ) = (m : ℝ) * (w i₂ : ℝ) := by
        exact_mod_cast hmod i₂
      have hw2 : (0 : ℝ) < (w i₂ : ℝ) := Nat.cast_pos.mpr (hw i₂)
      have hprod : 0 ≤ ((m : ℝ) - (alphaVal x₂ - alphaVal x₁)) * (w i₂ : ℝ) := by linarith
      have hnonneg : 0 ≤ (m : ℝ) - (alphaVal x₂ - alphaVal x₁) :=
        nonneg_of_mul_nonneg_left hprod hw2
      linarith
    have hm_eq : (m : ℝ) = alphaVal x₂ - alphaVal x₁ := le_antisymm hm_le hm_ge
    have ha1_0 := halpha_nonneg x₁
    have ha1_1 := halpha_lt_one x₁
    have ha2_0 := halpha_nonneg x₂
    have ha2_1 := halpha_lt_one x₂
    have hm_gt : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have hm_lt : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_gt_int : (-1 : ℤ) < m := Int.cast_lt.mp hm_gt
    have hm_lt_int : m < 1 := Int.cast_lt.mp hm_lt
    have hm0 : m = 0 := by omega
    have halpha : alphaVal x₁ = alphaVal x₂ := by
      rw [hm0, Int.cast_zero] at hm_eq
      linarith
    have hz_eq : ∀ i : Fin k, zVec x₁ i = zVec x₂ i := by
      intro i
      have h := hmod i
      rw [hm0, zero_mul, sub_eq_zero] at h
      exact h
    have hS_eq : x₁.1 = x₂.1 := by
      apply Subtype.ext
      ext i
      rw [← hz_zero_iff x₁ i, ← hz_zero_iff x₂ i, hz_eq i, halpha]
    rcases x₁ with ⟨S₁, r₁⟩
    rcases x₂ with ⟨S₂, r₂⟩
    dsimp at hS_eq
    subst hS_eq
    congr 1
    apply Fin.ext
    dsimp [alphaVal] at halpha
    have hg_pos : (0 : ℝ) < ((S₁.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos S₁.2)
    have hr_real : (r₁.val : ℝ) = (r₂.val : ℝ) := (div_left_inj' (ne_of_gt hg_pos)).mp halpha
    exact_mod_cast hr_real
  let proj : Idx → { u : Fin k → ZMod ℓ // bLin u = 0 } :=
    fun x => (kerEquiv.symm (fun i => (zVec x i : ZMod ℓ))).1
  have hcard_lt : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } < Fintype.card Idx := by
    rw [hcard_ker, hcard_idx]
    exact hsum
  obtain ⟨x₁, x₂, hne, hproj⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard_lt
  let y₁ : Fin k → ZMod ℓ := fun i => (zVec x₁ i : ZMod ℓ)
  let y₂ : Fin k → ZMod ℓ := fun i => (zVec x₂ i : ZMod ℓ)
  let t_mod : ZMod ℓ := bLin y₁ - bLin y₂
  let m : ℤ := (t_mod.val : ℤ)
  have hdvd : ∀ i : Fin k, (ℓ : ℤ) ∣ (zVec x₁ i - zVec x₂ i - m * (w i : ℤ)) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h_eq_i := congr_fun (congr_arg Subtype.val hproj) i
    dsimp [proj, kerEquiv] at h_eq_i
    have ht_cast : (m : ZMod ℓ) = t_mod := by
      dsimp [m]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [ht_cast]
    dsimp [t_mod, y₁, y₂]
    linear_combination h_eq_i
  let q : Fin k → ℤ := fun i => Classical.choose (hdvd i)
  have hq_spec : ∀ i : Fin k, zVec x₁ i - zVec x₂ i - m * (w i : ℤ) = (ℓ : ℤ) * q i :=
    fun i => Classical.choose_spec (hdvd i)
  have hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ) := by
    rintro ⟨γ, hγ⟩
    have hreal : ∀ i : Fin k,
        (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) = ((m : ℝ) + (ℓ : ℝ) * γ) * (w i : ℝ) := by
      intro i
      have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
          (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
      rw [hγ i] at hi
      linarith
    let m' : ℤ := ∑ i : Fin k, c i * (zVec x₁ i - zVec x₂ i)
    have hm'_real : (m' : ℝ) = (m : ℝ) + (ℓ : ℝ) * γ := by
      dsimp [m']
      push_cast
      have hsum_eq : ∑ i : Fin k, (c i : ℝ) * ((zVec x₁ i : ℝ) - (zVec x₂ i : ℝ)) =
          ((m : ℝ) + (ℓ : ℝ) * γ) * ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hreal i]
        ring
      have hc_real : ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) = 1 := by exact_mod_cast hc
      rw [hsum_eq, hc_real, mul_one]
    have hmod_m' : ∀ i : Fin k, zVec x₁ i - zVec x₂ i = m' * (w i : ℤ) := by
      intro i
      have hi := hreal i
      rw [← hm'_real] at hi
      exact_mod_cast hi
    exact hne (hz_inj hmod_m')
  let β : ℝ := (alphaVal x₁ - alphaVal x₂ + (m : ℝ)) / (ℓ : ℝ)
  refine ⟨q, β, hnot_prop, ?_⟩
  intro i
  have hℓ_real_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hlin : (ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ)) =
      ((zVec x₁ i : ℝ) + alphaVal x₁ * (w i : ℝ)) -
      ((zVec x₂ i : ℝ) + alphaVal x₂ * (w i : ℝ)) := by
    have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
        (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
    dsimp [β]
    field_simp [ne_of_gt hℓ_real_pos]
    linarith
  obtain ⟨hz1_0, hz1_1⟩ := hz_Icc x₁ i
  obtain ⟨hz2_0, hz2_1⟩ := hz_Icc x₂ i
  have habs_mul : |(ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ))| ≤ 1 := by
    rw [hlin, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hℓ_real_pos] at habs_mul
  rw [le_div_iff₀ hℓ_real_pos]
  linarith

theorem exists_merged_speeds {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hmono : StrictMono w) {q : Fin k → ℤ}
    (hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) :
    ∃ (Δw Δq : ℤ) (m : ℕ) (u : Fin m → ℕ),
      1 ≤ m ∧ m < k ∧ (∀ j : Fin m, 0 < u j) ∧ StrictMono u ∧
      ∀ i : Fin k, ∃ j : Fin m, |q i * Δw - (w i : ℤ) * Δq| = (u j : ℤ) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ratio : Fin k → ℝ := fun i => (q i : ℝ) / (w i : ℝ)
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ ratio huniv_ne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ ratio huniv_ne
  have hlt_ratio : ratio i_min < ratio i_max := by
    rcases lt_or_eq_of_le (hmin i_max (Finset.mem_univ _)) with hlt | heq
    · exact hlt
    · exfalso
      apply hnot_prop
      refine ⟨ratio i_min, fun i => ?_⟩
      have hi_ge := hmin i (Finset.mem_univ _)
      have hi_le := hmax i (Finset.mem_univ _)
      have hi_eq : ratio i = ratio i_min := by linarith
      dsimp [ratio] at hi_eq
      have hwi : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
      exact (div_eq_iff (ne_of_gt hwi)).mp hi_eq
  have hne_idx : i_min ≠ i_max := fun h => by rw [h] at hlt_ratio; exact lt_irrefl _ hlt_ratio
  let a : Fin k := if i_min < i_max then i_min else i_max
  let b : Fin k := if i_min < i_max then i_max else i_min
  have hab_lt : a < b := by
    dsimp [a, b]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne_idx.symm
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  have hwa_lt_wb : w a < w b := hmono hab_lt
  let Δw : ℤ := (w b : ℤ) - (w a : ℤ)
  let Δq : ℤ := q b - q a
  have hΔw_pos : (0 : ℝ) < (Δw : ℝ) := by
    dsimp [Δw]
    push_cast
    exact sub_pos.mpr (Nat.cast_lt.mpr hwa_lt_wb)
  have hdet_ne : ∀ i : Fin k, q i * Δw - (w i : ℤ) * Δq ≠ 0 := by
    intro i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
    have hwa_pos : (0 : ℝ) < (w a : ℝ) := Nat.cast_pos.mpr (hw a)
    have hwb_pos : (0 : ℝ) < (w b : ℝ) := Nat.cast_pos.mpr (hw b)
    have hreal_ne : (q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ) ≠ 0 := by
      by_cases hcond : i_min < i_max
      · have ha_eq : a = i_min := if_pos hcond
        have hb_eq : b = i_max := if_pos hcond
        have hi_le : ratio i ≤ ratio b := by rw [hb_eq]; exact hmax i (Finset.mem_univ _)
        have ha_lt_b : ratio a < ratio b := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_le ha_lt_b
        rw [div_lt_div_iff₀ hwa_pos hwb_pos] at ha_lt_b
        rw [div_le_div_iff₀ hwi_pos hwb_pos] at hi_le
        have h1 : (q i : ℝ) * (w b : ℝ) ≤ (q b : ℝ) * (w i : ℝ) := hi_le
        have h2 : (q a : ℝ) * (w b : ℝ) < (q b : ℝ) * (w a : ℝ) := ha_lt_b
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) < 0 := by
          calc
            ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ)
              = ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by ring
            _ < 0 := by
              have hterm1 : ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              have hterm2 : (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) < 0 :=
                mul_neg_of_pos_of_neg hwi_pos (by linarith)
              linarith
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
      · have ha_eq : a = i_max := if_neg hcond
        have hb_eq : b = i_min := if_neg hcond
        have hi_ge : ratio b ≤ ratio i := by rw [hb_eq]; exact hmin i (Finset.mem_univ _)
        have hb_lt_a : ratio b < ratio a := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_ge hb_lt_a
        rw [div_lt_div_iff₀ hwb_pos hwa_pos] at hb_lt_a
        rw [div_le_div_iff₀ hwb_pos hwi_pos] at hi_ge
        have h1 : (q b : ℝ) * (w i : ℝ) ≤ (q i : ℝ) * (w b : ℝ) := hi_ge
        have h2 : (q b : ℝ) * (w a : ℝ) < (q a : ℝ) * (w b : ℝ) := hb_lt_a
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : 0 < ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by
          calc
            0 < ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by
              have hterm1 : 0 ≤ ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) :=
                mul_nonneg (by linarith) (by linarith)
              have hterm2 : 0 < (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) :=
                mul_pos hwi_pos (by linarith)
              linarith
            _ = ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by ring
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
    intro hzero
    apply hreal_ne
    exact_mod_cast hzero
  have hdet_ab : q a * Δw - (w a : ℤ) * Δq = q b * Δw - (w b : ℤ) * Δq := by
    dsimp [Δw, Δq]
    ring
  let D : Fin k → ℕ := fun i => (q i * Δw - (w i : ℤ) * Δq).natAbs
  let U : Finset ℕ := (Finset.univ.erase b).image D
  have ha_mem_erase : a ∈ Finset.univ.erase b :=
    Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩
  have hU_nonempty : U.Nonempty := ⟨D a, Finset.mem_image_of_mem D ha_mem_erase⟩
  let m : ℕ := U.card
  have hm_ge : 1 ≤ m := Finset.card_pos.mpr hU_nonempty
  have hm_lt : m < k := by
    calc
      m ≤ (Finset.univ.erase b).card := Finset.card_image_le
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      _ < k := by omega
  let emb := U.orderEmbOfFin rfl
  let u : Fin m → ℕ := fun j => emb j
  have hu_mono : StrictMono u := emb.strictMono
  have hu_pos : ∀ j : Fin m, 0 < u j := by
    intro j
    have hj_mem : u j ∈ U := Finset.orderEmbOfFin_mem U rfl j
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hj_mem
    rw [← hi_eq]
    exact Int.natAbs_pos.mpr (hdet_ne i)
  refine ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, ?_⟩
  intro i
  have hDi_mem : D i ∈ U := by
    by_cases hib : i = b
    · subst hib
      have hDa_eq : D b = D a := by
        dsimp [D]
        rw [hdet_ab]
      rw [hDa_eq]
      exact Finset.mem_image_of_mem D ha_mem_erase
    · exact Finset.mem_image_of_mem D (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩)
  have hDi_range : D i ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hDi_mem
  obtain ⟨j, hj⟩ := hDi_range
  refine ⟨j, ?_⟩
  have hcast : ((D i : ℕ) : ℤ) = |q i * Δw - (w i : ℤ) * Δq| := Int.natCast_natAbs _
  rw [← hcast, ← hj]

theorem mss_gcd_sum_reduction_gen (k ℓ : ℕ) (δ₁ δ : ℝ) (hk : 3 ≤ k)
    (hℓ : 2 ≤ ℓ)
    (hgap : δ + 1 / (2 * (ℓ : ℝ)) ≤ δ₁)
    (w : Fin k → ℕ) (hw : ∀ i : Fin k, 0 < w i) (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hsum : ℓ ^ (k - 1) < ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ₁) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ := by
  obtain ⟨q, β, hnot_prop, hshort⟩ := exists_short_nonproportional_vec_gen hk (by omega) hw hgcd hsum
  obtain ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, hu_cover⟩ :=
    exists_merged_speeds hk hw hmono hnot_prop
  obtain ⟨τ, hτ_nonneg, hτ⟩ := h_smaller m hm_ge hm_lt u hu_pos hu_mono
  let s : ℝ := τ * (Δw : ℝ)
  let t₀ : ℝ := -τ * (Δq : ℝ)
  let sqReal : Fin k → ℝ := fun i => s * (q i : ℝ) + t₀ * (w i : ℝ)
  have hdist_sq : ∀ i : Fin k,
      dist ((sqReal i : ℝ) : UnitAddCircle) 0 ≥ δ₁ := by
    intro i
    obtain ⟨j, hj⟩ := hu_cover i
    have hj_real : |(q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)| = (u j : ℝ) := by
      exact_mod_cast hj
    have hexpr : sqReal i = τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)) := by
      dsimp [sqReal, s, t₀]
      ring
    have habs_tau : |τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ))| = τ * (u j : ℝ) := by
      rw [abs_mul, abs_of_nonneg hτ_nonneg, hj_real]
    rw [hexpr, ← unitAddCircle_dist_abs_single, habs_tau]
    exact hτ j
  let z_s : ℤ := ⌊s + 1 / 2⌋
  let θ : ℝ := (z_s : ℝ) - s
  have hθ_abs : |θ| ≤ 1 / 2 := by
    dsimp [θ, z_s]
    rw [abs_le]
    have h1 := Int.sub_one_lt_floor (s + 1 / 2)
    have h2 := Int.floor_le (s + 1 / 2)
    constructor <;> linarith
  let t₁ : ℝ := t₀ + θ * β
  let t : ℝ := |t₁|
  refine ⟨t, abs_nonneg t₁, ?_⟩
  intro i
  have ht_abs : dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 =
      dist ((t₁ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := by
    dsimp [t]
    have hw_abs : |(w i : ℝ)| = (w i : ℝ) := abs_of_pos (Nat.cast_pos.mpr (hw i))
    have hmul : |t₁| * (w i : ℝ) = |t₁ * (w i : ℝ)| := by rw [abs_mul, hw_abs]
    rw [hmul, unitAddCircle_dist_abs_single]
  rw [ht_abs]
  let yReal : ℝ := t₁ * (w i : ℝ)
  let errReal : ℝ := -θ * ((q i : ℝ) + β * (w i : ℝ))
  let X : UnitAddCircle := (sqReal i : UnitAddCircle)
  let Y : UnitAddCircle := (yReal : UnitAddCircle)
  have hdiff_eq : X - Y = (errReal : UnitAddCircle) := by
    change (sqReal i : UnitAddCircle) - (yReal : UnitAddCircle) = (errReal : UnitAddCircle)
    rw [← QuotientAddGroup.mk_sub]
    have hring : sqReal i - yReal = (((z_s * q i : ℤ) : ℝ)) + errReal := by
      dsimp [sqReal, yReal, errReal, t₁, θ]
      push_cast
      ring
    rw [hring, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, zero_add]
  have herr_le : |errReal| ≤ 1 / (2 * (ℓ : ℝ)) := by
    dsimp [errReal]
    calc
      |-θ * ((q i : ℝ) + β * (w i : ℝ))| = |θ| * |(q i : ℝ) + β * (w i : ℝ)| := by
        rw [abs_mul, abs_neg]
      _ ≤ (1 / 2) * (1 / (ℓ : ℝ)) := mul_le_mul hθ_abs (hshort i) (abs_nonneg _) (by norm_num)
      _ = 1 / (2 * (ℓ : ℝ)) := by ring
  have herr_lt_half : |errReal| < 1 / 2 := by
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hfrac_lt : 1 / (2 * (ℓ : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt herr_le hfrac_lt
  have hdist_XY : dist X Y ≤ 1 / (2 * (ℓ : ℝ)) := by
    rw [dist_eq_norm, hdiff_eq, ← dist_zero_right, unitAddCircle_dist_eq_abs_of_lt_half herr_lt_half]
    exact herr_le
  have htri : dist X 0 ≤ dist X Y + dist Y 0 := dist_triangle X Y 0
  have hX0 : δ₁ ≤ dist X 0 := hdist_sq i
  linarith

theorem amgm_nat (m : ℕ) (hm : 0 < m) (w : Fin m → ℕ) :
    m ^ m * ∏ i : Fin m, w i ≤ (∑ i : Fin m, w i) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_wt : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (ne_of_gt hm_pos)
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ : Fin m => (1 / (m : ℝ))) (fun i => (w i : ℝ))
    (fun _ _ => by positivity) hsum_wt (fun i _ => Nat.cast_nonneg (w i))
  have hl : (∏ i : Fin m, (w i : ℝ) ^ (1 / (m : ℝ))) ^ m = ∏ i : Fin m, (w i : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (w i))]
    have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hm_pos)
    rw [this, Real.rpow_one]
  have hr : ∑ i : Fin m, (1 / (m : ℝ)) * (w i : ℝ) = (∑ i : Fin m, (w i : ℝ)) / (m : ℝ) := by
    rw [← Finset.mul_sum]; ring
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) h m
  rw [hl, hr, div_pow, le_div_iff₀ (pow_pos hm_pos m)] at hpow
  have h' : (m : ℝ) ^ m * ∏ i : Fin m, (w i : ℝ) ≤ (∑ i : Fin m, (w i : ℝ)) ^ m := by linarith
  exact_mod_cast h'

theorem sum_le_gcd_sum_gen {m : ℕ} (w : Fin m → ℕ) :
    ∑ i : Fin m, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i : Fin m, w i =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).image (fun i : Fin m => ({i} : Finset (Fin m))), S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _; exact Nat.zero_le _

/-- Every `m` distinct positive speeds have a time with separation `δ`. -/
def LR (m : ℕ) (δ : ℝ) : Prop :=
  ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → StrictMono u →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ

theorem LR.mono {m : ℕ} {δ δ' : ℝ} (h : LR m δ) (hd : δ' ≤ δ) : LR m δ' := fun u h1 h2 => by
  obtain ⟨t, h3, h4⟩ := h u h1 h2
  exact ⟨t, h3, fun i => hd.trans (h4 i)⟩

/-- `p` divides one of the `K` speeds, or a time with denominator `N` has separation `n / d`. -/
def POK (K n d p : ℕ) : Prop :=
  ∀ y : Fin K → ℕ, (∀ i, ¬ p ∣ y i) → (∃ i, ¬ 2 ∣ y i) →
    ∃ N s, 0 < N ∧ ∀ i, n * N ≤ d * (s * y i % N) ∧ d * (s * y i % N) ≤ (d - n) * N

theorem dist_of_mod {N s y n d : ℕ} (hN : 0 < N) (hd : 0 < d) (hnd : n ≤ d)
    (h1 : n * N ≤ d * (s * y % N)) (h2 : d * (s * y % N) ≤ (d - n) * N) :
    dist ((((s : ℝ) / N * (y : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ (n : ℝ) / d := by
  have h := Nat.div_add_mod (s * y) N
  generalize s * y / N = q at h
  generalize s * y % N = r at h h1 h2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (N : ℝ) * q + r = s * y := by exact_mod_cast h
  have h1' : (n : ℝ) * N ≤ d * r := by exact_mod_cast h1
  have h2' : (d : ℝ) * r ≤ (d - n) * N := by
    have : ((d - n : ℕ) : ℝ) = (d : ℝ) - n := by rw [Nat.cast_sub hnd]
    rw [← this]; exact_mod_cast h2
  have e : (s : ℝ) / N * y = ((q : ℤ) : ℝ) + r / N := by
    rw [Int.cast_natCast]; field_simp; linarith
  have a1 : (n : ℝ) / d ≤ r / N := by rw [div_le_div_iff₀ hd' hN']; linarith
  have a2 : (r : ℝ) / N ≤ 1 - n / d := by
    rw [show (1 : ℝ) - n / d = (d - n) / d by field_simp, div_le_div_iff₀ hN' hd']; linarith
  refine unitAddCircle_dist_ge_of_Icc _ _ (q : ℤ) ?_ ?_
  · rw [e]; linarith
  · rw [e]; linarith

theorem list_prod_dvd {X : ℕ} : ∀ l : List ℕ, l.Pairwise Nat.Coprime → (∀ q ∈ l, q ∣ X) → l.prod ∣ X
  | [], _, _ => by simp
  | a :: l, h, hd => by
    rw [List.prod_cons]
    have h' := List.pairwise_cons.mp h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_list_prod_right_iff.mpr h'.1)
      (hd a (by simp)) (list_prod_dvd l h'.2 fun q hq => hd q (List.mem_cons_of_mem _ hq))

/-- One step of the ladder: zonotope merge, prime sieves, product bound. -/
theorem step {K n d ℓ : ℕ} {δ₁ : ℝ} (hK : 3 ≤ K) (hn : 0 < n) (hnd : n ≤ d) (hℓ : 2 ≤ ℓ)
    (hgap : (n : ℝ) / d + 1 / (2 * (ℓ : ℝ)) ≤ δ₁)
    (hprev : ∀ m, 1 ≤ m → m < K → LR m δ₁) (Q Ps : List ℕ)
    (hQ : ∀ q ∈ Q, 2 ≤ q ∧ n * q ≤ d) (hP : ∀ p ∈ Ps, POK K n d p)
    (hco : (Q ++ Ps).Pairwise Nat.Coprime)
    (hbig : (ℓ ^ (K - 1)) ^ K < K ^ K * (Q ++ Ps).prod) : LR K ((n : ℝ) / d) := by
  intro u hu hmono
  have hd : 0 < d := by omega
  refine lrc_nat_gcd_reduction_gen K _ (by omega) u hu hmono ?_
  intro w hw hwm hg
  rcases Nat.lt_or_ge (ℓ ^ (K - 1)) (∑ S ∈ (Finset.univ : Finset (Fin K)).powerset.erase ∅, S.gcd w) with hs | hs
  · exact mss_gcd_sum_reduction_gen K ℓ δ₁ _ hK hℓ hgap w hw hwm hg hs hprev
  by_contra hno
  have key : ∀ N s, 0 < N → ¬ ∀ i, n * N ≤ d * (s * w i % N) ∧ d * (s * w i % N) ≤ (d - n) * N := by
    intro N s hN h
    exact hno ⟨(s : ℝ) / N, by positivity, fun i => dist_of_mod hN hd hnd (h i).1 (h i).2⟩
  have hodd : ∃ i, ¬ 2 ∣ w i := by
    by_contra h
    push Not at h
    have : 2 ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => h i
    rw [hg] at this; omega
  have hdiv : ∀ q ∈ Q ++ Ps, q ∣ ∏ i, w i := by
    intro q hq
    suffices h : ∃ i, q ∣ w i by
      obtain ⟨i, hi⟩ := h
      exact hi.trans (Finset.dvd_prod_of_mem w (Finset.mem_univ i))
    by_contra h
    push Not at h
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h2, h3⟩ := hQ q hq
      refine key q 1 (by omega) fun i => ?_
      rw [Nat.one_mul]
      have h4 : w i % q ≠ 0 := fun h0 => h i (Nat.dvd_of_mod_eq_zero h0)
      have h5 := Nat.mod_lt (w i) (show 0 < q by omega)
      constructor
      · exact h3.trans (Nat.le_mul_of_pos_right d (by omega))
      · obtain ⟨c, rfl⟩ : ∃ c, d = n + c := ⟨d - n, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have h6 : w i % (q' + 1) ≤ q' := by omega
        have h7 : (n + c) * (w i % (q' + 1)) ≤ (n + c) * q' := Nat.mul_le_mul_left _ h6
        rw [Nat.add_sub_cancel_left]
        nlinarith
    · obtain ⟨N, s, hN, hs⟩ := hP q hq w h hodd
      exact key N s hN hs
  have h1 := Nat.le_of_dvd (Finset.prod_pos fun i _ => hw i) (list_prod_dvd _ hco hdiv)
  have h2 := amgm_nat K (by omega) w
  have h3 : (∑ i, w i) ^ K ≤ (ℓ ^ (K - 1)) ^ K := Nat.pow_le_pow_left ((sum_le_gcd_sum_gen w).trans hs) K
  have h4 := Nat.mul_le_mul_left (K ^ K) h1
  omega

theorem LR_one : LR 1 (1 / 3) := fun u hu _ => by
  obtain ⟨t, h1, h2⟩ := lrc_pos_one (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu i))
  exact ⟨t, h1, fun i => le_trans (by norm_num) (h2 i)⟩

theorem LR_two : LR 2 (1 / 3) := fun u hu hm => by
  obtain ⟨t, h1, h2⟩ := lrc_pos_two (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu i))
    (fun i j hij => Nat.cast_lt.mpr (hm hij))
  exact ⟨t, h1, fun i => le_trans (by norm_num) (h2 i)⟩

/-! ### The cover search

Index `i` stands for the residues `±g^i` mod `p = 2h + 1`. Speed `i` is bad at time `j` iff `β ((i + h - j) % h)`, so every row is a
cyclic shift of one word, and one product of packed words holds all kill counts. The big words are passed on unevaluated: the kernel
caches their values, and hashes a literal only by its low 64 bits. The order of the differences (ratio symmetry) is due to @huurou. -/

def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ x)

/-- `m` mod `N` is closer than `n / d` to a multiple of `N` -/
def bd (n d N m : Nat) : Bool :=
  Bool.not (Bool.and (Nat.ble (Nat.mul n N) (Nat.mul d m)) (Nat.ble (Nat.mul d m) (Nat.mul (Nat.sub d n) N)))

/-- times mod `p` -/
def bA (n d p g k : Nat) : Bool := bd n d p (Nat.mod (Nat.pow g k) p)

/-- odd times mod `2p`, for a speed of parity `e` -/
def bB (n d p g : Nat) (e : Bool) (k : Nat) : Bool :=
  (fun m => bd n d (Nat.mul 2 p) (Bool.rec (motive := fun _ => Nat) (Nat.add m p) m (Nat.beq (Nat.mod m 2) (Bool.toNat e))))
    (Nat.mod (Nat.pow g k) p)

/-- packed set, built by a loop -/
def mkE (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.mul (Bool.toNat (f k)) (Nat.pow 256 k))) n

/-- two periods of a row -/
def per (h : Nat) (f : Nat → Bool) : Nat := mkE (Nat.mul 2 h) fun k => f (Nat.mod k h)

/-- two periods of the reflected complement -/
def per' (h : Nat) (f : Nat → Bool) : Nat :=
  mkE (Nat.mul 2 h) fun k => Bool.not (f (Nat.mod (Nat.sub h (Nat.mod k h)) h))

/-- the search: `r` elements of `A` are still to be chosen, `U` holds the open times -/
def srch (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 : Nat) (r : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun U _ acc => Nat.rec (motive := fun _ => Bool) (leaf acc) (fun _ _ => true) U)
    (fun r ih U A acc =>
      (fun H => Nat.rec (motive := fun _ => Bool)
        (Nat.ble 1 U)
        (fun _ _ => (fun (ih : Nat → Nat → List Nat → Bool) (U A H : Nat) (acc : List Nat) =>
          Nat.rec (motive := fun _ => Bool) false (fun _ _ =>
            (fun b => (fun c =>
              Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
                (fun _ _ _ _ c => Nat.beq c 0)
                (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
                  (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
                      (lp ih acc U (Nat.sub A b) (Nat.sub c b))
                      (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
                        (List.cons b acc))) (Nat.gcd c P)) c)
                (Nat.mod c 255) ih acc U A c)
              (Bool.rec (motive := fun _ => Nat) (Nat.land A (Nat.shiftRight (Nat.mul B2 b) s)) H (Nat.beq b P)))
            (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
              (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
                (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P))
              (Nat.div (Nat.sub (Nat.mod H 255) 5) 2) U (Nat.shiftRight (Nat.mul A R) s) 1)) U) ih U A H acc)
        H)
      (Nat.land A (Nat.shiftRight (Nat.add (Nat.mul U B2)
        (Nat.mul (Nat.sub 128 (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) O)) s7))) r

/-- times that are good for all listed speeds, whatever their parity -/
def suf (F E0 E1 s : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) F
    (fun b _ ih => Nat.land (Nat.land ih (Nat.shiftRight (Nat.mul E0 b) s)) (Nat.shiftRight (Nat.mul E1 b) s)) l

/-- for every choice of parities some time of `T` is good -/
def lft (F E0 E1 s : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun T => Nat.ble 1 T)
    (fun b l ih T => Nat.rec (motive := fun _ => Bool)
      (Bool.and (ih (Nat.land T (Nat.shiftRight (Nat.mul E0 b) s))) (ih (Nat.land T (Nat.shiftRight (Nat.mul E1 b) s))))
      (fun _ _ => true) (Nat.land T (suf F E0 E1 s (List.cons b l)))) l

/-- the same for parities that are not all even -/
def lfo (F E0 E1 s : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun b l ih T => Bool.and (lft F E0 E1 s l (Nat.land T (Nat.shiftRight (Nat.mul E1 b) s)))
      (ih (Nat.land T (Nat.shiftRight (Nat.mul E0 b) s)))) l

/-- remove the difference `d` -/
def rm (C j : Nat) : Nat := Nat.xor C (Nat.land C (Nat.pow 256 j))
def nxt (h C d : Nat) : Nat := rm (rm (rm (rm C d) (Nat.add h d)) (Nat.sub h d)) (Nat.sub (Nat.mul 2 h) d)

/-- all covers that contain `0` and `d` and use only the differences left in `C` -/
def cls (leaf : List Nat → Bool) (B2 G R P F s h K C d : Nat) : Bool :=
  srch leaf B2 G C R P (Nat.mul F P) F s (Nat.add s 7) K
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) s)) (Nat.shiftRight (Nat.mul G (Nat.pow 256 d)) s))
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) s)) (Nat.shiftRight (Nat.mul C (Nat.pow 256 d)) s))
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

def walk (leaf : List Nat → Bool) (B2 G R P F s h K : Nat) (ds : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun d _ ih C => Bool.rec (motive := fun _ => Bool) false (ih (nxt h C d)) (cls leaf B2 G R P F s h K C d)) ds

/-- the classes of the differences number `a, ..., a + m - 1` of `ds`, for `K + 2` speeds -/
def chk (n d p g h K : Nat) (ds : List Nat) (a m : Nat) : Bool :=
  fc (Nat.pow 256 h) fun P => fc (mkE h fun _ => true) fun F => fc (per h (bA n d p g)) fun B2 =>
  fc (per' h (bA n d p g)) fun G => fc (per h fun k => Bool.not (Nat.beq k 0)) fun C =>
  walk (fun l => lfo F (per' h (bB n d p g false)) (per' h (bB n d p g true)) (Nat.mul 8 h) l F)
    B2 G (Nat.sub (Nat.mul F (Nat.succ P)) G) P F (Nat.mul 8 h) h K ((ds.drop a).take m) ((ds.take a).foldl (nxt h) C)

/-- `p = 2h + 1`, the powers of `g` reach all residues up to sign, and the bad set is neither large nor everything -/
def gok (n d p g h : Nat) : Bool :=
  Nat.beq p (Nat.add (Nat.mul 2 h) 1) && Nat.beq (Nat.mod (Nat.pow g h) p) (Nat.sub p 1) && Nat.blt h 255 &&
  Nat.beq (Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 ((fun m => Nat.min m (Nat.sub p m)) (Nat.mod (Nat.pow g k) p)))) h)
    (Nat.sub (Nat.pow 2 (Nat.add h 1)) 2) &&
  Nat.ble (Nat.mod (mkE h (bA n d p g)) 255) 127 && Bool.not (Nat.beq (Nat.mod (mkE h (bA n d p g)) 255) h)

/-! #### Soundness -/

theorem fc_eq {α : Type} (x : Nat) (f : Nat → α) : fc x f = f x := rfl

theorem mkE_eq (n : Nat) (f : Nat → Bool) : mkE n f = enc n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (· + (f n).toNat * 256 ^ n) ih).trans (pk_succ n _).symm

theorem per_eq (h : ℕ) (f : ℕ → Bool) : per h f = enc (2 * h) fun k => f (k % h) := mkE_eq _ _

theorem per'_eq (h : ℕ) (f : ℕ → Bool) : per' h f = enc (2 * h) fun k => !f ((h - k % h) % h) := mkE_eq _ _

theorem nr0 {α : Type} (a b : α) (x : ℕ) :
    (Nat.rec (motive := fun _ => α) a (fun _ _ => b) x : α) = if x = 0 then a else b := by cases x <;> rfl

theorem br {α : Type} (a b : α) (x : Bool) :
    (Bool.rec (motive := fun _ => α) a b x : α) = if x = true then b else a := by cases x <;> rfl

theorem beq0 (x : Nat) : Nat.beq x 0 = decide (x = 0) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- How many elements `j` of `U` satisfy `β ((i + n - j) % n)`. -/
def killCount (n : ℕ) (β : ℕ → Bool) (U : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => U j = true ∧ β ((i + n - j) % n) = true).card

theorem testBit_seven {z : ℕ} (hz : z < 256) : z.testBit 7 = decide (128 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; norm_num; omega

/-- a shifted copy of the bad set is no larger than the bad set -/
theorem conv_le {n : ℕ} (β U : ℕ → Bool) (k : ℕ) :
    ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card ≤
      ((Finset.range n).filter fun j => β j = true).card := by
  refine Finset.card_le_card_of_injOn (fun j => (k - j) % n) ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hn : 0 < n := by have := Finset.mem_range.mp hj'.1; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), hj'.2.2.2⟩)
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have a1 := Finset.mem_range.mp ha'.1
    have b1 := Finset.mem_range.mp hb'.1
    have a2 := ha'.2.2.1
    have b2 := hb'.2.2.1
    have h : (k - a) % n = (k - b) % n := hab
    have h1 := Nat.div_add_mod (k - a) n
    have h2 := Nat.div_add_mod (k - b) n
    rw [h] at h1
    generalize (k - b) % n = r at h1 h2
    generalize (k - a) / n = q1 at h1
    generalize (k - b) / n = q2 at h2
    rcases Nat.lt_trichotomy q1 q2 with hq | hq | hq
    · have : n * (q1 + 1) ≤ n * q2 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega
    · subst hq; omega
    · have : n * (q2 + 1) ≤ n * q1 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega

/-- One multiplication and one addition compare all kill counts with `c`. -/
theorem cand_bit {n : ℕ} (β U : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (c : ℕ) {i : ℕ} (hi : i < n) :
    ((enc n U * enc (2 * n) (fun k => β (k % n)) +
      (128 - c) * (enc n (fun _ => true) * 256 ^ n)) >>> (8 * n + 7)).testBit (8 * i) =
      decide (c ≤ killCount n β U i) := by
  obtain ⟨q, hq⟩ := enc_mul n (2 * n) U (fun k => β (k % n)) (by omega)
  set t : ℕ → ℕ := fun k => ((Finset.range n).filter
    fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card with ht
  have ht_le : ∀ k, t k ≤ 127 := fun k => (conv_le β U k).trans hβ
  have e1 : (128 - c) * (enc n (fun _ => true) * 256 ^ n) =
      pk (2 * n) (fun k => if n ≤ k then 128 - c else 0) := by
    have h0 : ∑ k ∈ Finset.range n, (if n ≤ k then 128 - c else 0) * 256 ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [if_neg (by omega), Nat.zero_mul]
    unfold enc pk
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, h0, Nat.zero_add,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [if_pos (by omega), pow_add, Bool.toNat_true]; ring
  have e2 : t (i + n) = killCount n β U i := by
    simp only [ht, killCount]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    have := Finset.mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by omega, h.2⟩
  rw [hq, e1, Nat.add_right_comm, pk_add, Nat.testBit_shiftRight,
    show 8 * n + 7 + 8 * i = 8 * (i + n) + 7 by omega,
    pk_testBit _ q (by omega) (by omega)]
  · rw [if_pos (by omega)]
    change (t (i + n) + (128 - c)).testBit 7 = _
    have := ht_le (i + n)
    rw [testBit_seven (by omega), e2]
    rw [e2] at this
    congr 1
    apply propext
    omega
  · intro k _
    have := ht_le k
    change t k + (if n ≤ k then 128 - c else 0) < 256
    split <;> omega

/-- `M` lies in the set `V` of indices below `n` -/
def Sub (n : ℕ) (M : List ℕ) (V : ℕ → Bool) : Prop := ∀ y ∈ M, y < n ∧ V y = true

theorem flip_mod {n i j : ℕ} (hi : i < n) (hj : j < n) : (n - (j + n - i) % n) % n = (i + n - j) % n := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [Nat.mod_eq_of_lt (show j + n - i < n by omega), show n - (j + n - i) = i - j by omega,
      show i + n - j = (i - j) + n by omega, Nat.add_mod_right]
  · rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - i < n by omega),
      show n - (j - i) = i + n - j by omega]

/-- one row of a reflected complement -/
theorem row' {n : ℕ} (β U : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n U &&& ((per' n β * 256 ^ x) >>> (8 * n)) = enc n fun j => U j && !β ((x + n - j) % n) := by
  rw [enc_and, per'_eq]
  refine enc_congr fun j hj => ?_
  rw [shift_bit (fun k => !β ((n - k) % n)) hx hj, flip_mod hx hj]

theorem row {n : ℕ} (ν V : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n V &&& ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ x) >>> (8 * n)) =
      enc n fun j => V j && ν ((j + n - x) % n) := by
  rw [enc_and]
  exact enc_congr fun j hj => by rw [shift_bit ν hx hj]

/-- the loop over the candidates, with the child as a function -/
def loopF (P : ℕ) (child : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => Nat.beq c 0
  | f + 1, A, c => if c = 0 then true else
      if child (Nat.gcd c P) A = true then loopF P child f (A - Nat.gcd c P) (c - Nat.gcd c P) else false

theorem loopF_eq (G C P s : ℕ) (ih : ℕ → ℕ → List ℕ → Bool) (acc : List ℕ) (U : ℕ) (f : ℕ) : ∀ A c,
    (Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
      (fun _ _ _ _ c => Nat.beq c 0)
      (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
        (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
            (lp ih acc U (Nat.sub A b) (Nat.sub c b))
            (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
              (List.cons b acc))) (Nat.gcd c P)) c) f ih acc U A c : Bool) =
      loopF P (fun b A => ih (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc)) f A c := by
  induction f with
  | zero => intro A c; rfl
  | succ f IH =>
    intro A c
    rw [loopF, ← IH, ← br, ← nr0]; rfl

theorem loop_spec {n : ℕ} (child : Nat → Nat → Bool) (M : List ℕ) (fuel : ℕ) :
    ∀ C V : ℕ → Bool, (∀ i < n, C i = true → V i = true) → Sub n M V →
      loopF (256 ^ n) child fuel (enc n V) (enc n C) = true →
      (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ ∀ y ∈ M, C y = false := by
  induction fuel with
  | zero =>
    intro C V _ hM h
    right
    have h' : Nat.beq (enc n C) 0 = true := h
    rw [Nat.beq_eq, enc_eq_zero] at h'
    exact fun y hy => h' y (hM y hy).1
  | succ f ih =>
    intro C V hCV hM h
    by_cases h0 : enc n C = 0
    · right
      rw [enc_eq_zero] at h0
      exact fun y hy => h0 y (hM y hy).1
    · obtain ⟨b, hb, hCb, _, hg⟩ := enc_low h0
      rw [loopF, if_neg h0, hg] at h
      split at h
      · rename_i hc
        by_cases hbM : b ∈ M
        · exact Or.inl ⟨b, hbM, V, hc, hM⟩
        · rw [enc_sub_single hb hCb, enc_sub_single hb (hCV b hb hCb)] at h
          have hne : ∀ y ∈ M, y ≠ b := fun y hy e => hbM (e ▸ hy)
          rcases ih _ _ (fun i hi hC => by
              simp only [Bool.and_eq_true] at hC ⊢; exact ⟨hCV i hi hC.1, hC.2⟩)
            (fun y hy => ⟨(hM y hy).1, by simp [(hM y hy).2, hne y hy]⟩) h with h3 | h3
          · exact Or.inl h3
          · right
            intro y hy
            have := h3 y hy
            simpa [hne y hy] using this
      · exact absurd h (by decide)

def pickF (P O1 U T : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => P
  | f + 1, m => if Nat.beq (Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P) P = true then pickF P O1 U T f (m + 2)
      else Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P

theorem pickF_eq (P O1 U T f : ℕ) : ∀ m,
    (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
      (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
        (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P)) f U T m : ℕ) =
      pickF P O1 U T f m := by
  induction f with
  | zero => intro m; rfl
  | succ f IH =>
    intro m
    rw [pickF, ← IH, ← br]; rfl

theorem pick_spec {n : ℕ} (O1 T : ℕ) (U : ℕ → Bool) (fuel : ℕ) : ∀ m,
    pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ n ∨
      ∃ b < n, U b = true ∧ pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ b := by
  induction fuel with
  | zero => intro m; exact Or.inl rfl
  | succ f ih =>
    intro m
    rw [pickF]
    split
    · exact ih _
    · rename_i hne
      rw [Nat.beq_eq] at hne
      rw [enc_and, enc_xor] at hne ⊢
      have h0 : enc n (fun i => U i ^^ (U i && ((T + (127 - m) * O1) >>> 7).testBit (8 * i))) ≠ 0 := by
        intro h0; rw [h0, Nat.gcd_zero_left] at hne; exact hne rfl
      obtain ⟨b, hb, hSb, _, hg⟩ := enc_low h0
      refine Or.inr ⟨b, hb, ?_, hg⟩
      cases hU : U b
      · rw [hU] at hSb; exact absurd hSb (by simp)
      · rfl

/-- some member of `M` kills at least the average number of open times -/
theorem heavy {n : ℕ} (β U : ℕ → Bool) (M : List ℕ)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ((Finset.range n).filter fun j => U j = true).card ≤ (M.map (killCount n β U)).sum := by
  induction M generalizing U with
  | nil =>
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [Finset.filter_eq_empty_iff]
      intro j hj hU
      obtain ⟨x, hx, _⟩ := hcov j (Finset.mem_range.mp hj) hU
      exact absurd hx (List.not_mem_nil)
  | cons a M ih =>
    let U' : ℕ → Bool := fun j => U j && !β ((a + n - j) % n)
    have h1 := ih U' (by
      intro j hj hU
      simp only [U', Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj hU.1
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩)
    have h2 : (M.map (killCount n β U')).sum ≤ (M.map (killCount n β U)).sum := by
      refine List.sum_le_sum fun x _ => Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, U', Bool.and_eq_true] at hj ⊢
      exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
    have h3 : ((Finset.range n).filter fun j => U j = true).card ≤
        killCount n β U a + ((Finset.range n).filter fun j => U' j = true).card := by
      unfold killCount
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_filter, U', Bool.and_eq_true, Bool.not_eq_true'] at hj ⊢
      cases hb : β ((a + n - j) % n)
      · exact Or.inr ⟨hj.1, hj.2, rfl⟩
      · exact Or.inl ⟨hj.1, hj.2, rfl⟩
    rw [List.map_cons, List.sum_cons]
    omega

theorem heavy_ex {n : ℕ} (β U : ℕ → Bool) (M : List ℕ) (r : ℕ) (hr : M.length ≤ r + 1)
    (hU : 0 < ((Finset.range n).filter fun j => U j = true).card)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ∃ x ∈ M, (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) ≤ killCount n β U x := by
  by_contra hc
  have h1 := heavy β U M hcov
  set N := ((Finset.range n).filter fun j => U j = true).card with hN
  set c := (N + r) / (r + 1) with hcdef
  have hc1 : 1 ≤ c := (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, killCount n β U x ≤ c - 1) → (L.map (killCount n β U)).sum ≤ L.length * (c - 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have h3 := hL a (List.mem_cons_self ..)
      have h4 := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h3 := h2 M (fun x hx => by
    by_contra h
    exact hc ⟨x, hx, by omega⟩)
  have h4 : (r + 1) * c ≤ N + r := Nat.mul_div_le _ _
  have h5 : M.length * (c - 1) ≤ (r + 1) * (c - 1) := Nat.mul_le_mul_right _ hr
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [hc', Nat.add_sub_cancel] at h5 h3
  rw [hc', Nat.mul_add] at h4
  omega

/-- the search with named loops -/
theorem srch_succ (leaf : List ℕ → Bool) (B2 G C R P O O1 s s7 r U A : ℕ) (acc : List ℕ) :
    srch leaf B2 G C R P O O1 s s7 (r + 1) U A acc =
      if (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) = 0 then Nat.ble 1 U else
      if U = 0 then false else
        loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
          ((if Nat.beq (pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) P = true
            then (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) else
            A &&& ((B2 * pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) >>> s)) % 255)
          A
          (if Nat.beq (pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) P = true
            then (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) else
            A &&& ((B2 * pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) >>> s)) := by
  rw [← loopF_eq, ← br, ← pickF_eq, ← nr0, ← nr0]
  rfl

theorem srch_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r : ℕ) :
    ∀ (U V : ℕ → Bool) (A M : List ℕ), (∀ i ∈ A, i < n) →
      srch leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true →
      M.length ≤ r → Sub n M V → (∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) →
      (∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) →
      M.length = r ∧ ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  induction r with
  | zero =>
    intro U V A M hA h hM _ hcov _
    have hM0 : M = [] := List.length_eq_zero_iff.mp (by omega)
    subst hM0
    refine ⟨rfl, A, by rw [List.append_nil], ?_⟩
    have hU : enc n U = 0 := by
      rw [enc_eq_zero]
      intro j hj
      by_contra hU
      obtain ⟨x, hx, _⟩ := hcov j hj (by simpa using hU)
      exact absurd hx List.not_mem_nil
    have h' : (Nat.rec (motive := fun _ => Bool) (leaf (A.map fun i => 256 ^ i)) (fun _ _ => true) (enc n U) : Bool) = true := h
    rw [nr0, if_pos hU] at h'
    exact h'
  | succ r ih =>
    intro U V A M hA h hlen hMV hcov hν
    set B2 := enc (2 * n) fun k => β (k % n) with hB2
    set N2 := enc (2 * n) fun k => ν (k % n) with hN2
    set O1 := enc n (fun _ => true) with hO1
    have hcard : enc n U % 255 = ((Finset.range n).filter fun j => U j = true).card := enc_card hn U
    rw [srch_succ, hcard] at h
    set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hc
    set Cs : ℕ → Bool := fun i => V i && decide (c ≤ killCount n β U i) with hCs
    have hcand : enc n V &&& ((enc n U * B2 + (128 - c) * (O1 * 256 ^ n)) >>> (8 * n + 7)) = enc n Cs := by
      rw [enc_and]
      exact enc_congr fun i hi => by rw [cand_bit β U hβ c hi]
    rw [hcand] at h
    set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
      (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
    have hUpos : enc n U ≠ 0 := by
      intro h0
      rw [h0] at h
      split at h
      · exact absurd h (by decide)
      · rw [if_pos rfl] at h; exact absurd h (by decide)
    have hpos : 0 < ((Finset.range n).filter fun j => U j = true).card := by
      rw [Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact hUpos (enc_eq_zero.mpr fun j hj => by simpa using hne (Finset.mem_range.mpr hj))
    -- a successful child for some member of `M` is enough
    have fin : (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) →
        M.length = r + 1 ∧ ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
      rintro ⟨x, hx, V1, h1, h2⟩
      have hxn := (hMV x hx).1
      rw [hchild] at h1
      beta_reduce at h1
      rw [row' β U hxn, hN2, row ν V1 hxn] at h1
      have hl : (M.erase x).length + 1 = M.length := by
        rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
      obtain ⟨hlen', L, hL, hl'⟩ := ih _ _ (x :: A) (M.erase x)
        (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
        (by omega)
        (fun y hy => by
          have hy' := List.mem_of_mem_erase hy
          refine ⟨(h2 y hy').1, ?_⟩
          rw [(h2 y hy').2, hν x hx y hy]; rfl)
        (fun j hj hU => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
          obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
          refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
          rintro rfl
          rw [hU.2] at hb; exact absurd hb (by decide))
        (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
          rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
      refine ⟨by omega, L, hL.trans ?_, hl'⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
    obtain ⟨x0, hx0, hheavy⟩ := heavy_ex β U M r hlen hpos hcov
    have hx0C : Cs x0 = true := by
      simp only [hCs, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(hMV x0 hx0).2, hheavy⟩
    have hne : enc n Cs ≠ 0 := by
      intro h0
      rw [enc_eq_zero] at h0
      rw [h0 x0 (hMV x0 hx0).1] at hx0C; exact absurd hx0C (by decide)
    have hCV : ∀ i < n, Cs i = true → V i = true := by
      intro i _ hi; simp only [hCs, Bool.and_eq_true] at hi; exact hi.1
    rw [if_neg hne, if_neg hUpos] at h
    rcases pick_spec O1 ((enc n V * R2) >>> (8 * n)) U ((enc n Cs % 255 - 5) / 2) 1 with h3 | ⟨b, hbn, hUb, h3⟩
    · rw [h3, if_pos (Nat.beq_refl _)] at h
      rcases loop_spec child M _ _ V hCV hMV h with h4 | h4
      · exact fin h4
      · rw [h4 x0 hx0] at hx0C; exact absurd hx0C (by decide)
    · have hbP : (256 : ℕ) ^ b ≠ 256 ^ n := fun e => absurd (Nat.pow_right_injective (by norm_num : 2 ≤ 256) e) (by omega)
      rw [h3, if_neg (by rw [Nat.beq_eq]; exact hbP)] at h
      have e : enc n V &&& ((B2 * 256 ^ b) >>> (8 * n)) = enc n fun i => V i && β ((i + n - b) % n) := row β V hbn
      rw [e] at h
      rcases loop_spec child M _ _ V (fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1) hMV h with h4 | h4
      · exact fin h4
      · obtain ⟨y, hy, hby⟩ := hcov b hbn hUb
        have := h4 y hy
        rw [(hMV y hy).2, hby] at this; exact absurd this (by decide)

theorem enc_ne {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) : ∃ j < n, S j = true := by
  by_contra hc
  exact h (enc_eq_zero.mpr fun i hi => by
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩)

theorem suf_eq {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) =
      enc n fun j => l.all fun i => !b false ((i + n - j) % n) && !b true ((i + n - j) % n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) ((a :: l).map fun i => 256 ^ i) =
        (suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) &&&
          ((per' n (b false) * 256 ^ a) >>> (8 * n))) &&& ((per' n (b true) * 256 ^ a) >>> (8 * n)) := rfl
    have ha := hl a (by simp)
    rw [e, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), row' _ _ ha, row' _ _ ha]
    refine enc_congr fun j _ => ?_
    rw [List.all_cons]
    cases b false ((a + n - j) % n) <;> cases b true ((a + n - j) % n) <;> simp

theorem lft_spec {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ T : ℕ → Bool,
    lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) (enc n T) = true →
    ∀ e : ℕ → Bool, ∃ j < n, T j = true ∧ ∀ i ∈ l, b (e i) ((i + n - j) % n) = false := by
  induction l with
  | nil =>
    intro T h e
    have h' : Nat.ble 1 (enc n T) = true := h
    obtain ⟨j, hj, hT⟩ := enc_ne (n := n) (S := T) (by have := Nat.le_of_ble_eq_true h'; omega)
    exact ⟨j, hj, hT, by simp⟩
  | cons a l ih =>
    intro T h e
    have ha := hl a (by simp)
    have h' : (Nat.rec (motive := fun _ => Bool)
        (Bool.and (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b false) * 256 ^ a) >>> (8 * n))))
          (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b true) * 256 ^ a) >>> (8 * n)))))
        (fun _ _ => true) (enc n T &&& suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n)
          ((a :: l).map fun i => 256 ^ i)) : Bool) = true := h
    rw [nr0, suf_eq b (a :: l) hl, enc_and] at h'
    split at h'
    · rw [row' _ _ ha, row' _ _ ha] at h'
      obtain ⟨h0, h1⟩ := (Bool.and_eq_true_iff (x := lft _ _ _ _ _ _)).mp h'
      have key : ∀ q : Bool, e a = q →
          lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n fun j => T j && !b q ((a + n - j) % n)) = true →
          ∃ j < n, T j = true ∧ ∀ i ∈ a :: l, b (e i) ((i + n - j) % n) = false := by
        intro q hq hk
        obtain ⟨j, hj, hT, hi⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ hk e
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
        refine ⟨j, hj, hT.1, fun i hi' => ?_⟩
        rcases List.mem_cons.mp hi' with rfl | hi'
        · rw [hq]; exact hT.2
        · exact hi i hi'
      cases hq : e a
      · exact key false hq h0
      · exact key true hq h1
    · rename_i hne
      obtain ⟨j, hj, hS⟩ := enc_ne hne
      rw [enc_bit _ hj] at hS
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hS
      refine ⟨j, hj, hS.1, fun i hi => ?_⟩
      cases e i
      · exact (hS.2 i hi).1
      · exact (hS.2 i hi).2

theorem lfo_spec {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ T : ℕ → Bool,
    lfo (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) (enc n T) = true →
    ∀ e : ℕ → Bool, (∃ i ∈ l, e i = true) → ∃ j < n, T j = true ∧ ∀ i ∈ l, b (e i) ((i + n - j) % n) = false := by
  induction l with
  | nil => intro T _ e he; obtain ⟨i, hi, _⟩ := he; exact absurd hi List.not_mem_nil
  | cons a l ih =>
    intro T h e he
    have ha := hl a (by simp)
    have hl' : ∀ i ∈ l, i < n := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    have h' : Bool.and (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b true) * 256 ^ a) >>> (8 * n))))
          (lfo (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b false) * 256 ^ a) >>> (8 * n)))) = true := h
    rw [row' _ _ ha, row' _ _ ha] at h'
    obtain ⟨h1, h0⟩ := (Bool.and_eq_true_iff (x := lft _ _ _ _ _ _)).mp h'
    have fin : ∀ q : Bool, e a = q → (∃ j < n, (T j && !b q ((a + n - j) % n)) = true ∧
        ∀ i ∈ l, b (e i) ((i + n - j) % n) = false) →
        ∃ j < n, T j = true ∧ ∀ i ∈ a :: l, b (e i) ((i + n - j) % n) = false := by
      rintro q hq ⟨j, hj, hT, hi⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
      refine ⟨j, hj, hT.1, fun i hi' => ?_⟩
      rcases List.mem_cons.mp hi' with rfl | hi'
      · rw [hq]; exact hT.2
      · exact hi i hi'
    cases hq : e a
    · refine fin false hq (ih hl' _ h0 e ?_)
      obtain ⟨i, hi, hei⟩ := he
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hq] at hei; exact absurd hei (by decide)
      · exact ⟨i, hi, hei⟩
    · exact fin true hq (lft_spec b l hl' _ h1 e)

/-! ### Ratio classes -/

theorem rm_eq (m : ℕ) (S : ℕ → Bool) (j : ℕ) : rm (enc m S) j = enc m fun k => S k && !decide (k = j) := by
  change enc m S ^^^ (enc m S &&& 256 ^ j) = _
  rw [enc_and, enc_xor]
  refine enc_congr fun k _ => ?_
  rw [pow256, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false (by omega)]; simp

theorem nxt_eq {h d : ℕ} (hd : 1 ≤ d) (hdh : d < h) (ν : ℕ → Bool) :
    nxt h (enc (2 * h) fun k => ν (k % h)) d =
      enc (2 * h) fun k => (fun i => ν i && !decide (i = d) && !decide (i = h - d)) (k % h) := by
  change rm (rm (rm (rm _ d) (h + d)) (h - d)) (2 * h - d) = _
  rw [rm_eq, rm_eq, rm_eq, rm_eq]
  refine enc_congr fun k hk => ?_
  have hm : k % h = k ∨ k % h = k - h ∧ h ≤ k := by
    rcases Nat.lt_or_ge k h with h1 | h1
    · exact Or.inl (Nat.mod_eq_of_lt h1)
    · right; rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
  have hlt := Nat.mod_lt k (show 0 < h by omega)
  beta_reduce
  generalize k % h = i at *
  cases ν i
  · simp
  · rw [Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- both differences of `i` and `j` are still allowed -/
def Ap (h : ℕ) (ν : ℕ → Bool) (i j : ℕ) : Prop := ν ((j + h - i) % h) = true ∧ ν ((i + h - j) % h) = true

theorem Ap.symm {h : ℕ} {ν : ℕ → Bool} {i j : ℕ} (H : Ap h ν i j) : Ap h ν j i := ⟨H.2, H.1⟩

theorem exists_pair {R : ℕ → ℕ → Prop} : ∀ l : List ℕ, ¬ l.Pairwise R →
    ∃ a b rest, l.Perm (a :: b :: rest) ∧ ¬ R a b
  | [], h => absurd List.Pairwise.nil h
  | x :: l, h => by
    by_cases hx : ∀ y ∈ l, R x y
    · obtain ⟨a, b, rest, hp, hR⟩ := exists_pair l fun hl => h (List.pairwise_cons.mpr ⟨hx, hl⟩)
      refine ⟨a, b, x :: rest, ?_, hR⟩
      exact (hp.cons x).trans ((List.Perm.swap a x _).trans ((List.Perm.swap b x _).cons a))
    · push Not at hx
      obtain ⟨y, hy, hR⟩ := hx
      exact ⟨x, y, l.erase y, (List.perm_cons_erase hy).cons x, hR⟩

/-- Differences mod `h` do not change under a translation mod `h`. -/
theorem shift_diff {h i j c : ℕ} (hi : i < h) (hj : j < h) :
    ((j + c) % h + h - (i + c) % h) % h = (j + h - i) % h := by
  have h0 : 0 < h := by omega
  have a1 := Nat.mod_lt (j + c) h0
  have a2 := Nat.mod_lt (i + c) h0
  have e : (j + c) % h + h - (i + c) % h + (i + c) ≡ j + h - i + (i + c) [MOD h] := by
    have b1 : (j + c) % h + h - (i + c) % h + (i + c) =
        (j + c) % h + h * (1 + (i + c) / h) := by
      have := Nat.div_add_mod (i + c) h
      rw [Nat.mul_add]; omega
    have b2 : j + h - i + (i + c) = j + c + h * 1 := by omega
    rw [b1, b2]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod]
  exact Nat.ModEq.add_right_cancel' _ e

theorem diff_cases {h a b : ℕ} (ha : a < h) (hb : b < h) :
    (a = b ∧ (b + h - a) % h = 0 ∧ (a + h - b) % h = 0) ∨
      (a < b ∧ (b + h - a) % h = b - a ∧ (a + h - b) % h = h - (b - a)) ∨
      (b < a ∧ (b + h - a) % h = h - (a - b) ∧ (a + h - b) % h = a - b) := by
  have key : ∀ x y, x < y → y < h → (y + h - x) % h = y - x ∧ (x + h - y) % h = h - (y - x) := by
    intro x y hxy hy
    rw [show y + h - x = y - x + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact Or.inr (Or.inl ⟨hab, key a b hab hb⟩)
  · subst hab
    left
    rw [show a + h - a = h by omega, Nat.mod_self]; exact ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨hab, (key b a hab ha).2, (key b a hab ha).1⟩)

/-- the result of the search for a cover `l` -/
def Out (h K : ℕ) (leaf : List ℕ → Bool) (l : List ℕ) : Prop :=
  l.length = K + 2 ∧ ∃ (c : ℕ) (L : List ℕ), L.Perm (l.map fun i => (i + c) % h) ∧ leaf (L.map fun i => 256 ^ i) = true

theorem cls_spec {h : ℕ} (hh : h < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range h).filter fun j => β j = true).card ≤ 127)
    (R : ℕ) (leaf : List ℕ → Bool) (K d : ℕ) (hd : d < h)
    (hc : cls leaf (enc (2 * h) fun k => β (k % h)) (per' h β) R (256 ^ h) (enc h fun _ => true) (8 * h) h K
      (enc (2 * h) fun k => ν (k % h)) d = true)
    (rest : List ℕ) (hlen : rest.length ≤ K) (hlt : ∀ i ∈ rest, i < h)
    (hpw : (0 :: d :: rest).Pairwise (Ap h ν))
    (hcov : ∀ j < h, ∃ x ∈ 0 :: d :: rest, β ((x + h - j) % h) = true) :
    rest.length = K ∧ ∃ L : List ℕ, L.Perm (0 :: d :: rest) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  have h0 : 0 < h := by omega
  have hc' : srch leaf (enc (2 * h) fun k => β (k % h)) (per' h β) (enc (2 * h) fun k => ν (k % h)) R (256 ^ h)
      (enc h (fun _ => true) * 256 ^ h) (enc h fun _ => true) (8 * h) (8 * h + 7) K
      ((enc h (fun _ => true) &&& ((per' h β * 256 ^ 0) >>> (8 * h))) &&& ((per' h β * 256 ^ d) >>> (8 * h)))
      ((enc h (fun _ => true) &&& ((enc (2 * h) (fun k => ν (k % h)) * 256 ^ 0) >>> (8 * h))) &&&
        ((enc (2 * h) (fun k => ν (k % h)) * 256 ^ d) >>> (8 * h)))
      ([d, 0].map fun i => 256 ^ i) = true := hc
  rw [row' _ _ h0, row' _ _ hd, row _ _ h0, row _ _ hd] at hc'
  have p1 := List.pairwise_cons.mp hpw
  have p2 := List.pairwise_cons.mp p1.2
  obtain ⟨h1, L, hL, hl⟩ := srch_spec hh β ν hβ R leaf K _ _ [d, 0] rest
    (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega) hc' hlen
    (fun y hy => ⟨hlt y hy, by
      simp only [Bool.true_and, Bool.and_eq_true]
      exact ⟨(p1.1 y (List.mem_cons_of_mem _ hy)).1, (p2.1 y hy).1⟩⟩)
    (fun j hj hU => by
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.1] at hb; exact absurd hb (by decide)
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [hU.2] at hb; exact absurd hb (by decide)
        · exact ⟨x, hx, hb⟩)
    (fun x hx y hy => by
      have := ((List.perm_cons_erase hx).pairwise_iff Ap.symm).mp p2.2
      exact ((List.pairwise_cons.mp this).1 y hy).1)
  refine ⟨h1, L, hL.trans ?_, hl⟩
  exact List.Perm.swap 0 d rest

theorem walk_cons (leaf : List ℕ → Bool) (B2 G R P F s h K d : ℕ) (ds : List ℕ) (C : ℕ) :
    walk leaf B2 G R P F s h K (d :: ds) C = true ↔
      cls leaf B2 G R P F s h K C d = true ∧ walk leaf B2 G R P F s h K ds (nxt h C d) = true := by
  have e : walk leaf B2 G R P F s h K (d :: ds) C = (Bool.rec (motive := fun _ => Bool) false
    (walk leaf B2 G R P F s h K ds (nxt h C d)) (cls leaf B2 G R P F s h K C d) : Bool) := rfl
  rw [e, br]
  split <;> simp_all

theorem walk_append (leaf : List ℕ → Bool) (B2 G R P F s h K : ℕ) (l1 l2 : List ℕ) : ∀ C : ℕ,
    walk leaf B2 G R P F s h K (l1 ++ l2) C = true ↔
      walk leaf B2 G R P F s h K l1 C = true ∧ walk leaf B2 G R P F s h K l2 (l1.foldl (nxt h) C) = true := by
  induction l1 with
  | nil => intro C; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | cons d l1 ih => intro C; rw [List.cons_append, walk_cons, walk_cons, ih, List.foldl_cons, and_assoc]

theorem walk_spec {h : ℕ} (hh : h < 255) (β : ℕ → Bool) (hβ : ((Finset.range h).filter fun j => β j = true).card ≤ 127)
    (R : ℕ) (leaf : List ℕ → Bool) (K : ℕ) (l : List ℕ) (hlen : l.length ≤ K + 2) (h2 : 2 ≤ l.length) (hlt : ∀ i ∈ l, i < h)
    (hcov : ∀ j < h, ∃ x ∈ l, β ((x + h - j) % h) = true) (ds : List ℕ) :
    ∀ ν : ℕ → Bool, (∀ d ∈ ds, 1 ≤ d ∧ d < h) → (∀ i < h, ν i = true → 1 ≤ i ∧ (i ∈ ds ∨ h - i ∈ ds)) →
      l.Pairwise (Ap h ν) →
      walk leaf (enc (2 * h) fun k => β (k % h)) (per' h β) R (256 ^ h) (enc h fun _ => true) (8 * h) h K ds
        (enc (2 * h) fun k => ν (k % h)) = true → Out h K leaf l := by
  have h0 : 0 < h := by
    match l, h2 with
    | a :: _, _ => have := hlt a (by simp); omega
  induction ds with
  | nil =>
    intro ν _ hall hpw _
    exfalso
    match l, h2 with
    | a :: b :: rest, _ =>
      have := ((List.pairwise_cons.mp hpw).1 b (by simp)).1
      have := (hall _ (Nat.mod_lt _ h0) this).2
      simp at this
  | cons d ds ih =>
    intro ν hds hall hpw hw
    obtain ⟨hd1, hdh⟩ := hds d (by simp)
    rw [walk_cons, nxt_eq hd1 hdh] at hw
    set ν' : ℕ → Bool := fun i => ν i && !decide (i = d) && !decide (i = h - d) with hν'
    by_cases hp : l.Pairwise (Ap h ν')
    · refine ih ν' (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (fun i hi hν => ?_) hp hw.2
      simp only [hν', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hν
      obtain ⟨h1, h3⟩ := hall i hi hν.1.1
      refine ⟨h1, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl ((List.mem_cons.mp h3).resolve_left hν.1.2)
      · exact Or.inr ((List.mem_cons.mp h3).resolve_left (by omega))
    · obtain ⟨a, b, rest, hpm, hab⟩ := exists_pair l hp
      have hA : Ap h ν a b := (List.pairwise_cons.mp ((hpm.pairwise_iff Ap.symm).mp hpw)).1 b (by simp)
      have ha : a < h := hlt a (hpm.mem_iff.mpr (by simp))
      have hb : b < h := hlt b (hpm.mem_iff.mpr (by simp))
      -- one class: a pair with difference `d`
      have one : ∀ a b : ℕ, a < h → l.Perm (a :: b :: rest) → (b + h - a) % h = d → Out h K leaf l := by
        intro a b ha hpm hdiff
        have hmem : ∀ i ∈ a :: b :: rest, i < h := fun i hi => hlt i (hpm.mem_iff.mpr hi)
        let s : ℕ → ℕ := fun i => (i + (h - a)) % h
        have hsa : s a = 0 := by simp only [s]; rw [Nat.add_sub_cancel' ha.le, Nat.mod_self]
        have hsb : s b = d := by simp only [s]; rw [← hdiff]; congr 1; omega
        have hmap : (a :: b :: rest).map s = 0 :: d :: rest.map s := by
          rw [List.map_cons, List.map_cons, hsa, hsb]
        have hl' : rest.length + 2 = l.length := by rw [hpm.length_eq]; rfl
        obtain ⟨e1, L, hL, hleaf⟩ := cls_spec hh β ν hβ R leaf K d hdh hw.1 (rest.map s)
          (by rw [List.length_map]; omega)
          (by intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact Nat.mod_lt _ h0)
          (by
            rw [← hmap, List.pairwise_map]
            refine ((hpm.pairwise_iff Ap.symm).mp hpw).imp_of_mem fun {i j} hi hj hij => ?_
            unfold Ap at *
            rw [shift_diff (hmem i hi) (hmem j hj), shift_diff (hmem j hj) (hmem i hi)]
            exact hij)
          (by
            intro j hj
            obtain ⟨x, hx, hbx⟩ := hcov ((j + a) % h) (Nat.mod_lt _ h0)
            refine ⟨s x, ?_, ?_⟩
            · rw [← hmap]; exact List.mem_map_of_mem (hpm.mem_iff.mp hx)
            · have hxh := hlt x hx
              have e : (s x + h - j) % h = (x + h - (j + a) % h) % h := by
                have e2 := shift_diff (h := h) (i := (j + a) % h) (j := x) (c := h - a) (Nat.mod_lt _ h0) hxh
                have e3 : ((j + a) % h + (h - a)) % h = j := by
                  rw [Nat.mod_add_mod, show j + a + (h - a) = j + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                rw [e3] at e2; exact e2
              rw [e]; exact hbx)
        rw [List.length_map] at e1
        refine ⟨by omega, h - a, L, hL.trans ?_, hleaf⟩
        rw [← hmap]; exact (hpm.map s).symm
      have hor : (b + h - a) % h = d ∨ (a + h - b) % h = d := by
        by_contra hne
        push Not at hne
        apply hab
        have a1 := hall _ (Nat.mod_lt _ h0) hA.1
        have a2 := hall _ (Nat.mod_lt _ h0) hA.2
        have := diff_cases ha hb
        constructor
        · simp only [hν', hA.1, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
        · simp only [hν', hA.2, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
      rcases hor with h1 | h1
      · exact one a b ha hpm h1
      · exact one b a hb (hpm.trans (List.Perm.swap b a rest)) h1

/-! ### From speeds to indices -/

theorem mask_spec (f : ℕ → ℕ) (n r : ℕ) :
    (Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 (f k))) n : ℕ).testBit r = true →
      ∃ k < n, f k = r := by
  induction n with
  | zero => intro h; exact absurd h (by simp)
  | succ n ih =>
    intro h
    have h' : ((Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 (f k))) n : ℕ) ||| 2 ^ f n).testBit r = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h'
    rcases h' with h' | h'
    · obtain ⟨k, hk, hr⟩ := ih h'; exact ⟨k, by omega, hr⟩
    · exact ⟨n, by omega, h'⟩

theorem mask_full {m r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ m) : (2 ^ (m + 1) - 2).testBit r = true := by
  have : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by rw [pow_succ]; omega
  rw [this]
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_two_pow_sub_one]
  simpa using h2

theorem bd_symm {n d N a b : ℕ} (hnd : n ≤ d) (h : a + b = N) : bd n d N a = bd n d N b := by
  have key : ∀ a b, a + b = N → (n * N ≤ d * a ↔ d * b ≤ (d - n) * N) := by
    intro a b hab
    obtain ⟨c, rfl⟩ : ∃ c, d = n + c := ⟨d - n, by omega⟩
    rw [Nat.add_sub_cancel_left, ← hab]
    constructor <;> intro h <;> nlinarith
  have e : ∀ x, bd n d N x = !(decide (n * N ≤ d * x) && decide (d * x ≤ (d - n) * N)) := by
    intro x
    unfold bd
    congr 1
    rw [Bool.eq_iff_iff]
    change ((Nat.ble (n * N) (d * x)) && (Nat.ble (d * x) ((d - n) * N))) = true ↔ _
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  rw [e, e, decide_eq_decide.mpr (key a b h), decide_eq_decide.mpr (key b a (by omega)).symm, Bool.and_comm]

theorem bd_false {n d N x : ℕ} (h : bd n d N x = false) : n * N ≤ d * x ∧ d * x ≤ (d - n) * N := by
  unfold bd at h
  have h' : Bool.and (Nat.ble (n * N) (d * x)) (Nat.ble (d * x) ((d - n) * N)) = true := by
    cases hq : Bool.and (Nat.ble (n * N) (d * x)) (Nat.ble (d * x) ((d - n) * N))
    · rw [show Bool.and (Nat.ble (Nat.mul n N) (Nat.mul d x)) (Nat.ble (Nat.mul d x) (Nat.mul (Nat.sub d n) N)) = false from hq] at h
      exact absurd h (by decide)
    · rfl
  have h2 := (Bool.and_eq_true_iff (x := Nat.ble (n * N) (d * x))).mp h'
  exact ⟨Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h2.2⟩

/-- equal up to sign mod `p` -/
def Sg (p a b : ℕ) : Prop := a % p = b % p ∨ (a + b) % p = 0

theorem Sg.mul {p a b : ℕ} (h : Sg p a b) (c : ℕ) : Sg p (c * a) (c * b) := by
  rcases h with h | h
  · left; rw [Nat.mul_mod, h, ← Nat.mul_mod]
  · right; rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem Sg.trans {p a b c : ℕ} (h1 : Sg p a b) (h2 : Sg p b c) : Sg p a c := by
  unfold Sg at *
  simp only [← Nat.dvd_iff_mod_eq_zero] at *
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; rw [h1, h2]
  · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact h2
  · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← h2, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact h1
  · left
    have : a + b ≡ b + c [MOD p] := ((Nat.modEq_zero_iff_dvd).mpr h1).trans ((Nat.modEq_zero_iff_dvd).mpr h2).symm
    rw [Nat.add_comm b c] at this
    exact Nat.ModEq.add_right_cancel' b this

structure Gok (n d p g h : ℕ) : Prop where
  hp : p = 2 * h + 1
  hg : g ^ h % p = p - 1
  hh : h < 255
  hs : ∀ r, 1 ≤ r → r ≤ h → ∃ k < h, min (g ^ k % p) (p - g ^ k % p) = r
  hb : ((Finset.range h).filter fun j => bA n d p g j = true).card ≤ 127
  hne : ∃ k < h, bA n d p g k = false

theorem gok_spec {n d p g h : ℕ} (H : gok n d p g h = true) : Gok n d p g h := by
  unfold gok at H
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := H
  have h3' : h < 255 := by simpa [Nat.blt_eq] using h3
  have hc := enc_card h3' (bA n d p g)
  rw [mkE_eq] at h5 h6
  have h5' : enc h (bA n d p g) % 255 ≤ 127 := Nat.le_of_ble_eq_true h5
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, h3', ?_, by rw [← hc]; exact h5', ?_⟩
  · intro r hr1 hr2
    have e := Nat.eq_of_beq_eq_true h4
    have hb := mask_full hr1 hr2
    rw [show (2 ^ (h + 1) - 2 : ℕ) = Nat.sub (Nat.pow 2 (Nat.add h 1)) 2 from rfl, ← e] at hb
    exact mask_spec (fun k => min (g ^ k % p) (p - g ^ k % p)) h r hb
  · by_contra hall
    push Not at hall
    have : ((Finset.range h).filter fun j => bA n d p g j = true) = Finset.range h :=
      Finset.filter_true_of_mem fun j hj => by simpa using hall j (Finset.mem_range.mp hj)
    rw [this, Finset.card_range] at hc
    have h6' : Nat.beq (enc h (bA n d p g) % 255) h = false := by
      rw [Bool.not_eq_true'] at h6; exact h6
    rw [hc] at h6'
    simp [Nat.beq_eq] at h6'

/-- the finished walk over all differences, for `K + 2` speeds -/
def Wk (n d p g h K : ℕ) (ds : List ℕ) : Prop :=
  walk (fun l => lfo (enc h fun _ => true) (per' h (bB n d p g false)) (per' h (bB n d p g true)) (8 * h) l (enc h fun _ => true))
    (enc (2 * h) fun k => bA n d p g (k % h)) (per' h (bA n d p g))
    (enc h (fun _ => true) * (256 ^ h + 1) - per' h (bA n d p g)) (256 ^ h) (enc h fun _ => true) (8 * h) h K ds
    (enc (2 * h) fun k => (fun i => !Nat.beq i 0) (k % h)) = true

theorem Wk.start (n d p g h K : ℕ) (ds : List ℕ) : Wk n d p g h K (ds.take 0) := rfl

theorem Wk.next {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (m : ℕ) (h1 : Wk n d p g h K (ds.take a))
    (h2 : chk n d p g h K ds a m = true) : Wk n d p g h K (ds.take (a + m)) := by
  unfold Wk at *
  rw [List.take_add, walk_append]
  refine ⟨h1, ?_⟩
  unfold chk at h2
  simp only [fc_eq] at h2
  rw [mkE_eq, per_eq, per_eq] at h2
  exact h2

/-- `ds` holds every difference up to `h / 2` -/
def dok (h : ℕ) (ds : List ℕ) : Bool :=
  (ds.all fun d => Nat.ble 1 d && Nat.blt d h) &&
    Nat.beq (ds.foldr (fun d m => Nat.lor m (Nat.pow 2 d)) 0) (Nat.sub (Nat.pow 2 (Nat.add (Nat.div h 2) 1)) 2)

theorem dok_spec {h : ℕ} {ds : List ℕ} (H : dok h ds = true) :
    (∀ d ∈ ds, 1 ≤ d ∧ d < h) ∧ ∀ i, 1 ≤ i → i ≤ h / 2 → i ∈ ds := by
  unfold dok at H
  rw [Bool.and_eq_true] at H
  refine ⟨fun d hd => ?_, fun i h1 h2 => ?_⟩
  · have := List.all_eq_true.mp H.1 d hd
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, by simpa [Nat.blt_eq] using this.2⟩
  · have hb := mask_full h1 h2
    have e := Nat.eq_of_beq_eq_true H.2
    rw [show (2 ^ (h / 2 + 1) - 2 : ℕ) = Nat.sub (Nat.pow 2 (Nat.add (Nat.div h 2) 1)) 2 from rfl, ← e] at hb
    clear e H
    induction ds with
    | nil => exact absurd hb (by simp)
    | cons d ds ih =>
      have hb' : ((ds.foldr (fun d m => Nat.lor m (Nat.pow 2 d)) 0) ||| 2 ^ d).testBit i = true := hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb'
      rcases hb' with hb' | hb'
      · exact List.mem_cons_of_mem _ (ih hb')
      · rw [hb']; exact List.mem_cons_self ..

/-- A finished search: `p` divides one of `K + 2` speeds, or there is a good time. -/
theorem pok {n d p g h K : ℕ} {ds : List ℕ} (hnd : n ≤ d) (hG : gok n d p g h = true) (hD : dok h ds = true)
    (hW : Wk n d p g h K ds) : POK (K + 2) n d p := by
  obtain ⟨hp, hgh, hh, hs, hb, k0, hk0, hbk0⟩ := gok_spec hG
  obtain ⟨hd1, hd2⟩ := dok_spec hD
  intro y hy hodd
  have h0 : 0 < h := by omega
  have hpp : 0 < p := by omega
  -- indices of the speeds
  have hidx : ∀ i, ∃ x < h, Sg p (y i) (g ^ x) := by
    intro i
    have hne : y i % p ≠ 0 := fun e => hy i (Nat.dvd_of_mod_eq_zero e)
    have hlt := Nat.mod_lt (y i) hpp
    obtain ⟨k, hk, he⟩ := hs (min (y i % p) (p - y i % p)) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hlt' := Nat.mod_lt (g ^ k) hpp
    unfold Sg
    rw [Nat.add_mod]
    by_cases hc : y i % p = g ^ k % p
    · exact Or.inl hc
    · right
      rw [show y i % p + g ^ k % p = p by omega, Nat.mod_self]
  choose x hxh hx using hidx
  -- exponents may be reduced mod `h`
  have hred : ∀ a < h, ∀ t < h, Sg p (g ^ (a + t)) (g ^ ((a + t) % h)) := by
    intro a ha t ht
    rcases Nat.lt_or_ge (a + t) h with hlt | hge
    · left; rw [Nat.mod_eq_of_lt hlt]
    · right
      obtain ⟨r, hr⟩ : ∃ r, a + t = h + r := ⟨a + t - h, by omega⟩
      rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt (show r < h by omega), pow_add,
        show g ^ h * g ^ r + g ^ r = (g ^ h + 1) * g ^ r by ring, Nat.mul_mod, Nat.add_mod, hgh,
        Nat.mod_eq_of_lt (show 1 < p by omega), Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  have hsg : ∀ i, ∀ t < h, Sg p (g ^ t * y i) (g ^ ((x i + t) % h)) := fun i t ht =>
    ((hx i).mul (g ^ t)).trans (by rw [← pow_add, Nat.add_comm t]; exact hred _ (hxh i) t ht)
  by_cases hcov : ∀ t < h, ∃ i, bA n d p g ((x i + t) % h) = true
  swap
  · -- a time mod `p`
    push Not at hcov
    obtain ⟨t, ht, hgood⟩ := hcov
    refine ⟨p, g ^ t, hpp, fun i => ?_⟩
    have hbi : bd n d p (g ^ ((x i + t) % h) % p) = false := by
      exact Bool.eq_false_of_not_eq_true (hgood i)
    apply bd_false
    rcases hsg i t ht with e | e
    · rw [e]; exact hbi
    · have a1 := Nat.mod_lt (g ^ t * y i) hpp
      have a2 := Nat.mod_lt (g ^ ((x i + t) % h)) hpp
      rw [Nat.add_mod] at e
      rcases Nat.eq_zero_or_pos (g ^ t * y i % p + g ^ ((x i + t) % h) % p) with e0 | e0
      · rw [show g ^ t * y i % p = g ^ ((x i + t) % h) % p by omega]; exact hbi
      · have e1 : g ^ t * y i % p + g ^ ((x i + t) % h) % p = p := by
          rcases Nat.lt_or_ge (g ^ t * y i % p + g ^ ((x i + t) % h) % p) p with hl | hl
          · rw [Nat.mod_eq_of_lt hl] at e; omega
          · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e; omega
        rw [bd_symm hnd e1]; exact hbi
  -- the indices cover all times: use an odd time mod `2p`
  let l : List ℕ := (Finset.univ.image x).toList
  have hmem : ∀ a, a ∈ l ↔ ∃ i, x i = a := by intro a; simp [l]
  have hnd' : l.Nodup := Finset.nodup_toList _
  have hlen : l.length ≤ K + 2 := by
    simp only [l, Finset.length_toList]
    exact Finset.card_image_le.trans (by simp)
  have hlt : ∀ a ∈ l, a < h := by intro a ha; obtain ⟨i, rfl⟩ := (hmem a).mp ha; exact hxh i
  have hcov' : ∀ j < h, ∃ a ∈ l, bA n d p g ((a + h - j) % h) = true := by
    intro j hj
    obtain ⟨i, hi⟩ := hcov ((h - j) % h) (Nat.mod_lt _ h0)
    refine ⟨x i, (hmem _).mpr ⟨i, rfl⟩, ?_⟩
    rw [Nat.add_mod_mod, ← Nat.add_sub_assoc (by omega)] at hi; exact hi
  have h2 : 2 ≤ l.length := by
    by_contra hlt2
    have : ∃ a < h, ∀ b ∈ l, b = a := by
      rcases hl : l with _ | ⟨a, l'⟩
      · exact ⟨0, h0, by simp⟩
      · have : l' = [] := by
          rw [hl, List.length_cons] at hlt2
          exact List.length_eq_zero_iff.mp (by omega)
        subst this
        exact ⟨a, hlt a (by rw [hl]; simp), by simp⟩
    obtain ⟨a, ha, hall⟩ := this
    obtain ⟨i, hi⟩ := hcov ((k0 + h - a) % h) (Nat.mod_lt _ h0)
    rw [hall (x i) ((hmem _).mpr ⟨i, rfl⟩), Nat.add_mod_mod, show a + (k0 + h - a) = k0 + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk0, hbk0] at hi
    exact absurd hi (by decide)
  obtain ⟨hK, c, L, hL, hleaf⟩ := walk_spec hh (bA n d p g) hb _ _ K l hlen h2 hlt hcov' ds (fun i => !Nat.beq i 0) hd1
    (fun i hi hν => by
      have hi0 : i ≠ 0 := by rintro rfl; exact absurd hν (by decide)
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge (h / 2) i with hc | hc
      · exact Or.inr (hd2 _ (by omega) (by omega))
      · exact Or.inl (hd2 _ (by omega) hc))
    (by
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hnd'
      have := diff_cases (hlt a ha) (hlt b hb)
      have ha' := hlt a ha
      have hb' := hlt b hb
      constructor
      · simp only [beq0, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      · simp only [beq0, Bool.not_eq_true', decide_eq_false_iff_not]; omega) hW
  have hinj : Function.Injective x := by
    have hcard : (Finset.univ.image x).card = (Finset.univ : Finset (Fin (K + 2))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact (Finset.length_toList _).symm.trans hK
    exact fun i j hij => Finset.card_image_iff.mp hcard (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  -- parities, moved along with the translation by `c`
  let e : ℕ → Bool := fun a => decide (∃ i, (x i + c) % h = a ∧ y i % 2 = 1)
  have hshift : ∀ i j, (x i + c) % h = (x j + c) % h → i = j := by
    intro i j hij
    have : x i ≡ x j [MOD h] := Nat.ModEq.add_right_cancel' c hij
    exact hinj (by rwa [Nat.ModEq, Nat.mod_eq_of_lt (hxh i), Nat.mod_eq_of_lt (hxh j)] at this)
  have he : ∀ i, e ((x i + c) % h) = decide (y i % 2 = 1) := by
    intro i
    simp only [e]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨j, hj, hjy⟩; rwa [hshift j i hj] at hjy
    · exact fun hi => ⟨i, rfl, hi⟩
  have hLmem : ∀ i, (x i + c) % h ∈ L := fun i =>
    hL.mem_iff.mpr (List.mem_map_of_mem (f := fun a => (a + c) % h) ((hmem _).mpr ⟨i, rfl⟩))
  obtain ⟨j, hj, _, hgood⟩ := lfo_spec (bB n d p g) L
    (by intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (hL.mem_iff.mp ha); exact Nat.mod_lt _ h0) (fun _ => true) hleaf e
    (by
      obtain ⟨i, hi⟩ := hodd
      exact ⟨_, hLmem i, by rw [he i, decide_eq_true_eq]; omega⟩)
  -- the time `t` in the old coordinates
  obtain ⟨t, ht, hti⟩ : ∃ t < h, ∀ i, ((x i + c) % h + h - j) % h = (x i + t) % h := by
    refine ⟨(c + (h - j)) % h, Nat.mod_lt _ h0, fun i => ?_⟩
    rw [Nat.add_sub_assoc hj.le, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  let m0 := g ^ t % p
  let s := if m0 % 2 = 1 then m0 else m0 + p
  have hs2 : s % 2 = 1 := by simp only [s]; split <;> omega
  have hsp : s % p = g ^ t % p := by
    simp only [s, m0]; split
    · exact Nat.mod_mod _ _
    · rw [Nat.add_mod_right, Nat.mod_mod]
  refine ⟨2 * p, s, by omega, fun i => ?_⟩
  have hbi := hgood _ (hLmem i)
  rw [he i, hti i] at hbi
  apply bd_false
  have hsy : Sg p (s * y i) (g ^ ((x i + t) % h)) := by
    have : Sg p (s * y i) (g ^ t * y i) := by left; rw [Nat.mul_mod, hsp, ← Nat.mul_mod]
    exact this.trans (hsg i t ht)
  have hmlt := Nat.mod_lt (g ^ ((x i + t) % h)) hpp
  have hzlt := Nat.mod_lt (s * y i) (show 0 < 2 * p by omega)
  have hz2 : s * y i % (2 * p) % 2 = y i % 2 := by
    rw [Nat.mod_mul_right_mod, Nat.mul_mod, hs2, Nat.one_mul, Nat.mod_mod]
  have hzp : s * y i % (2 * p) % p = s * y i % p := Nat.mod_mul_left_mod _ _ _
  have hbi' : bd n d (2 * p) (if Nat.beq (g ^ ((x i + t) % h) % p % 2) (Bool.toNat (decide (y i % 2 = 1))) = true
      then g ^ ((x i + t) % h) % p else g ^ ((x i + t) % h) % p + p) = false := by
    rw [← br]; exact hbi
  have ebeq : (Nat.beq (g ^ ((x i + t) % h) % p % 2) (Bool.toNat (decide (y i % 2 = 1))) = true) ↔
      g ^ ((x i + t) % h) % p % 2 = y i % 2 := by
    rw [Nat.beq_eq]
    rcases Nat.mod_two_eq_zero_or_one (y i) with h1 | h1 <;> simp [h1]
  simp only [ebeq] at hbi'
  have hsy' : s * y i % p = g ^ ((x i + t) % h) % p ∨ s * y i % p + g ^ ((x i + t) % h) % p = 0 ∨
      s * y i % p + g ^ ((x i + t) % h) % p = p := by
    rcases hsy with e1 | e1
    · exact Or.inl e1
    · right
      have a1 := Nat.mod_lt (s * y i) hpp
      rw [Nat.add_mod] at e1
      rcases Nat.lt_or_ge (s * y i % p + g ^ ((x i + t) % h) % p) p with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at e1; exact Or.inl e1
      · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e1; right; omega
  rw [← hzp] at hsy'
  generalize s * y i % (2 * p) = z at *
  generalize g ^ ((x i + t) % h) % p = m at *
  have hzz : z % p = z ∧ z < p ∨ z % p = z - p ∧ p ≤ z := by
    rcases Nat.lt_or_ge z p with hl | hl
    · exact Or.inl ⟨Nat.mod_eq_of_lt hl, hl⟩
    · right; rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hl⟩
  split at hbi'
  · by_cases hzm : z = m
    · rw [hzm]; exact hbi'
    · rw [bd_symm (b := m) hnd (by omega)]; exact hbi'
  · by_cases hzm : z = m + p
    · rw [hzm]; exact hbi'
    · rw [bd_symm (b := m + p) hnd (by omega)]; exact hbi'

/-! ### The finite checks of the ladder -/

theorem Wk.done {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (h1 : Wk n d p g h K (ds.take a)) (h2 : ds.length ≤ a) :
    Wk n d p g h K ds := by rwa [List.take_of_length_le h2] at h1

def ds3_29 : List ℕ := [2, 3, 4, 5, 7, 1, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c3_29_0 : PLift (chk 6 25 29 2 14 1 ds3_29 0 7 = true) := ⟨by decide +kernel⟩
def g3_29 : PLift (gok 6 25 29 2 14 = true ∧ dok 14 ds3_29 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p3_29 : POK 3 6 25 29 :=
  pok (n := 6) (d := 25) (p := 29) (g := 2) (h := 14) (K := 1) (ds := ds3_29) (by decide) g3_29.down.1 g3_29.down.2
    (Wk.done (Wk.next 7 (Wk.start _ _ _ _ _ _ _) c3_29_0.down) (by decide))

def ds3_37 : List ℕ := [8, 2, 3, 4, 7, 1, 5, 6, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c3_37_0 : PLift (chk 6 25 37 2 18 1 ds3_37 0 9 = true) := ⟨by decide +kernel⟩
def g3_37 : PLift (gok 6 25 37 2 18 = true ∧ dok 18 ds3_37 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p3_37 : POK 3 6 25 37 :=
  pok (n := 6) (d := 25) (p := 37) (g := 2) (h := 18) (K := 1) (ds := ds3_37) (by decide) g3_37.down.1 g3_37.down.2
    (Wk.done (Wk.next 9 (Wk.start _ _ _ _ _ _ _) c3_37_0.down) (by decide))

def ds4_61 : List ℕ := [2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4_61_0 : PLift (chk 49 250 61 2 30 2 ds4_61 0 15 = true) := ⟨by decide +kernel⟩
def g4_61 : PLift (gok 49 250 61 2 30 = true ∧ dok 30 ds4_61 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_61 : POK 4 49 250 61 :=
  pok (n := 49) (d := 250) (p := 61) (g := 2) (h := 30) (K := 2) (ds := ds4_61) (by decide) g4_61.down.1 g4_61.down.2
    (Wk.done (Wk.next 15 (Wk.start _ _ _ _ _ _ _) c4_61_0.down) (by decide))

def ds4_71 : List ℕ := [12, 7, 9, 10, 11, 15, 16, 17, 1, 2, 4, 5, 8, 13, 14, 3, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4_71_0 : PLift (chk 49 250 71 7 35 2 ds4_71 0 17 = true) := ⟨by decide +kernel⟩
def g4_71 : PLift (gok 49 250 71 7 35 = true ∧ dok 35 ds4_71 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_71 : POK 4 49 250 71 :=
  pok (n := 49) (d := 250) (p := 71) (g := 7) (h := 35) (K := 2) (ds := ds4_71) (by decide) g4_71.down.1 g4_71.down.2
    (Wk.done (Wk.next 17 (Wk.start _ _ _ _ _ _ _) c4_71_0.down) (by decide))

def ds4_83 : List ℕ := [13, 2, 7, 10, 17, 1, 4, 5, 6, 9, 12, 16, 18, 19, 20, 3, 8, 11, 15, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4_83_0 : PLift (chk 49 250 83 8 41 2 ds4_83 0 20 = true) := ⟨by decide +kernel⟩
def g4_83 : PLift (gok 49 250 83 8 41 = true ∧ dok 41 ds4_83 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_83 : POK 4 49 250 83 :=
  pok (n := 49) (d := 250) (p := 83) (g := 8) (h := 41) (K := 2) (ds := ds4_83) (by decide) g4_83.down.1 g4_83.down.2
    (Wk.done (Wk.next 20 (Wk.start _ _ _ _ _ _ _) c4_83_0.down) (by decide))

def ds4_101 : List ℕ := [2, 10, 12, 18, 19, 24, 25, 3, 4, 5, 6, 7, 11, 13, 15, 16, 17, 22, 23, 8, 9, 14, 21, 1, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4_101_0 : PLift (chk 49 250 101 2 50 2 ds4_101 0 25 = true) := ⟨by decide +kernel⟩
def g4_101 : PLift (gok 49 250 101 2 50 = true ∧ dok 50 ds4_101 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_101 : POK 4 49 250 101 :=
  pok (n := 49) (d := 250) (p := 101) (g := 2) (h := 50) (K := 2) (ds := ds4_101) (by decide) g4_101.down.1 g4_101.down.2
    (Wk.done (Wk.next 25 (Wk.start _ _ _ _ _ _ _) c4_101_0.down) (by decide))

def ds4_107 : List ℕ := [2, 12, 16, 17, 3, 4, 5, 6, 7, 9, 11, 13, 19, 20, 25, 26, 8, 10, 14, 15, 21, 22, 23, 24, 18, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4_107_0 : PLift (chk 49 250 107 2 53 2 ds4_107 0 26 = true) := ⟨by decide +kernel⟩
def g4_107 : PLift (gok 49 250 107 2 53 = true ∧ dok 53 ds4_107 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_107 : POK 4 49 250 107 :=
  pok (n := 49) (d := 250) (p := 107) (g := 2) (h := 53) (K := 2) (ds := ds4_107) (by decide) g4_107.down.1 g4_107.down.2
    (Wk.done (Wk.next 26 (Wk.start _ _ _ _ _ _ _) c4_107_0.down) (by decide))

def ds5_31 : List ℕ := [5, 7, 1, 2, 4, 6, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_31_0 : PLift (chk 4 25 31 11 15 3 ds5_31 0 7 = true) := ⟨by decide +kernel⟩
def g5_31 : PLift (gok 4 25 31 11 15 = true ∧ dok 15 ds5_31 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_31 : POK 5 4 25 31 :=
  pok (n := 4) (d := 25) (p := 31) (g := 11) (h := 15) (K := 3) (ds := ds5_31) (by decide) g5_31.down.1 g5_31.down.2
    (Wk.done (Wk.next 7 (Wk.start _ _ _ _ _ _ _) c5_31_0.down) (by decide))

def ds5_37 : List ℕ := [9, 2, 4, 5, 6, 7, 8, 1, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_37_0 : PLift (chk 4 25 37 2 18 3 ds5_37 0 9 = true) := ⟨by decide +kernel⟩
def g5_37 : PLift (gok 4 25 37 2 18 = true ∧ dok 18 ds5_37 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_37 : POK 5 4 25 37 :=
  pok (n := 4) (d := 25) (p := 37) (g := 2) (h := 18) (K := 3) (ds := ds5_37) (by decide) g5_37.down.1 g5_37.down.2
    (Wk.done (Wk.next 9 (Wk.start _ _ _ _ _ _ _) c5_37_0.down) (by decide))

def ds5_53 : List ℕ := [5, 6, 2, 4, 7, 8, 9, 10, 13, 3, 11, 12, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_53_0 : PLift (chk 4 25 53 2 26 3 ds5_53 0 13 = true) := ⟨by decide +kernel⟩
def g5_53 : PLift (gok 4 25 53 2 26 = true ∧ dok 26 ds5_53 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_53 : POK 5 4 25 53 :=
  pok (n := 4) (d := 25) (p := 53) (g := 2) (h := 26) (K := 3) (ds := ds5_53) (by decide) g5_53.down.1 g5_53.down.2
    (Wk.done (Wk.next 13 (Wk.start _ _ _ _ _ _ _) c5_53_0.down) (by decide))

def ds5_59 : List ℕ := [2, 5, 8, 9, 11, 12, 1, 3, 4, 6, 7, 13, 14, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_59_0 : PLift (chk 4 25 59 8 29 3 ds5_59 0 14 = true) := ⟨by decide +kernel⟩
def g5_59 : PLift (gok 4 25 59 8 29 = true ∧ dok 29 ds5_59 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_59 : POK 5 4 25 59 :=
  pok (n := 4) (d := 25) (p := 59) (g := 8) (h := 29) (K := 3) (ds := ds5_59) (by decide) g5_59.down.1 g5_59.down.2
    (Wk.done (Wk.next 14 (Wk.start _ _ _ _ _ _ _) c5_59_0.down) (by decide))

def ds5_61 : List ℕ := [8, 2, 4, 7, 9, 13, 14, 15, 3, 5, 6, 10, 11, 12, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_61_0 : PLift (chk 4 25 61 2 30 3 ds5_61 0 15 = true) := ⟨by decide +kernel⟩
def g5_61 : PLift (gok 4 25 61 2 30 = true ∧ dok 30 ds5_61 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_61 : POK 5 4 25 61 :=
  pok (n := 4) (d := 25) (p := 61) (g := 2) (h := 30) (K := 3) (ds := ds5_61) (by decide) g5_61.down.1 g5_61.down.2
    (Wk.done (Wk.next 15 (Wk.start _ _ _ _ _ _ _) c5_61_0.down) (by decide))

def ds5_67 : List ℕ := [2, 7, 8, 14, 15, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_67_0 : PLift (chk 4 25 67 2 33 3 ds5_67 0 16 = true) := ⟨by decide +kernel⟩
def g5_67 : PLift (gok 4 25 67 2 33 = true ∧ dok 33 ds5_67 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_67 : POK 5 4 25 67 :=
  pok (n := 4) (d := 25) (p := 67) (g := 2) (h := 33) (K := 3) (ds := ds5_67) (by decide) g5_67.down.1 g5_67.down.2
    (Wk.done (Wk.next 16 (Wk.start _ _ _ _ _ _ _) c5_67_0.down) (by decide))

def ds5_73 : List ℕ := [1, 14, 16, 2, 4, 6, 7, 9, 10, 11, 13, 15, 17, 3, 5, 12, 18, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_73_0 : PLift (chk 4 25 73 5 36 3 ds5_73 0 18 = true) := ⟨by decide +kernel⟩
def g5_73 : PLift (gok 4 25 73 5 36 = true ∧ dok 36 ds5_73 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_73 : POK 5 4 25 73 :=
  pok (n := 4) (d := 25) (p := 73) (g := 5) (h := 36) (K := 3) (ds := ds5_73) (by decide) g5_73.down.1 g5_73.down.2
    (Wk.done (Wk.next 18 (Wk.start _ _ _ _ _ _ _) c5_73_0.down) (by decide))

def ds5_79 : List ℕ := [16, 5, 6, 7, 8, 9, 10, 11, 13, 17, 19, 1, 2, 3, 12, 14, 15, 18, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_79_0 : PLift (chk 4 25 79 3 39 3 ds5_79 0 19 = true) := ⟨by decide +kernel⟩
def g5_79 : PLift (gok 4 25 79 3 39 = true ∧ dok 39 ds5_79 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_79 : POK 5 4 25 79 :=
  pok (n := 4) (d := 25) (p := 79) (g := 3) (h := 39) (K := 3) (ds := ds5_79) (by decide) g5_79.down.1 g5_79.down.2
    (Wk.done (Wk.next 19 (Wk.start _ _ _ _ _ _ _) c5_79_0.down) (by decide))

def ds5_97 : List ℕ := [11, 20, 1, 3, 4, 6, 7, 8, 14, 16, 19, 21, 22, 24, 2, 9, 12, 13, 15, 17, 18, 23, 5, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_97_0 : PLift (chk 4 25 97 10 48 3 ds5_97 0 24 = true) := ⟨by decide +kernel⟩
def g5_97 : PLift (gok 4 25 97 10 48 = true ∧ dok 48 ds5_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_97 : POK 5 4 25 97 :=
  pok (n := 4) (d := 25) (p := 97) (g := 10) (h := 48) (K := 3) (ds := ds5_97) (by decide) g5_97.down.1 g5_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) c5_97_0.down) (by decide))

def ds5_103 : List ℕ := [4, 2, 5, 11, 19, 21, 22, 24, 25, 1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 16, 18, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5_103_0 : PLift (chk 4 25 103 20 51 3 ds5_103 0 25 = true) := ⟨by decide +kernel⟩
def g5_103 : PLift (gok 4 25 103 20 51 = true ∧ dok 51 ds5_103 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_103 : POK 5 4 25 103 :=
  pok (n := 4) (d := 25) (p := 103) (g := 20) (h := 51) (K := 3) (ds := ds5_103) (by decide) g5_103.down.1 g5_103.down.2
    (Wk.done (Wk.next 25 (Wk.start _ _ _ _ _ _ _) c5_103_0.down) (by decide))

def ds6_71 : List ℕ := [4, 6, 9, 14, 1, 2, 5, 7, 10, 13, 16, 17, 3, 11, 12, 15, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_71_0 : PLift (chk 281 2000 71 21 35 4 ds6_71 0 17 = true) := ⟨by decide +kernel⟩
def g6_71 : PLift (gok 281 2000 71 21 35 = true ∧ dok 35 ds6_71 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_71 : POK 6 281 2000 71 :=
  pok (n := 281) (d := 2000) (p := 71) (g := 21) (h := 35) (K := 4) (ds := ds6_71) (by decide) g6_71.down.1 g6_71.down.2
    (Wk.done (Wk.next 17 (Wk.start _ _ _ _ _ _ _) c6_71_0.down) (by decide))

def ds6_113 : List ℕ := [5, 1, 8, 10, 17, 19, 21, 23, 25, 26, 2, 3, 6, 7, 11, 12, 14, 15, 16, 20, 22, 24, 27, 28, 9, 13, 18, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_113_0 : PLift (chk 281 2000 113 12 56 4 ds6_113 0 28 = true) := ⟨by decide +kernel⟩
def g6_113 : PLift (gok 281 2000 113 12 56 = true ∧ dok 56 ds6_113 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_113 : POK 6 281 2000 113 :=
  pok (n := 281) (d := 2000) (p := 113) (g := 12) (h := 56) (K := 4) (ds := ds6_113) (by decide) g6_113.down.1 g6_113.down.2
    (Wk.done (Wk.next 28 (Wk.start _ _ _ _ _ _ _) c6_113_0.down) (by decide))

def ds6_127 : List ℕ := [1, 15, 23, 30, 2, 4, 5, 6, 8, 11, 12, 13, 17, 20, 21, 22, 24, 27, 3, 7, 10, 14, 16, 19, 25, 26, 28, 29, 31, 9, 18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_127_0 : PLift (chk 281 2000 127 6 63 4 ds6_127 0 31 = true) := ⟨by decide +kernel⟩
def g6_127 : PLift (gok 281 2000 127 6 63 = true ∧ dok 63 ds6_127 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_127 : POK 6 281 2000 127 :=
  pok (n := 281) (d := 2000) (p := 127) (g := 6) (h := 63) (K := 4) (ds := ds6_127) (by decide) g6_127.down.1 g6_127.down.2
    (Wk.done (Wk.next 31 (Wk.start _ _ _ _ _ _ _) c6_127_0.down) (by decide))

def ds6_149 : List ℕ := [16, 8, 25, 28, 29, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 20, 21, 22, 26, 27, 30, 31, 32, 33, 34, 35, 36, 1, 2, 9, 10, 18, 19, 23, 24, 37, 17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_149_0 : PLift (chk 281 2000 149 3 74 4 ds6_149 0 37 = true) := ⟨by decide +kernel⟩
def g6_149 : PLift (gok 281 2000 149 3 74 = true ∧ dok 74 ds6_149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_149 : POK 6 281 2000 149 :=
  pok (n := 281) (d := 2000) (p := 149) (g := 3) (h := 74) (K := 4) (ds := ds6_149) (by decide) g6_149.down.1 g6_149.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) c6_149_0.down) (by decide))

def ds6_151 : List ℕ := [1, 33, 37, 4, 7, 10, 13, 16, 18, 19, 22, 23, 24, 25, 27, 29, 31, 34, 2, 3, 8, 9, 14, 20, 21, 26, 28, 30, 35, 36, 6, 11, 12, 15, 17, 32, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_151_0 : PLift (chk 281 2000 151 6 75 4 ds6_151 0 37 = true) := ⟨by decide +kernel⟩
def g6_151 : PLift (gok 281 2000 151 6 75 = true ∧ dok 75 ds6_151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_151 : POK 6 281 2000 151 :=
  pok (n := 281) (d := 2000) (p := 151) (g := 6) (h := 75) (K := 4) (ds := ds6_151) (by decide) g6_151.down.1 g6_151.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) c6_151_0.down) (by decide))

def ds6_163 : List ℕ := [39, 28, 30, 4, 5, 10, 12, 14, 16, 19, 21, 22, 24, 34, 36, 37, 3, 7, 11, 13, 15, 17, 18, 20, 23, 25, 26, 27, 29, 31, 32, 33, 35, 1, 6, 8, 9, 38, 40, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_163_0 : PLift (chk 281 2000 163 18 81 4 ds6_163 0 40 = true) := ⟨by decide +kernel⟩
def g6_163 : PLift (gok 281 2000 163 18 81 = true ∧ dok 81 ds6_163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_163 : POK 6 281 2000 163 :=
  pok (n := 281) (d := 2000) (p := 163) (g := 18) (h := 81) (K := 4) (ds := ds6_163) (by decide) g6_163.down.1 g6_163.down.2
    (Wk.done (Wk.next 40 (Wk.start _ _ _ _ _ _ _) c6_163_0.down) (by decide))

def ds6_167 : List ℕ := [25, 7, 24, 26, 3, 13, 14, 15, 21, 27, 4, 5, 8, 9, 11, 16, 17, 18, 19, 20, 23, 30, 34, 35, 36, 1, 2, 6, 22, 28, 29, 32, 33, 37, 38, 39, 40, 41, 10, 12, 31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_167_0 : PLift (chk 281 2000 167 15 83 4 ds6_167 0 41 = true) := ⟨by decide +kernel⟩
def g6_167 : PLift (gok 281 2000 167 15 83 = true ∧ dok 83 ds6_167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_167 : POK 6 281 2000 167 :=
  pok (n := 281) (d := 2000) (p := 167) (g := 15) (h := 83) (K := 4) (ds := ds6_167) (by decide) g6_167.down.1 g6_167.down.2
    (Wk.done (Wk.next 41 (Wk.start _ _ _ _ _ _ _) c6_167_0.down) (by decide))

def ds6_173 : List ℕ := [1, 12, 36, 21, 32, 40, 2, 3, 5, 7, 13, 15, 16, 17, 22, 23, 25, 26, 30, 31, 34, 41, 43, 4, 6, 8, 9, 10, 14, 18, 19, 20, 24, 27, 29, 35, 37, 42, 28, 38, 39, 33, 11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_173_0 : PLift (chk 281 2000 173 5 86 4 ds6_173 0 43 = true) := ⟨by decide +kernel⟩
def g6_173 : PLift (gok 281 2000 173 5 86 = true ∧ dok 86 ds6_173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_173 : POK 6 281 2000 173 :=
  pok (n := 281) (d := 2000) (p := 173) (g := 5) (h := 86) (K := 4) (ds := ds6_173) (by decide) g6_173.down.1 g6_173.down.2
    (Wk.done (Wk.next 43 (Wk.start _ _ _ _ _ _ _) c6_173_0.down) (by decide))

def ds6_179 : List ℕ := [31, 21, 27, 28, 5, 12, 13, 14, 20, 22, 23, 32, 34, 38, 40, 1, 2, 3, 8, 9, 10, 11, 15, 16, 17, 24, 26, 29, 30, 33, 35, 36, 37, 39, 41, 42, 43, 4, 7, 19, 25, 44, 18, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_179_0 : PLift (chk 281 2000 179 11 89 4 ds6_179 0 44 = true) := ⟨by decide +kernel⟩
def g6_179 : PLift (gok 281 2000 179 11 89 = true ∧ dok 89 ds6_179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_179 : POK 6 281 2000 179 :=
  pok (n := 281) (d := 2000) (p := 179) (g := 11) (h := 89) (K := 4) (ds := ds6_179) (by decide) g6_179.down.1 g6_179.down.2
    (Wk.done (Wk.next 44 (Wk.start _ _ _ _ _ _ _) c6_179_0.down) (by decide))

def ds6_181 : List ℕ := [3, 6, 25, 34, 1, 8, 10, 15, 18, 23, 26, 30, 36, 37, 38, 42, 43, 45, 2, 4, 5, 7, 9, 11, 12, 13, 14, 17, 20, 21, 22, 24, 27, 28, 29, 31, 32, 40, 41, 16, 35, 39, 44, 33, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_181_0 : PLift (chk 281 2000 181 21 90 4 ds6_181 0 45 = true) := ⟨by decide +kernel⟩
def g6_181 : PLift (gok 281 2000 181 21 90 = true ∧ dok 90 ds6_181 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_181 : POK 6 281 2000 181 :=
  pok (n := 281) (d := 2000) (p := 181) (g := 21) (h := 90) (K := 4) (ds := ds6_181) (by decide) g6_181.down.1 g6_181.down.2
    (Wk.done (Wk.next 45 (Wk.start _ _ _ _ _ _ _) c6_181_0.down) (by decide))

def ds6_191 : List ℕ := [25, 10, 43, 2, 5, 6, 11, 13, 14, 21, 24, 28, 29, 38, 39, 47, 1, 3, 7, 9, 12, 15, 17, 19, 20, 22, 23, 30, 31, 32, 34, 36, 37, 40, 44, 45, 46, 8, 16, 18, 26, 27, 35, 41, 42, 4, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_191_0 : PLift (chk 281 2000 191 29 95 4 ds6_191 0 47 = true) := ⟨by decide +kernel⟩
def g6_191 : PLift (gok 281 2000 191 29 95 = true ∧ dok 95 ds6_191 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_191 : POK 6 281 2000 191 :=
  pok (n := 281) (d := 2000) (p := 191) (g := 29) (h := 95) (K := 4) (ds := ds6_191) (by decide) g6_191.down.1 g6_191.down.2
    (Wk.done (Wk.next 47 (Wk.start _ _ _ _ _ _ _) c6_191_0.down) (by decide))

def ds6_197 : List ℕ := [14, 24, 47, 11, 22, 31, 34, 41, 44, 49, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 18, 21, 23, 25, 28, 29, 30, 32, 35, 36, 38, 39, 42, 48, 6, 19, 20, 33, 37, 43, 46, 10, 13, 17, 26, 40, 45, 27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_197_0 : PLift (chk 281 2000 197 11 98 4 ds6_197 0 49 = true) := ⟨by decide +kernel⟩
def g6_197 : PLift (gok 281 2000 197 11 98 = true ∧ dok 98 ds6_197 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_197 : POK 6 281 2000 197 :=
  pok (n := 281) (d := 2000) (p := 197) (g := 11) (h := 98) (K := 4) (ds := ds6_197) (by decide) g6_197.down.1 g6_197.down.2
    (Wk.done (Wk.next 49 (Wk.start _ _ _ _ _ _ _) c6_197_0.down) (by decide))

def ds6_199 : List ℕ := [29, 17, 30, 5, 8, 10, 11, 14, 20, 21, 24, 26, 33, 42, 1, 2, 9, 15, 18, 22, 23, 25, 27, 28, 31, 34, 35, 36, 38, 41, 43, 45, 48, 4, 6, 7, 12, 37, 40, 44, 46, 47, 49, 3, 16, 19, 32, 39, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_199_0 : PLift (chk 281 2000 199 34 99 4 ds6_199 0 49 = true) := ⟨by decide +kernel⟩
def g6_199 : PLift (gok 281 2000 199 34 99 = true ∧ dok 99 ds6_199 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_199 : POK 6 281 2000 199 :=
  pok (n := 281) (d := 2000) (p := 199) (g := 34) (h := 99) (K := 4) (ds := ds6_199) (by decide) g6_199.down.1 g6_199.down.2
    (Wk.done (Wk.next 49 (Wk.start _ _ _ _ _ _ _) c6_199_0.down) (by decide))

def ds6_211 : List ℕ := [4, 12, 31, 6, 9, 11, 13, 14, 15, 17, 26, 32, 33, 36, 38, 44, 49, 51, 1, 2, 3, 5, 7, 8, 10, 16, 20, 21, 22, 24, 25, 27, 28, 30, 34, 35, 37, 39, 41, 43, 45, 47, 50, 52, 18, 23, 29, 42, 46, 40, 48, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_211_0 : PLift (chk 281 2000 211 17 105 4 ds6_211 0 52 = true) := ⟨by decide +kernel⟩
def g6_211 : PLift (gok 281 2000 211 17 105 = true ∧ dok 105 ds6_211 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_211 : POK 6 281 2000 211 :=
  pok (n := 281) (d := 2000) (p := 211) (g := 17) (h := 105) (K := 4) (ds := ds6_211) (by decide) g6_211.down.1 g6_211.down.2
    (Wk.done (Wk.next 52 (Wk.start _ _ _ _ _ _ _) c6_211_0.down) (by decide))

def ds6_227 : List ℕ := [23, 1, 15, 48, 7, 13, 27, 28, 51, 53, 3, 4, 6, 9, 11, 16, 17, 18, 20, 21, 24, 29, 32, 34, 36, 39, 43, 44, 46, 47, 49, 52, 54, 55, 56, 2, 5, 8, 12, 14, 19, 22, 25, 26, 31, 35, 38, 41, 42, 45, 10, 30, 33, 37, 40, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_227_0 : PLift (chk 281 2000 227 13 113 4 ds6_227 0 56 = true) := ⟨by decide +kernel⟩
def g6_227 : PLift (gok 281 2000 227 13 113 = true ∧ dok 113 ds6_227 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_227 : POK 6 281 2000 227 :=
  pok (n := 281) (d := 2000) (p := 227) (g := 13) (h := 113) (K := 4) (ds := ds6_227) (by decide) g6_227.down.1 g6_227.down.2
    (Wk.done (Wk.next 56 (Wk.start _ _ _ _ _ _ _) c6_227_0.down) (by decide))

def ds6_241 : List ℕ := [12, 18, 52, 38, 1, 14, 15, 19, 20, 21, 23, 27, 29, 42, 43, 44, 47, 49, 59, 60, 2, 3, 5, 6, 7, 9, 10, 11, 13, 16, 17, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 39, 41, 45, 46, 48, 51, 55, 56, 57, 4, 32, 53, 54, 8, 40, 58, 30, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6_241_0 : PLift (chk 281 2000 241 7 120 4 ds6_241 0 60 = true) := ⟨by decide +kernel⟩
def g6_241 : PLift (gok 281 2000 241 7 120 = true ∧ dok 120 ds6_241 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_241 : POK 6 281 2000 241 :=
  pok (n := 281) (d := 2000) (p := 241) (g := 7) (h := 120) (K := 4) (ds := ds6_241) (by decide) g6_241.down.1 g6_241.down.2
    (Wk.done (Wk.next 60 (Wk.start _ _ _ _ _ _ _) c6_241_0.down) (by decide))

def ds7_97 : List ℕ := [1, 8, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 21, 23, 24, 10, 12, 16, 18, 19, 20, 22, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_97_0 : PLift (chk 49 400 97 7 48 5 ds7_97 0 24 = true) := ⟨by decide +kernel⟩
def g7_97 : PLift (gok 49 400 97 7 48 = true ∧ dok 48 ds7_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_97 : POK 7 49 400 97 :=
  pok (n := 49) (d := 400) (p := 97) (g := 7) (h := 48) (K := 5) (ds := ds7_97) (by decide) g7_97.down.1 g7_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) c7_97_0.down) (by decide))

def ds7_113 : List ℕ := [16, 5, 7, 9, 11, 12, 18, 19, 20, 24, 28, 2, 3, 6, 8, 10, 13, 15, 17, 21, 22, 25, 26, 1, 14, 23, 27, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_113_0 : PLift (chk 49 400 113 10 56 5 ds7_113 0 28 = true) := ⟨by decide +kernel⟩
def g7_113 : PLift (gok 49 400 113 10 56 = true ∧ dok 56 ds7_113 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_113 : POK 7 49 400 113 :=
  pok (n := 49) (d := 400) (p := 113) (g := 10) (h := 56) (K := 5) (ds := ds7_113) (by decide) g7_113.down.1 g7_113.down.2
    (Wk.done (Wk.next 28 (Wk.start _ _ _ _ _ _ _) c7_113_0.down) (by decide))

def ds7_137 : List ℕ := [11, 26, 3, 4, 5, 6, 7, 8, 13, 16, 18, 21, 25, 27, 28, 30, 31, 32, 2, 12, 14, 15, 17, 19, 20, 22, 23, 24, 29, 33, 34, 1, 9, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_137_0 : PLift (chk 49 400 137 3 68 5 ds7_137 0 34 = true) := ⟨by decide +kernel⟩
def g7_137 : PLift (gok 49 400 137 3 68 = true ∧ dok 68 ds7_137 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_137 : POK 7 49 400 137 :=
  pok (n := 49) (d := 400) (p := 137) (g := 3) (h := 68) (K := 5) (ds := ds7_137) (by decide) g7_137.down.1 g7_137.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) c7_137_0.down) (by decide))

def ds7_149 : List ℕ := [6, 5, 7, 14, 17, 21, 29, 30, 2, 3, 4, 8, 9, 10, 11, 15, 16, 18, 19, 20, 22, 28, 31, 32, 33, 34, 36, 37, 23, 24, 25, 27, 35, 12, 13, 26, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_149_0 : PLift (chk 49 400 149 2 74 5 ds7_149 0 37 = true) := ⟨by decide +kernel⟩
def g7_149 : PLift (gok 49 400 149 2 74 = true ∧ dok 74 ds7_149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_149 : POK 7 49 400 149 :=
  pok (n := 49) (d := 400) (p := 149) (g := 2) (h := 74) (K := 5) (ds := ds7_149) (by decide) g7_149.down.1 g7_149.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) c7_149_0.down) (by decide))

def ds7_151 : List ℕ := [34, 6, 9, 20, 22, 23, 26, 31, 37, 1, 2, 4, 5, 7, 8, 10, 13, 14, 15, 17, 18, 19, 21, 25, 29, 30, 32, 33, 36, 3, 11, 16, 27, 12, 24, 28, 35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_151_0 : PLift (chk 49 400 151 14 75 5 ds7_151 0 37 = true) := ⟨by decide +kernel⟩
def g7_151 : PLift (gok 49 400 151 14 75 = true ∧ dok 75 ds7_151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_151 : POK 7 49 400 151 :=
  pok (n := 49) (d := 400) (p := 151) (g := 14) (h := 75) (K := 5) (ds := ds7_151) (by decide) g7_151.down.1 g7_151.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) c7_151_0.down) (by decide))

def ds7_157 : List ℕ := [21, 11, 20, 23, 33, 35, 3, 7, 8, 12, 13, 14, 15, 16, 17, 18, 26, 27, 29, 30, 32, 39, 1, 2, 4, 5, 6, 19, 22, 24, 28, 31, 36, 37, 38, 10, 25, 34, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_157_0 : PLift (chk 49 400 157 18 78 5 ds7_157 0 39 = true) := ⟨by decide +kernel⟩
def g7_157 : PLift (gok 49 400 157 18 78 = true ∧ dok 78 ds7_157 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_157 : POK 7 49 400 157 :=
  pok (n := 49) (d := 400) (p := 157) (g := 18) (h := 78) (K := 5) (ds := ds7_157) (by decide) g7_157.down.1 g7_157.down.2
    (Wk.done (Wk.next 39 (Wk.start _ _ _ _ _ _ _) c7_157_0.down) (by decide))

def ds7_163 : List ℕ := [1, 9, 12, 22, 31, 33, 3, 4, 6, 7, 8, 11, 13, 14, 16, 17, 18, 19, 20, 24, 26, 27, 29, 30, 32, 36, 37, 39, 40, 2, 15, 21, 23, 25, 34, 35, 5, 28, 38, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_163_0 : PLift (chk 49 400 163 7 81 5 ds7_163 0 40 = true) := ⟨by decide +kernel⟩
def g7_163 : PLift (gok 49 400 163 7 81 = true ∧ dok 81 ds7_163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_163 : POK 7 49 400 163 :=
  pok (n := 49) (d := 400) (p := 163) (g := 7) (h := 81) (K := 5) (ds := ds7_163) (by decide) g7_163.down.1 g7_163.down.2
    (Wk.done (Wk.next 40 (Wk.start _ _ _ _ _ _ _) c7_163_0.down) (by decide))

def ds7_167 : List ℕ := [4, 25, 35, 1, 2, 7, 10, 11, 13, 16, 17, 20, 22, 23, 24, 26, 27, 29, 32, 34, 41, 3, 5, 8, 9, 14, 15, 18, 19, 21, 28, 30, 33, 36, 40, 6, 12, 37, 38, 39, 31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_167_0 : PLift (chk 49 400 167 15 83 5 ds7_167 0 41 = true) := ⟨by decide +kernel⟩
def g7_167 : PLift (gok 49 400 167 15 83 = true ∧ dok 83 ds7_167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_167 : POK 7 49 400 167 :=
  pok (n := 49) (d := 400) (p := 167) (g := 15) (h := 83) (K := 5) (ds := ds7_167) (by decide) g7_167.down.1 g7_167.down.2
    (Wk.done (Wk.next 41 (Wk.start _ _ _ _ _ _ _) c7_167_0.down) (by decide))

def ds7_173 : List ℕ := [12, 29, 34, 6, 7, 8, 9, 10, 11, 20, 39, 40, 42, 43, 3, 4, 5, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 28, 30, 31, 32, 33, 38, 41, 24, 25, 37, 1, 2, 36, 35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_173_0 : PLift (chk 49 400 173 3 86 5 ds7_173 0 43 = true) := ⟨by decide +kernel⟩
def g7_173 : PLift (gok 49 400 173 3 86 = true ∧ dok 86 ds7_173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_173 : POK 7 49 400 173 :=
  pok (n := 49) (d := 400) (p := 173) (g := 3) (h := 86) (K := 5) (ds := ds7_173) (by decide) g7_173.down.1 g7_173.down.2
    (Wk.done (Wk.next 43 (Wk.start _ _ _ _ _ _ _) c7_173_0.down) (by decide))

def ds7_179 : List ℕ := [31, 42, 43, 2, 3, 7, 9, 10, 18, 21, 24, 26, 27, 28, 30, 36, 37, 40, 41, 1, 4, 5, 8, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 29, 32, 34, 35, 38, 44, 39, 19, 25, 33, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_179_0 : PLift (chk 49 400 179 11 89 5 ds7_179 0 44 = true) := ⟨by decide +kernel⟩
def g7_179 : PLift (gok 49 400 179 11 89 = true ∧ dok 89 ds7_179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_179 : POK 7 49 400 179 :=
  pok (n := 49) (d := 400) (p := 179) (g := 11) (h := 89) (K := 5) (ds := ds7_179) (by decide) g7_179.down.1 g7_179.down.2
    (Wk.done (Wk.next 44 (Wk.start _ _ _ _ _ _ _) c7_179_0.down) (by decide))

def ds7_181 : List ℕ := [3, 15, 2, 4, 6, 10, 17, 22, 25, 34, 1, 7, 9, 14, 18, 20, 21, 23, 26, 27, 28, 30, 31, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 5, 8, 11, 12, 24, 29, 45, 13, 16, 32, 35, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_181_0 : PLift (chk 49 400 181 21 90 5 ds7_181 0 45 = true) := ⟨by decide +kernel⟩
def g7_181 : PLift (gok 49 400 181 21 90 = true ∧ dok 90 ds7_181 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_181 : POK 7 49 400 181 :=
  pok (n := 49) (d := 400) (p := 181) (g := 21) (h := 90) (K := 5) (ds := ds7_181) (by decide) g7_181.down.1 g7_181.down.2
    (Wk.done (Wk.next 45 (Wk.start _ _ _ _ _ _ _) c7_181_0.down) (by decide))

def ds7_191 : List ℕ := [15, 38, 3, 12, 25, 33, 34, 2, 4, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 20, 28, 29, 30, 31, 35, 39, 40, 41, 44, 1, 5, 11, 13, 23, 24, 26, 27, 32, 42, 43, 45, 46, 21, 36, 37, 47, 22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_191_0 : PLift (chk 49 400 191 21 95 5 ds7_191 0 47 = true) := ⟨by decide +kernel⟩
def g7_191 : PLift (gok 49 400 191 21 95 = true ∧ dok 95 ds7_191 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_191 : POK 7 49 400 191 :=
  pok (n := 49) (d := 400) (p := 191) (g := 21) (h := 95) (K := 5) (ds := ds7_191) (by decide) g7_191.down.1 g7_191.down.2
    (Wk.done (Wk.next 47 (Wk.start _ _ _ _ _ _ _) c7_191_0.down) (by decide))

def ds7_193 : List ℕ := [8, 46, 11, 15, 18, 21, 25, 30, 47, 48, 2, 6, 9, 13, 16, 19, 20, 22, 23, 28, 29, 31, 32, 35, 38, 40, 41, 42, 44, 45, 3, 4, 5, 7, 12, 14, 17, 27, 33, 34, 37, 39, 43, 1, 24, 26, 36, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_193_0 : PLift (chk 49 400 193 10 96 5 ds7_193 0 48 = true) := ⟨by decide +kernel⟩
def g7_193 : PLift (gok 49 400 193 10 96 = true ∧ dok 96 ds7_193 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_193 : POK 7 49 400 193 :=
  pok (n := 49) (d := 400) (p := 193) (g := 10) (h := 96) (K := 5) (ds := ds7_193) (by decide) g7_193.down.1 g7_193.down.2
    (Wk.done (Wk.next 48 (Wk.start _ _ _ _ _ _ _) c7_193_0.down) (by decide))

def ds7_197 : List ℕ := [16, 2, 3, 8, 17, 28, 36, 49, 7, 11, 21, 22, 25, 26, 29, 34, 39, 40, 41, 46, 47, 1, 4, 6, 9, 12, 13, 14, 15, 18, 19, 20, 24, 27, 31, 32, 35, 37, 42, 43, 44, 48, 10, 23, 30, 45, 5, 38, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_197_0 : PLift (chk 49 400 197 8 98 5 ds7_197 0 49 = true) := ⟨by decide +kernel⟩
def g7_197 : PLift (gok 49 400 197 8 98 = true ∧ dok 98 ds7_197 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_197 : POK 7 49 400 197 :=
  pok (n := 49) (d := 400) (p := 197) (g := 8) (h := 98) (K := 5) (ds := ds7_197) (by decide) g7_197.down.1 g7_197.down.2
    (Wk.done (Wk.next 49 (Wk.start _ _ _ _ _ _ _) c7_197_0.down) (by decide))

def ds7_199 : List ℕ := [5, 8, 14, 17, 18, 29, 30, 46, 2, 4, 6, 7, 15, 20, 21, 28, 31, 33, 34, 36, 37, 40, 47, 49, 9, 10, 11, 19, 22, 23, 24, 25, 26, 27, 35, 38, 39, 41, 42, 44, 48, 1, 12, 32, 43, 45, 3, 16, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_199_0 : PLift (chk 49 400 199 34 99 5 ds7_199 0 49 = true) := ⟨by decide +kernel⟩
def g7_199 : PLift (gok 49 400 199 34 99 = true ∧ dok 99 ds7_199 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_199 : POK 7 49 400 199 :=
  pok (n := 49) (d := 400) (p := 199) (g := 34) (h := 99) (K := 5) (ds := ds7_199) (by decide) g7_199.down.1 g7_199.down.2
    (Wk.done (Wk.next 49 (Wk.start _ _ _ _ _ _ _) c7_199_0.down) (by decide))

def ds7_211 : List ℕ := [16, 4, 35, 2, 3, 6, 9, 10, 11, 12, 13, 21, 29, 31, 32, 34, 37, 39, 45, 48, 51, 52, 1, 5, 8, 15, 17, 18, 20, 22, 24, 25, 26, 27, 28, 30, 36, 38, 40, 41, 43, 44, 47, 49, 50, 7, 14, 33, 46, 23, 42, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_211_0 : PLift (chk 49 400 211 17 105 5 ds7_211 0 52 = true) := ⟨by decide +kernel⟩
def g7_211 : PLift (gok 49 400 211 17 105 = true ∧ dok 105 ds7_211 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_211 : POK 7 49 400 211 :=
  pok (n := 49) (d := 400) (p := 211) (g := 17) (h := 105) (K := 5) (ds := ds7_211) (by decide) g7_211.down.1 g7_211.down.2
    (Wk.done (Wk.next 52 (Wk.start _ _ _ _ _ _ _) c7_211_0.down) (by decide))

def ds7_223 : List ℕ := [51, 6, 17, 1, 4, 11, 37, 38, 39, 46, 48, 53, 8, 16, 18, 19, 21, 24, 26, 27, 28, 29, 31, 34, 36, 41, 42, 44, 47, 49, 50, 55, 3, 9, 14, 15, 20, 22, 23, 25, 30, 32, 33, 35, 40, 43, 45, 52, 54, 2, 13, 5, 7, 10, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_223_0 : PLift (chk 49 400 223 5 111 5 ds7_223 0 55 = true) := ⟨by decide +kernel⟩
def g7_223 : PLift (gok 49 400 223 5 111 = true ∧ dok 111 ds7_223 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_223 : POK 7 49 400 223 :=
  pok (n := 49) (d := 400) (p := 223) (g := 5) (h := 111) (K := 5) (ds := ds7_223) (by decide) g7_223.down.1 g7_223.down.2
    (Wk.done (Wk.next 55 (Wk.start _ _ _ _ _ _ _) c7_223_0.down) (by decide))

def ds7_227 : List ℕ := [24, 19, 22, 14, 26, 28, 34, 36, 39, 41, 51, 1, 2, 3, 5, 6, 10, 11, 13, 18, 20, 21, 23, 25, 27, 29, 32, 33, 35, 37, 40, 44, 48, 49, 52, 54, 55, 56, 8, 9, 12, 16, 17, 30, 31, 42, 43, 45, 46, 47, 50, 4, 7, 15, 53, 38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_227_0 : PLift (chk 49 400 227 8 113 5 ds7_227 0 56 = true) := ⟨by decide +kernel⟩
def g7_227 : PLift (gok 49 400 227 8 113 = true ∧ dok 113 ds7_227 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_227 : POK 7 49 400 227 :=
  pok (n := 49) (d := 400) (p := 227) (g := 8) (h := 113) (K := 5) (ds := ds7_227) (by decide) g7_227.down.1 g7_227.down.2
    (Wk.done (Wk.next 56 (Wk.start _ _ _ _ _ _ _) c7_227_0.down) (by decide))

def ds7_233 : List ℕ := [26, 39, 14, 23, 25, 32, 42, 2, 5, 7, 8, 10, 12, 15, 17, 19, 21, 22, 28, 29, 31, 34, 36, 38, 40, 43, 44, 54, 56, 58, 1, 3, 4, 6, 11, 13, 16, 20, 24, 27, 30, 33, 35, 37, 41, 46, 47, 49, 50, 51, 52, 53, 55, 45, 9, 18, 57, 48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_233_0 : PLift (chk 49 400 233 17 116 5 ds7_233 0 58 = true) := ⟨by decide +kernel⟩
def g7_233 : PLift (gok 49 400 233 17 116 = true ∧ dok 116 ds7_233 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_233 : POK 7 49 400 233 :=
  pok (n := 49) (d := 400) (p := 233) (g := 17) (h := 116) (K := 5) (ds := ds7_233) (by decide) g7_233.down.1 g7_233.down.2
    (Wk.done (Wk.next 58 (Wk.start _ _ _ _ _ _ _) c7_233_0.down) (by decide))

def ds7_241 : List ℕ := [12, 31, 40, 42, 44, 50, 52, 1, 3, 9, 17, 21, 23, 25, 30, 33, 35, 41, 57, 60, 5, 7, 11, 13, 15, 16, 18, 19, 20, 22, 24, 26, 27, 28, 29, 34, 36, 37, 38, 39, 43, 46, 47, 48, 49, 51, 54, 55, 56, 58, 59, 6, 14, 32, 45, 53, 2, 4, 8, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_241_0 : PLift (chk 49 400 241 31 120 5 ds7_241 0 60 = true) := ⟨by decide +kernel⟩
def g7_241 : PLift (gok 49 400 241 31 120 = true ∧ dok 120 ds7_241 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_241 : POK 7 49 400 241 :=
  pok (n := 49) (d := 400) (p := 241) (g := 31) (h := 120) (K := 5) (ds := ds7_241) (by decide) g7_241.down.1 g7_241.down.2
    (Wk.done (Wk.next 60 (Wk.start _ _ _ _ _ _ _) c7_241_0.down) (by decide))

def ds7_251 : List ℕ := [2, 1, 13, 5, 11, 19, 20, 21, 29, 33, 34, 37, 40, 44, 45, 49, 50, 54, 60, 61, 4, 6, 7, 8, 9, 12, 14, 17, 18, 22, 23, 24, 25, 27, 28, 30, 35, 36, 39, 41, 43, 46, 47, 52, 53, 55, 56, 57, 58, 62, 3, 26, 38, 42, 48, 51, 59, 10, 32, 16, 31, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_251_0 : PLift (chk 49 400 251 6 125 5 ds7_251 0 62 = true) := ⟨by decide +kernel⟩
def g7_251 : PLift (gok 49 400 251 6 125 = true ∧ dok 125 ds7_251 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_251 : POK 7 49 400 251 :=
  pok (n := 49) (d := 400) (p := 251) (g := 6) (h := 125) (K := 5) (ds := ds7_251) (by decide) g7_251.down.1 g7_251.down.2
    (Wk.done (Wk.next 62 (Wk.start _ _ _ _ _ _ _) c7_251_0.down) (by decide))

def ds7_269 : List ℕ := [1, 8, 34, 3, 18, 20, 23, 25, 67, 6, 9, 10, 12, 13, 15, 19, 21, 26, 28, 31, 32, 35, 37, 38, 39, 40, 42, 44, 46, 49, 50, 51, 53, 56, 59, 60, 61, 64, 66, 2, 4, 5, 14, 16, 17, 22, 24, 27, 29, 30, 33, 36, 43, 45, 47, 54, 55, 57, 58, 62, 63, 65, 52, 11, 41, 48, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_269_0 : PLift (chk 49 400 269 7 134 5 ds7_269 0 67 = true) := ⟨by decide +kernel⟩
def g7_269 : PLift (gok 49 400 269 7 134 = true ∧ dok 134 ds7_269 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_269 : POK 7 49 400 269 :=
  pok (n := 49) (d := 400) (p := 269) (g := 7) (h := 134) (K := 5) (ds := ds7_269) (by decide) g7_269.down.1 g7_269.down.2
    (Wk.done (Wk.next 67 (Wk.start _ _ _ _ _ _ _) c7_269_0.down) (by decide))

def ds7_277 : List ℕ := [16, 1, 7, 13, 18, 47, 56, 57, 58, 67, 5, 6, 20, 24, 26, 27, 28, 32, 36, 38, 41, 43, 48, 50, 51, 55, 59, 62, 2, 3, 4, 8, 9, 12, 15, 17, 19, 21, 22, 23, 29, 30, 31, 33, 34, 35, 37, 39, 40, 42, 44, 45, 46, 52, 53, 54, 60, 61, 66, 69, 10, 14, 25, 49, 65, 68, 11, 64, 63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7_277_0 : PLift (chk 49 400 277 6 138 5 ds7_277 0 69 = true) := ⟨by decide +kernel⟩
def g7_277 : PLift (gok 49 400 277 6 138 = true ∧ dok 138 ds7_277 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_277 : POK 7 49 400 277 :=
  pok (n := 49) (d := 400) (p := 277) (g := 6) (h := 138) (K := 5) (ds := ds7_277) (by decide) g7_277.down.1 g7_277.down.2
    (Wk.done (Wk.next 69 (Wk.start _ _ _ _ _ _ _) c7_277_0.down) (by decide))

/-! ### The ladder: three to seven speeds -/

theorem L3 : LR 3 (((6 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) := by
  refine step (ℓ := 6) (δ₁ := 1 / 3) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3]
    [29, 37] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact p3_29
    · exact p3_37

theorem L4 : LR 4 (((49 : ℕ) : ℝ) / ((250 : ℕ) : ℝ)) := by
  refine step (ℓ := 12) (δ₁ := 6 / 25) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3, 5]
    [61, 71, 83, 101, 107] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact p4_61
    · exact p4_71
    · exact p4_83
    · exact p4_101
    · exact p4_107

theorem L5 : LR 5 (((4 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) := by
  refine step (ℓ := 14) (δ₁ := 49 / 250) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3, 5]
    [31, 37, 53, 59, 61, 67, 73, 79, 97, 103] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p5_31
    · exact p5_37
    · exact p5_53
    · exact p5_59
    · exact p5_61
    · exact p5_67
    · exact p5_73
    · exact p5_79
    · exact p5_97
    · exact p5_103

theorem L6 : LR 6 (((281 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ)) := by
  refine step (ℓ := 26) (δ₁ := 4 / 25) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3, 5, 7]
    [71, 113, 127, 149, 151, 163, 167, 173, 179, 181, 191, 197, 199, 211, 227, 241] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p6_71
    · exact p6_113
    · exact p6_127
    · exact p6_149
    · exact p6_151
    · exact p6_163
    · exact p6_167
    · exact p6_173
    · exact p6_179
    · exact p6_181
    · exact p6_191
    · exact p6_197
    · exact p6_199
    · exact p6_211
    · exact p6_227
    · exact p6_241

theorem L7 : LR 7 (((49 : ℕ) : ℝ) / ((400 : ℕ) : ℝ)) := by
  refine step (ℓ := 28) (δ₁ := 281 / 2000) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [8, 3, 5, 7]
    [97, 113, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 241, 251, 269, 277] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
    · exact L6.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p7_97
    · exact p7_113
    · exact p7_137
    · exact p7_149
    · exact p7_151
    · exact p7_157
    · exact p7_163
    · exact p7_167
    · exact p7_173
    · exact p7_179
    · exact p7_181
    · exact p7_191
    · exact p7_193
    · exact p7_197
    · exact p7_199
    · exact p7_211
    · exact p7_223
    · exact p7_227
    · exact p7_233
    · exact p7_241
    · exact p7_251
    · exact p7_269
    · exact p7_277

/-! ### From real times to rational times -/

theorem exists_rat_of_exists_real {k D : ℕ} (hk : 0 < k) (hD : 2 ≤ D)
    (w : Fin k → ℕ) (hw : ∀ i : Fin k, 0 < w i)
    (hreal : ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ)) :
    ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin k, q ≤ D * ((a * w i) % q) ∧ D * ((a * w i) % q) ≤ (D - 1) * q := by
  obtain ⟨t, ht0, ht⟩ := hreal
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1D_le_half : (1 : ℝ) / (D : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hD2
  let n : Fin k → ℕ := fun i => ⌊t * (w i : ℝ)⌋₊
  have hn_bounds : ∀ i : Fin k,
      (n i : ℝ) + 1 / (D : ℝ) ≤ t * (w i : ℝ) ∧ t * (w i : ℝ) ≤ (n i : ℝ) + 1 - 1 / (D : ℝ) := by
    intro i
    have hnonneg : 0 ≤ t * (w i : ℝ) := mul_nonneg ht0 (Nat.cast_nonneg _)
    have hlo_f : (n i : ℝ) ≤ t * (w i : ℝ) := Nat.floor_le hnonneg
    have hhi_f : t * (w i : ℝ) < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdist_i : 1 / (D : ℝ) ≤ dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := ht i
    rcases lt_or_ge (t * (w i : ℝ)) ((n i : ℝ) + 1 / 2) with hlt_half | hge_half
    · have hsub_lt : |t * (w i : ℝ) - (n i : ℝ)| < 1 / 2 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hmk_eq : ((t * (w i : ℝ) : ℝ) : UnitAddCircle) =
          (((t * (w i : ℝ) - (n i : ℝ)) : ℝ) : UnitAddCircle) := by
        have hadd : t * (w i : ℝ) = (t * (w i : ℝ) - (n i : ℝ)) + (((n i : ℤ) : ℝ)) := by
          push_cast; ring
        conv_lhs => rw [hadd]
        rw [QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
      rw [hmk_eq, unitAddCircle_dist_eq_abs_of_lt_half hsub_lt, abs_of_nonneg (by linarith)] at hdist_i
      exact ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hge_half with heq_half | hgt_half
      · exact ⟨by linarith, by linarith⟩
      · have hsub_lt : |t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)| < 1 / 2 := by
          push_cast; rw [abs_of_neg (by linarith)]; linarith
        have hmk_eq : ((t * (w i : ℝ) : ℝ) : UnitAddCircle) =
            (((t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)) : ℝ) : UnitAddCircle) := by
          have hadd : t * (w i : ℝ) =
              (t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)) + ((((n i + 1 : ℕ) : ℤ) : ℝ)) := by
            push_cast; ring
          conv_lhs => rw [hadd]
          rw [QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
        rw [hmk_eq, unitAddCircle_dist_eq_abs_of_lt_half hsub_lt] at hdist_i
        have habs_val : |t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)| = ((n i : ℝ) + 1) - t * (w i : ℝ) := by
          push_cast; rw [abs_of_neg (by linarith)]; ring
        rw [habs_val] at hdist_i
        exact ⟨by linarith, by linarith⟩
  let L : Fin k → ℝ := fun i => ((D * n i + 1 : ℕ) : ℝ) / ((D * w i : ℕ) : ℝ)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ L hne
  let a : ℕ := D * n i₀ + 1
  let q : ℕ := D * w i₀
  have hq_pos : 0 < q := Nat.mul_pos (by omega) (hw i₀)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hLi₀_le_t : (a : ℝ) / (q : ℝ) ≤ t := by
    have h1 := (hn_bounds i₀).1
    have hwi₀ : (0 : ℝ) < (w i₀ : ℝ) := Nat.cast_pos.mpr (hw i₀)
    have hDwi₀ : (0 : ℝ) < (D : ℝ) * (w i₀ : ℝ) := by positivity
    have hmul : (D : ℝ) * ((n i₀ : ℝ) + 1 / (D : ℝ)) ≤ (D : ℝ) * (t * (w i₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hD_pos.le
    have hlhs : (D : ℝ) * ((n i₀ : ℝ) + 1 / (D : ℝ)) = (a : ℝ) := by
      dsimp [a]; push_cast; field_simp [ne_of_gt hD_pos]
    have hq_cast : (q : ℝ) = (D : ℝ) * (w i₀ : ℝ) := by dsimp [q]; push_cast; rfl
    rw [div_le_iff₀ hq_rpos, hq_cast]
    linarith
  refine ⟨a, q, hq_pos, fun i => ?_⟩
  have hwi_pos : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
  have hDwi_pos : (0 : ℝ) < ((D * w i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (hw i))
  have hL_le : L i ≤ (a : ℝ) / (q : ℝ) := hi₀_max i (Finset.mem_univ i)
  have hR_ge : (a : ℝ) / (q : ℝ) ≤ ((D * n i + (D - 1) : ℕ) : ℝ) / ((D * w i : ℕ) : ℝ) := by
    have h2 := (hn_bounds i).2
    have hmul : (D : ℝ) * (t * (w i : ℝ)) ≤ (D : ℝ) * ((n i : ℝ) + 1 - 1 / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 hD_pos.le
    have hrhs : (D : ℝ) * ((n i : ℝ) + 1 - 1 / (D : ℝ)) = ((D * n i + (D - 1) : ℕ) : ℝ) := by
      have hDsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      push_cast; rw [hDsub]; field_simp [ne_of_gt hD_pos]; ring
    have hDwi_eq : ((D * w i : ℕ) : ℝ) = (D : ℝ) * (w i : ℝ) := by push_cast; rfl
    have ht_le : t ≤ ((D * n i + (D - 1) : ℕ) : ℝ) / ((D * w i : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDwi_pos, hDwi_eq]; linarith
    exact le_trans hLi₀_le_t ht_le
  have hlo_real : ((D * n i + 1 : ℕ) : ℝ) * (q : ℝ) ≤ (a : ℝ) * ((D * w i : ℕ) : ℝ) :=
    (div_le_div_iff₀ hDwi_pos hq_rpos).mp hL_le
  have hhi_real : (a : ℝ) * ((D * w i : ℕ) : ℝ) ≤ ((D * n i + (D - 1) : ℕ) : ℝ) * (q : ℝ) :=
    (div_le_div_iff₀ hq_rpos hDwi_pos).mp hR_ge
  have hlo_nat : (D * n i + 1) * q ≤ a * (D * w i) := by exact_mod_cast hlo_real
  have hhi_nat : a * (D * w i) ≤ (D * n i + (D - 1)) * q := by exact_mod_cast hhi_real
  have hD1 : (D - 1) + 1 = D := by omega
  have hlo_nat' : D * (q * n i) + q ≤ D * (a * w i) := by
    have h1 : a * (D * w i) = D * (a * w i) := by ring
    have h2 : (D * n i + 1) * q = D * (q * n i) + q := by ring
    omega
  have hhi_nat' : D * (a * w i) + q ≤ D * (q * (n i + 1)) := by
    have h1 : a * (D * w i) = D * (a * w i) := by ring
    have h2 : (D * n i + (D - 1)) * q + q = D * (q * (n i + 1)) := by
      calc (D * n i + (D - 1)) * q + q = (D * n i + ((D - 1) + 1)) * q := by ring
        _ = (D * n i + D) * q := by rw [hD1]
        _ = D * (q * (n i + 1)) := by ring
    omega
  have hge_qn : q * n i ≤ a * w i := by nlinarith
  have hlt_qn1 : a * w i < q * (n i + 1) := by nlinarith
  have hmod_eq : (a * w i) % q = a * w i - q * n i := by
    have hsplit : a * w i = (a * w i - q * n i) + q * n i := (Nat.sub_add_cancel hge_qn).symm
    have hq_succ : q * (n i + 1) = q * n i + q := by ring
    have hsub_lt : a * w i - q * n i < q := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
  rw [hmod_eq]
  have hmul_sub : D * (a * w i - q * n i) = D * (a * w i) - D * (q * n i) := Nat.mul_sub_left_distrib _ _ _
  rw [hmul_sub]
  have hge_Dqn : D * (q * n i) ≤ D * (a * w i) := Nat.mul_le_mul_left D hge_qn
  have hsub_eq : D * (q * (n i + 1)) = D * (q * n i) + (D - 1) * q + q := by
    calc D * (q * (n i + 1)) = D * (q * n i) + ((D - 1) + 1) * q := by rw [hD1]; ring
      _ = D * (q * n i) + (D - 1) * q + q := by ring
  constructor <;> omega

/-! ### How many speeds are divisible by 3 and by 9 -/

/-- If the speeds in `S` are multiples of `D` and `|S|` speeds always have a time with separation `1/9`, then one of the
`D` shifts of that time serves all eight speeds, provided the other speeds spoil fewer than `D` shifts. -/
theorem shift_time {D m b : ℕ} (hD : 0 < D) (w : Fin 8 → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w)
    (S : Finset (Fin 8)) (hS : ∀ i ∈ S, D ∣ w i) (hm : S.card = m) (hLR : LR m (1 / 9))
    (hb : ∀ t : ℝ, ∀ i ∉ S, (Finset.univ.filter (fun j : Fin D =>
      ¬ (dist (((t + (j.val : ℝ)) / (D : ℝ) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9))).card ≤ b)
    (hlt : (8 - m) * b < D) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 8, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9 := by
  let emb := S.orderEmbOfFin hm
  let u : Fin m → ℕ := fun l => w (emb l) / D
  have hu_mul : ∀ l, D * u l = w (emb l) := fun l =>
    Nat.mul_div_cancel' (hS _ (Finset.orderEmbOfFin_mem S hm l))
  have hu_pos : ∀ l, 0 < u l := by
    intro l
    rcases Nat.eq_zero_or_pos (u l) with h0 | hpos
    · exact absurd (hw (emb l)) (by rw [← hu_mul l, h0, mul_zero]; exact lt_irrefl 0)
    · exact hpos
  have hu_mono : StrictMono u := fun l₁ l₂ hl =>
    lt_of_mul_lt_mul_left' (by rw [hu_mul l₁, hu_mul l₂]; exact hmono (emb.strictMono hl))
  obtain ⟨t, ht0, ht⟩ := hLR u hu_pos hu_mono
  let bad : Fin 8 → Finset (Fin D) := fun i => Finset.univ.filter (fun j : Fin D =>
    ¬ (dist (((t + (j.val : ℝ)) / (D : ℝ) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9))
  have hSc : Sᶜ.card = 8 - m := by rw [Finset.card_compl, Fintype.card_fin, hm]
  have hun : (Sᶜ.biUnion bad).card < D := by
    calc (Sᶜ.biUnion bad).card ≤ ∑ i ∈ Sᶜ, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Sᶜ, b := Finset.sum_le_sum fun i hi => hb t i (Finset.mem_compl.mp hi)
      _ = (8 - m) * b := by rw [Finset.sum_const, hSc, smul_eq_mul]
      _ < D := hlt
  obtain ⟨j, hj⟩ : ∃ j : Fin D, j ∉ Sᶜ.biUnion bad := by
    by_contra h
    push Not at h
    have h1 : Sᶜ.biUnion bad = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [h1, Finset.card_univ, Fintype.card_fin] at hun
    exact lt_irrefl _ hun
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨(t + (j.val : ℝ)) / D, by positivity, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have hr : Set.range emb = (S : Set (Fin 8)) := Finset.range_orderEmbOfFin S hm
    obtain ⟨l, hl⟩ : i ∈ Set.range emb := by rw [hr]; exact hi
    have hwi : (w i : ℝ) = D * (u l : ℝ) := by rw [← hl]; exact_mod_cast (hu_mul l).symm
    have hmul : (t + (j.val : ℝ)) / D * (w i : ℝ) = t * (u l : ℝ) + (((j.val * u l : ℕ) : ℤ) : ℝ) := by
      rw [hwi]; push_cast; field_simp
    rw [hmul, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
    exact ht l
  · by_contra hbad
    exact hj (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_compl.mpr hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩⟩)

/-- A speed that is not a multiple of 3 spoils at most one of three shifts by `1/3`. -/
theorem bad_three (t : ℝ) (v : ℕ) (hv : ¬ 3 ∣ v) : (Finset.univ.filter (fun j : Fin 3 =>
    ¬ (dist (((t + (j.val : ℝ)) / ((3 : ℕ) : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9))).card ≤ 1 := by
  rw [Finset.card_le_one]
  have key : ∀ a b : Fin 3, a < b →
      ¬ (dist (((t + (a.val : ℝ)) / ((3 : ℕ) : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9) →
      ¬ (dist (((t + (b.val : ℝ)) / ((3 : ℕ) : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9) → False := by
    intro a b hab ha hb
    rw [not_le] at ha hb
    have hab' : a.val < b.val := hab
    have hb3 := b.isLt
    obtain ⟨c, hc⟩ : ∃ c, b.val = a.val + c := ⟨b.val - a.val, by omega⟩
    have hnd : ¬ 3 ∣ c * v := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · have := Nat.le_of_dvd (by omega) h; omega
      · exact hv h
    have hq := Nat.div_add_mod (c * v) 3
    have hr := Nat.mod_lt (c * v) (show 0 < 3 by decide)
    have hr0 : c * v % 3 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    generalize c * v / 3 = q at hq
    generalize c * v % 3 = r at hq hr hr0
    have hqR : (3 : ℝ) * q + r = c * v := by exact_mod_cast hq
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have h2 : (r : ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
    have hdiff : (t + (b.val : ℝ)) / ((3 : ℕ) : ℝ) * (v : ℝ) =
        (t + (a.val : ℝ)) / ((3 : ℕ) : ℝ) * (v : ℝ) + (q + r / 3) := by
      rw [hc]; push_cast; linear_combination hqR / (-3 : ℝ)
    have hfar : dist (((q : ℝ) + r / 3 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3 := by
      refine unitAddCircle_dist_ge_of_Icc _ _ (q : ℤ) ?_ ?_
      · push_cast; linarith
      · push_cast; linarith
    rw [hdiff, QuotientAddGroup.mk_add] at hb
    generalize (((t + (a.val : ℝ)) / ((3 : ℕ) : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) = X at ha hb
    generalize (((q : ℝ) + r / 3 : ℝ) : UnitAddCircle) = Y at hb hfar
    rw [dist_zero_right] at ha hb hfar
    have h3 : ‖Y‖ ≤ ‖X + Y‖ + ‖X‖ := by
      have := norm_sub_le (X + Y) X
      rwa [add_sub_cancel_left] at this
    linarith
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h ha' hb').elim
  · exact h
  · exact (key b a h hb' ha').elim

/-- A speed that is not a multiple of 3 spoils at most two of nine shifts by `1/9`. -/
theorem bad_nine (t : ℝ) (v : ℕ) (hv : ¬ 3 ∣ v) : (Finset.univ.filter (fun j : Fin 9 =>
    ¬ (dist (((t + (j.val : ℝ)) / ((9 : ℕ) : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9))).card ≤ 2 := by
  have hcop9 : Nat.Coprime v 9 := by
    have := (((Nat.prime_three.coprime_iff_not_dvd).mpr hv).symm).pow_right 2
    simpa using this
  let mul9 : Fin 9 → Fin 9 := fun j => ⟨(j.val * v) % 9, Nat.mod_lt _ (by decide)⟩
  have hinj : Function.Injective mul9 := by
    have key : ∀ a b : Fin 9, a < b → (a.val * v) % 9 ≠ (b.val * v) % 9 := by
      intro a b hab h
      have hab' : a.val < b.val := hab
      have h1 : 9 ∣ (b.val - a.val) * v := by
        rw [Nat.sub_mul]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hab'.le)).mp h
      have := Nat.le_of_dvd (by omega) (hcop9.symm.dvd_of_dvd_mul_right h1)
      omega
    intro a b h
    have h' : (a.val * v) % 9 = (b.val * v) % 9 := congr_arg Fin.val h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact (key a b h1 h').elim
    · exact h1
    · exact (key b a h1 h'.symm).elim
  let α : ℝ := t * (v : ℝ) / 9
  let fr : ℝ := Int.fract α
  have hfr0 : 0 ≤ fr := Int.fract_nonneg α
  have hfr1 : fr < 1 := Int.fract_lt_one α
  let k₀ : ℕ := ⌊9 * fr⌋₊
  have hk₀_le : (k₀ : ℝ) ≤ 9 * fr := Nat.floor_le (by positivity)
  have hk₀_gt : 9 * fr < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₀_lt9 : k₀ < 9 := by
    have : (k₀ : ℝ) < (9 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  let badR : Finset (Fin 9) :=
    if hk0 : k₀ = 0 then {⟨0, by decide⟩, ⟨8, by decide⟩}
    else {⟨8 - k₀, by omega⟩, ⟨9 - k₀, by omega⟩}
  have hbadR_card : badR.card ≤ 2 := by
    dsimp [badR]
    split_ifs <;> exact le_trans (Finset.card_insert_le _ _) (by simp)
  rw [← Finset.card_image_of_injective _ hinj]
  refine le_trans (Finset.card_le_card ?_) hbadR_card
  intro r hr
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
  have hj_bad := (Finset.mem_filter.mp hj).2
  let q_j : ℕ := (j.val * v) / 9
  have hdiv_j : 9 * q_j + (mul9 j).val = j.val * v := Nat.div_add_mod (j.val * v) 9
  have hdiv_r : (9 : ℝ) * (q_j : ℝ) + ((mul9 j).val : ℝ) = (j.val : ℝ) * (v : ℝ) := by
    exact_mod_cast hdiv_j
  have hexpand : (t + (j.val : ℝ)) / ((9 : ℕ) : ℝ) * (v : ℝ) =
      ((⌊α⌋ + (q_j : ℤ) : ℤ) : ℝ) + (fr + ((mul9 j).val : ℝ) / 9) := by
    have hα : (⌊α⌋ : ℝ) + fr = α := Int.floor_add_fract α
    push_cast
    calc (t + (j.val : ℝ)) / 9 * (v : ℝ)
        = α + ((j.val : ℝ) * (v : ℝ)) / 9 := by dsimp [α]; ring
      _ = ((⌊α⌋ : ℝ) + fr) + ((9 : ℝ) * (q_j : ℝ) + ((mul9 j).val : ℝ)) / 9 := by rw [hα, hdiv_r]
      _ = (⌊α⌋ : ℝ) + (q_j : ℝ) + (fr + ((mul9 j).val : ℝ) / 9) := by ring
  have hnot_1_7 : ¬ (1 ≤ k₀ + (mul9 j).val ∧ k₀ + (mul9 j).val ≤ 7) := by
    rintro ⟨h1, h7⟩
    apply hj_bad
    refine unitAddCircle_dist_ge_of_Icc _ (1 / 9) (⌊α⌋ + (q_j : ℤ)) ?_ ?_
    · rw [hexpand]
      have h1r : (1 : ℝ) ≤ (k₀ : ℝ) + ((mul9 j).val : ℝ) := by exact_mod_cast h1
      linarith
    · rw [hexpand]
      have h7r : (k₀ : ℝ) + ((mul9 j).val : ℝ) ≤ 7 := by exact_mod_cast h7
      linarith
  have hnot_10_16 : ¬ (10 ≤ k₀ + (mul9 j).val ∧ k₀ + (mul9 j).val ≤ 16) := by
    rintro ⟨h10, h16⟩
    apply hj_bad
    refine unitAddCircle_dist_ge_of_Icc _ (1 / 9) (⌊α⌋ + (q_j : ℤ) + 1) ?_ ?_
    · rw [hexpand]
      have h10r : (10 : ℝ) ≤ (k₀ : ℝ) + ((mul9 j).val : ℝ) := by exact_mod_cast h10
      push_cast; linarith
    · rw [hexpand]
      have h16r : (k₀ : ℝ) + ((mul9 j).val : ℝ) ≤ 16 := by exact_mod_cast h16
      push_cast; linarith
  have hr_lt9 : (mul9 j).val < 9 := (mul9 j).isLt
  have hcases : k₀ + (mul9 j).val = 0 ∨ k₀ + (mul9 j).val = 8 ∨ k₀ + (mul9 j).val = 9 := by omega
  dsimp [badR]
  split_ifs with hk0
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

/-- Eight speeds without a time of separation `1/9`: at most five multiples of 3 (unless all are), at most four of 9. -/
theorem counts (w : Fin 8 → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w) (hg : ∃ i, ¬ 3 ∣ w i)
    (hprev : ∀ m, 1 ≤ m → m < 8 → LR m (1 / 9))
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 8, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9) :
    (Finset.univ.filter (fun i : Fin 8 => 3 ∣ w i)).card ≤ 5 ∧
    (Finset.univ.filter (fun i : Fin 8 => 9 ∣ w i)).card ≤ 4 := by
  set S3 : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 3 ∣ w i) with hS3
  set S9 : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 9 ∣ w i) with hS9
  have hlt8 : S3.card < 8 := by
    obtain ⟨i, hi⟩ := hg
    have : S3 ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h =>
      hi (Finset.mem_filter.mp (h ▸ Finset.mem_univ i : i ∈ S3)).2
    simpa using Finset.card_lt_card this
  have h3 : S3.card ≤ 5 := by
    by_contra h
    refine hno (shift_time (D := 3) (b := 1) (by decide) w hw hmono S3
      (fun i hi => (Finset.mem_filter.mp hi).2) rfl (hprev _ (by omega) hlt8) ?_ (by omega))
    intro t i hi
    exact bad_three t (w i) fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  refine ⟨h3, ?_⟩
  by_contra h
  have hsub : S9 ⊆ S3 := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, dvd_trans (by decide) (Finset.mem_filter.mp hi).2⟩
  have h9 : S9.card = 5 := by have := Finset.card_le_card hsub; omega
  have heq : S9 = S3 := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine hno (shift_time (D := 9) (b := 2) (by decide) w hw hmono S9
    (fun i hi => (Finset.mem_filter.mp hi).2) h9 (hprev 5 (by decide) (by decide)) ?_ (by decide))
  intro t i hi
  rw [heq] at hi
  exact bad_nine t (w i) fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-! ### Normalization mod `9 p` -/

theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

theorem coprime_of_mod_eq_one {d M u : ℕ} (hd : d ∣ M) (hu : u % M = 1) :
    Nat.Coprime d u := by
  refine Nat.coprime_of_dvd' fun q hq hqd hqu => ?_
  have hqM : q ∣ M := dvd_trans hqd hd
  have hmod : u % q = 1 % q := by
    rw [← Nat.mod_mod_of_dvd u hqM, hu]
  have h0 : u % q = 0 := Nat.mod_eq_zero_of_dvd hqu
  rw [h0] at hmod
  have h1lt : 1 < q := hq.one_lt
  rw [Nat.mod_eq_of_lt h1lt] at hmod
  omega

theorem coprime_sub_one_of_dvd {d N : ℕ} (hN : 1 ≤ N) (hd : d ∣ N) :
    Nat.Coprime d (N - 1) := by
  refine Nat.coprime_of_dvd' fun q hq hqd hqN1 => ?_
  have hqN : q ∣ N := dvd_trans hqd hd
  have hq1 : q ∣ N - (N - 1) := Nat.dvd_sub hqN hqN1
  have hsub : N - (N - 1) = 1 := by omega
  rw [hsub] at hq1
  exact hq1

theorem dvd_prod_of_mod_9cp (c p : ℕ) (hc : 0 < c) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime p (9 * c)) (w : Fin 8 → ℕ)
    (hno : ¬ ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q)
    (hS : ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
      ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
        (∀ d : ℕ, d ∣ 9 * c →
          (Finset.univ.filter (fun i : Fin 8 => d ∣ y i)).card =
            (Finset.univ.filter (fun i : Fin 8 => d ∣ w i)).card) →
        (∀ d : ℕ, d ∣ 9 * c → ((∃ i : Fin 8, d ∣ y i) ↔ (∃ i : Fin 8, d ∣ w i))) →
        ∃ s : ℕ, ∀ i : Fin 8,
          c * p ≤ (s * y i) % (9 * c * p) ∧ (s * y i) % (9 * c * p) ≤ 8 * c * p) :
    p ∣ ∏ i : Fin 8, w i := by
  by_cases hd : ∃ i : Fin 8, p ∣ w i
  · obtain ⟨i, hi⟩ := hd
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · exfalso
    have hx : ∀ i : Fin 8, ¬ p ∣ w i := fun i hi => hd ⟨i, hi⟩
    have hp0 : 0 < p := hp.pos
    let M : ℕ := 9 * c
    have hM_ge2 : 2 ≤ M := by omega
    obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (hx 0)).symm hp.one_lt
    obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hcop v 1
    have hu1' : u % p = v % p := hu1
    have huM : u % M = 1 := by
      have : u % M = 1 % M := hu2
      rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at this
      exact this
    have hb0 : u * w 0 % p = 1 := by
      rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]
      exact hv
    have hpu : ¬ p ∣ u := fun h => by
      have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
      omega
    have hbne : ∀ i : Fin 8, u * w i % p ≠ 0 := fun i h =>
      (Nat.Prime.not_dvd_mul hp hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
    let f : Fin 8 → ℕ := fun i => if u * w i % p ≤ p / 2 then u * w i % p else p - u * w i % p
    have hf : ∀ i : Fin 8, 1 ≤ f i ∧ f i ≤ p / 2 := by
      intro i
      have h1 := hbne i
      have h2 := Nat.mod_lt (u * w i) hp0
      simp only [f]
      split <;> omega
    have hf0 : f 0 = 1 := by
      simp only [f, hb0]
      split <;> omega
    let σ : Equiv.Perm (Fin 8) := Tuple.sort f
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    have hg0 : f (σ 0) = 1 := by
      have h1 := hmono (Fin.zero_le (σ.symm 0))
      change f (σ 0) ≤ f (σ (σ.symm 0)) at h1
      rw [Equiv.apply_symm_apply, hf0] at h1
      have := (hf (σ 0)).1
      omega
    let N : ℕ := M * p
    have hN_eq : N = 9 * c * p := rfl
    have hN_pos : 0 < N := by dsimp [N, M]; positivity
    let e : Fin 8 → ℕ := fun i => if u * w (σ i) % p ≤ p / 2 then 1 else N - 1
    let y : Fin 8 → ℕ := fun i => e i * (u * w (σ i)) % N
    have hy_modp : ∀ i : Fin 8, y i % p = f (σ i) := by
      intro i
      simp only [y, e, f]
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left M rfl)]
      by_cases hc_le : u * w (σ i) % p ≤ p / 2
      · rw [if_pos hc_le, if_pos hc_le, Nat.one_mul]
      · rw [if_neg hc_le, if_neg hc_le]
        exact neg_mod N p _ hp0 (Dvd.intro_left M rfl) (by omega) (hbne _)
    have hd_iff : ∀ d : ℕ, d ∣ M → ∀ i : Fin 8, d ∣ y i ↔ d ∣ w (σ i) := by
      intro d hdM i
      have hdN : d ∣ N := dvd_mul_of_dvd_left hdM p
      have hcop_u : Nat.Coprime d u := coprime_of_mod_eq_one hdM huM
      have hcop_e : Nat.Coprime d (e i) := by
        dsimp [e]
        split_ifs
        · exact Nat.coprime_one_right d
        · exact coprime_sub_one_of_dvd (by omega) hdN
      dsimp [y]
      rw [Nat.dvd_mod_iff hdN]
      constructor
      · intro h
        exact hcop_u.dvd_of_dvd_mul_left (hcop_e.dvd_of_dvd_mul_left h)
      · intro h
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h u) (e i)
    have hcard_d : ∀ d : ℕ, d ∣ 9 * c →
        (Finset.univ.filter (fun i : Fin 8 => d ∣ y i)).card =
          (Finset.univ.filter (fun i : Fin 8 => d ∣ w i)).card := by
      intro d hdM
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun i => hd_iff d hdM i))
    have hex_d : ∀ d : ℕ, d ∣ 9 * c → ((∃ i : Fin 8, d ∣ y i) ↔ (∃ i : Fin 8, d ∣ w i)) := by
      intro d hdM
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, (hd_iff d hdM i).mp hi⟩
      · rintro ⟨j, hj⟩
        refine ⟨σ.symm j, (hd_iff d hdM (σ.symm j)).mpr ?_⟩
        rwa [Equiv.apply_symm_apply]
    obtain ⟨s, hs⟩ := hS (fun i => f (σ i)) hg0 hmono (hf _).2 y hy_modp hcard_d hex_d
    apply hno
    refine ⟨s * u, 9 * c * p, by positivity, fun j => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin 8, σ i = j := ⟨σ.symm j, Equiv.apply_symm_apply _ _⟩
    have hsi := hs i
    simp only [y, e, hN_eq] at hsi
    have hmul : s * (u * w (σ i)) = s * u * w (σ i) := by ring
    have hcp_pos : 0 < c * p := Nat.mul_pos hc hp0
    have h9cp : 9 * c * p = 9 * (c * p) := by ring
    have h8cp : 8 * c * p = 8 * (c * p) := by ring
    by_cases hc_le : u * w (σ i) % p ≤ p / 2
    · rw [if_pos hc_le, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
      rw [h9cp]
      rw [h9cp, h8cp] at hsi
      exact ⟨by omega, by omega⟩
    · rw [if_neg hc_le, Nat.mul_mod_mod] at hsi
      have hre : s * ((9 * c * p - 1) * (u * w (σ i))) =
          (9 * c * p - 1) * (s * u * w (σ i)) := by ring
      rw [hre] at hsi
      by_cases hz : s * u * w (σ i) % (9 * c * p) = 0
      · exfalso
        have : (9 * c * p - 1) * (s * u * w (σ i)) % (9 * c * p) = 0 := by
          rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
        rw [this] at hsi
        omega
      · rw [neg_mod (9 * c * p) (9 * c * p) _ (by positivity) (dvd_refl _)
          (Nat.succ_le_of_lt (by positivity)) hz] at hsi
        have hr_lt := Nat.mod_lt (s * u * w (σ i)) (show 0 < 9 * c * p by positivity)
        rw [h9cp] at hsi hr_lt ⊢
        rw [h8cp] at hsi
        exact ⟨by omega, by omega⟩

theorem dvd_prod_of_mod_9p (p : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p) (w : Fin 8 → ℕ)
    (hno : ¬ ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q)
    (h3lo : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 3 ∣ w i)).card)
    (h3hi : (Finset.univ.filter (fun i : Fin 8 => 3 ∣ w i)).card ≤ 5)
    (h9lo : 1 ≤ (Finset.univ.filter (fun i : Fin 8 => 9 ∣ w i)).card)
    (h9hi : (Finset.univ.filter (fun i : Fin 8 => 9 ∣ w i)).card ≤ 4)
    (hS : ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
      ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
        1 ≤ (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card →
        (Finset.univ.filter (fun i : Fin 8 => 3 ∣ y i)).card ≤ 5 →
        1 ≤ (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card →
        (Finset.univ.filter (fun i : Fin 8 => 9 ∣ y i)).card ≤ 4 →
        ∃ s : ℕ, ∀ i : Fin 8, p ≤ (s * y i) % (9 * p) ∧ (s * y i) % (9 * p) ≤ 8 * p) :
    p ∣ ∏ i : Fin 8, w i := by
  have hcop3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have hcop9 : Nat.Coprime p 9 := by
    have := hcop3.pow_right 2
    norm_num at this
    exact this
  refine dvd_prod_of_mod_9cp 1 p (by decide) hp (by omega) hcop9 w hno ?_
  intro a ha0 hmono_a ha7 y hy hcard _
  have hy3 := hcard 3 (by decide)
  have hy9 := hcard 9 (by decide)
  obtain ⟨s, hs⟩ := hS a ha0 hmono_a ha7 y hy (by omega) (by omega) (by omega) (by omega)
  refine ⟨s, fun i => ?_⟩
  simpa only [Nat.one_mul, Nat.mul_one] using hs i

/-! ### Eight speeds at separation 1/9 -/

/-- The last step of the ladder: `LR 8 (1/9)` from seven speeds at `49/400` and the sieve mod `9 p`. -/
theorem nine (hprev : ∀ m, 1 ≤ m → m < 8 → LR m (49 / 400)) (Ps : List ℕ)
    (hP : ∀ p ∈ Ps, p.Prime ∧ 17 ≤ p ∧ LR9.PrimeCase p)
    (hco : ([8, 9, 5, 7] ++ Ps).Pairwise Nat.Coprime)
    (hbig : (44 ^ 7) ^ 8 < 8 ^ 8 * ([8, 9, 5, 7] ++ Ps).prod) : LR 8 (1 / 9) := by
  intro u hu hmono
  refine lrc_nat_gcd_reduction_gen 8 _ (by decide) u hu hmono ?_
  intro w hw hwm hg
  rcases Nat.lt_or_ge (44 ^ 7) (∑ S ∈ (Finset.univ : Finset (Fin 8)).powerset.erase ∅, S.gcd w) with hs | hs
  · exact mss_gcd_sum_reduction_gen 8 44 (49 / 400) (1 / 9) (by decide) (by decide) (by norm_num) w hw hwm hg hs hprev
  by_contra hno
  have hnoQ : ¬ ∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q := by
    rintro ⟨a, q, hq, h⟩
    refine hno ⟨(a : ℝ) / q, by positivity, fun i => ?_⟩
    have := dist_of_mod (n := 1) (d := 9) hq (by decide) (by decide) (by rw [Nat.one_mul]; exact (h i).1) (h i).2
    exact_mod_cast this
  have hdvd : ∀ j, 2 ≤ j → j ≤ 9 → ∃ i, j ∣ w i := by
    intro j h2 h9
    by_contra h
    push Not at h
    refine hnoQ ⟨1, j, by omega, fun i => ?_⟩
    have h1 : w i % j ≠ 0 := fun h0 => h i (Nat.dvd_of_mod_eq_zero h0)
    have h3 := Nat.mod_lt (w i) (show 0 < j by omega)
    rw [Nat.one_mul]
    omega
  have h3 : ∃ i, ¬ 3 ∣ w i := by
    by_contra h
    push Not at h
    have : 3 ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => h i
    rw [hg] at this; omega
  obtain ⟨c3, c9⟩ := counts w hw hwm h3 (fun m h1 h2 => (hprev m h1 h2).mono (by norm_num)) hno
  have pos : ∀ j, 2 ≤ j → j ≤ 9 → 1 ≤ (Finset.univ.filter (fun i : Fin 8 => j ∣ w i)).card := by
    intro j h1 h2
    obtain ⟨i, hi⟩ := hdvd j h1 h2
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hdiv : ∀ q ∈ [8, 9, 5, 7] ++ Ps, q ∣ ∏ i, w i := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨i, hi⟩ := hdvd q
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
      exact hi.trans (Finset.dvd_prod_of_mem w (Finset.mem_univ i))
    · obtain ⟨h1, h2, h4⟩ := hP q hq
      exact dvd_prod_of_mod_9p q h1 h2 w hnoQ (pos 3 (by decide) (by decide)) c3 (pos 9 (by decide) (by decide)) c9 h4
  have h1 := Nat.le_of_dvd (Finset.prod_pos fun i _ => hw i) (list_prod_dvd _ hco hdiv)
  have h2 := amgm_nat 8 (by decide) w
  have h5 : (∑ i, w i) ^ 8 ≤ (44 ^ 7) ^ 8 := Nat.pow_le_pow_left ((sum_le_gcd_sum_gen w).trans hs) 8
  have h4 := Nat.mul_le_mul_left (8 ^ 8) h1
  exact absurd (hbig.trans_le (h4.trans (h2.trans h5))) (lt_irrefl _)

/-- The integer form: a rational time `a / q` for eight distinct positive speeds. -/
theorem nine_rat (h : LR 8 (1 / 9)) (w : Fin 8 → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w) :
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧ ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q := by
  obtain ⟨a, q, hq, ha⟩ := exists_rat_of_exists_real (k := 8) (D := 9) (by decide) (by decide) w hw
    (by exact_mod_cast h w hw hmono)
  refine ⟨q, a % q, hq, Nat.mod_lt _ hq, fun i => ?_⟩
  rw [Nat.mod_mul_mod]
  exact ha i

/-- Eight distinct positive integer speeds have a time with separation `1/9`: nine runners, no further hypotheses. -/
theorem L8 : LR 8 (1 / 9) := by
  refine nine ?_ [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 241, 251]
    ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
    · exact L6.mono (by norm_num)
    · exact L7.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, LR9.case43⟩
    · exact ⟨by norm_num, by norm_num, LR9.case47⟩
    · exact ⟨by norm_num, by norm_num, LR9.case53⟩
    · exact ⟨by norm_num, by norm_num, LR9.case59⟩
    · exact ⟨by norm_num, by norm_num, LR9.case61⟩
    · exact ⟨by norm_num, by norm_num, LR9.case67⟩
    · exact ⟨by norm_num, by norm_num, LR9.case71⟩
    · exact ⟨by norm_num, by norm_num, LR9.case73⟩
    · exact ⟨by norm_num, by norm_num, LR9.case79⟩
    · exact ⟨by norm_num, by norm_num, LR9.case83⟩
    · exact ⟨by norm_num, by norm_num, LR9.case89⟩
    · exact ⟨by norm_num, by norm_num, LR9.case97⟩
    · exact ⟨by norm_num, by norm_num, LR9.case101⟩
    · exact ⟨by norm_num, by norm_num, LR9.case103⟩
    · exact ⟨by norm_num, by norm_num, LR9.case107⟩
    · exact ⟨by norm_num, by norm_num, LR9.case109⟩
    · exact ⟨by norm_num, by norm_num, LR9.case113⟩
    · exact ⟨by norm_num, by norm_num, LR9.case127⟩
    · exact ⟨by norm_num, by norm_num, LR9.case131⟩
    · exact ⟨by norm_num, by norm_num, LR9.case137⟩
    · exact ⟨by norm_num, by norm_num, LR9.case139⟩
    · exact ⟨by norm_num, by norm_num, LR9.case149⟩
    · exact ⟨by norm_num, by norm_num, LR9.case151⟩
    · exact ⟨by norm_num, by norm_num, LR9.case157⟩
    · exact ⟨by norm_num, by norm_num, LR9.case163⟩
    · exact ⟨by norm_num, by norm_num, LR9.case167⟩
    · exact ⟨by norm_num, by norm_num, LR9.case173⟩
    · exact ⟨by norm_num, by norm_num, LR9.case179⟩
    · exact ⟨by norm_num, by norm_num, LR9.case181⟩
    · exact ⟨by norm_num, by norm_num, LR9.case191⟩
    · exact ⟨by norm_num, by norm_num, LR9.case193⟩
    · exact ⟨by norm_num, by norm_num, LR9.case197⟩
    · exact ⟨by norm_num, by norm_num, LR9.case199⟩
    · exact ⟨by norm_num, by norm_num, LR9.case211⟩
    · exact ⟨by norm_num, by norm_num, LR9.case223⟩
    · exact ⟨by norm_num, by norm_num, LR9.case229⟩
    · exact ⟨by norm_num, by norm_num, LR9.case233⟩
    · exact ⟨by norm_num, by norm_num, LR9.case241⟩
    · exact ⟨by norm_num, by norm_num, LR9.case251⟩

end LW

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro w hw hmono
  exact LW.nine_rat LW.L8 w hw hmono
