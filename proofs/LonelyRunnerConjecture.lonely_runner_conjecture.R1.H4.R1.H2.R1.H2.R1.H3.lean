import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.List.GetD

-- Reused by lts-wiki: OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1.H3 states the same proposition as OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H3_R1.H2,
-- solved in proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H2.lean (LTS d85f97a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d85f97a44c11c99ea0118933b528bf8e323ece3e/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H2.lean (via LTS Wiki)

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1
-- Credit: @Pampasgras
-- Source: the packed counting bounds and the ratio symmetry follow proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean by @huurou
-- Source: the prime sieve is due to M. Rosenfeld (arXiv:2512.01912) and T. Trakulthongchai (arXiv:2511.22427)

/-!
# Ten lonely runners: the sieve mod `10 p` at one prime

For a prime `p` and speeds `y 0, ..., y 8` prime to `p`, find `s` with every `s * y i % (10 p)` in `[p, 9 p]`.

1. *Glue.* The claim for a list of speeds does not depend on their order, on their signs mod `p`, or on scaling mod `p`
   (`Lifts.perm`, `signs`, `Lifts.scale`). With a primitive root `g` a list becomes nine logarithms `i < p / 2`.
2. *Search.* Times `s = 10 t` only see the residues mod `p`. The search enumerates the lists of logarithms for which no such
   time works, up to translation. All kill counts of a node are the lanes of one product of packed words.
3. *Lift.* Such a list is passed to the lift check, which finds a time mod `10 p` for all digits of the speeds mod `10`
   that the counts of multiples of `2`, `5` and `10` allow.

All finite checks run in the kernel (`decide +kernel`), one definition per part of the search.
-/

namespace LR10

/-! ### Ten runners: vocabulary of the sieve mod `10 p` -/

/-- Distance from `y` to the nearest multiple of `p`. -/
def fold (p y : ℕ) : ℕ := min (y % p) (p - y % p)

/-- Time `t` mod `p` is good for the residue `r` at separation `1/10`. -/
def good (p t r : ℕ) : Prop := p ≤ 10 * (t * r % p) ∧ 10 * (t * r % p) ≤ 9 * p

/-- All residues are folded and nonzero. -/
def InRange (p : ℕ) (l : List ℕ) : Prop := ∀ r ∈ l, 1 ≤ r ∧ r ≤ p / 2

/-- The divisibility counts by `2`, `5` and `10` allowed by the reduction. -/
def Allowed (ys : List ℕ) : Prop :=
  1 ≤ ys.countP (2 ∣ ·) ∧ ys.countP (2 ∣ ·) ≤ 7 ∧ 1 ≤ ys.countP (5 ∣ ·) ∧
    ys.countP (5 ∣ ·) ≤ 6 ∧ 1 ≤ ys.countP (10 ∣ ·)

/-- Some multiple of the speeds mod `10p` is in the middle window. -/
def Win (p : ℕ) (ys : List ℕ) : Prop :=
  ∃ s, ∀ y ∈ ys, p ≤ s * y % (10 * p) ∧ s * y % (10 * p) ≤ 9 * p

/-! ### Glue: order, scaling, common good times -/

/-- Every speed list with these folded residues and allowed counts has a time mod `10p`. -/
def Lifts (p : ℕ) (rs : List ℕ) : Prop :=
  ∀ ys : List ℕ, ys.map (fold p) = rs → Allowed ys → Win p ys

/-- `Allowed` only depends on the counts for the divisors `2`, `5`, `10`. -/
theorem Allowed.congr {ys zs : List ℕ}
    (h : ∀ d, d ∣ 10 → zs.countP (d ∣ ·) = ys.countP (d ∣ ·)) (ha : Allowed ys) : Allowed zs := by
  unfold Allowed at *
  rwa [h 2 (by norm_num), h 5 (by norm_num), h 10 (by norm_num)]

theorem Allowed.perm {ys zs : List ℕ} (h : ys.Perm zs) (ha : Allowed ys) : Allowed zs :=
  ha.congr fun _ _ => (h.countP_eq _).symm

/-- A map that keeps divisibility by the divisors of `10` keeps the counts. -/
theorem Allowed.map {f : ℕ → ℕ} (hf : ∀ d, d ∣ 10 → ∀ y, d ∣ f y ↔ d ∣ y)
    {ys : List ℕ} (ha : Allowed ys) : Allowed (ys.map f) :=
  ha.congr fun d hd => by
    rw [List.countP_map]; exact List.countP_congr fun y _ => by simp [hf d hd y]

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

/-- Scaling: a unit `c` mod `p` lifts to a unit mod `10p`. -/
theorem Lifts.scale {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (c : ℕ) (l : List ℕ)
    (h : Lifts p (l.map fun r => fold p (c * r))) : Lifts p l := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h5' : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr (by omega)
  have hcop : Nat.Coprime p 10 := by simpa using Nat.Coprime.mul_right h2 h5'
  obtain ⟨d, hd1, hd2⟩ := Nat.chineseRemainder hcop c 1
  have hcop10 : Nat.Coprime 10 d := by
    have : Nat.gcd d 10 = Nat.gcd 1 10 := hd2.gcd_eq
    rw [Nat.Coprime, Nat.gcd_comm, this]; rfl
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
    · exact ha.map fun e he y => (hcop10.coprime_dvd_left he).dvd_mul_left
  obtain ⟨s, hs⟩ := key
  refine ⟨s * d, fun y hy => ?_⟩
  have := hs (d * y) (List.mem_map_of_mem hy)
  rwa [← mul_assoc] at this

/-- A common good time mod `p` gives the time `10t` mod `10p`. -/
theorem Lifts.time {p : ℕ} (hp : 0 < p) (t : ℕ) (l : List ℕ) (h : ∀ r ∈ l, good p t r) :
    Lifts p l := by
  intro ys hys _
  refine ⟨10 * t, fun y hy => ?_⟩
  have hg := h (fold p y) (by rw [← hys]; exact List.mem_map_of_mem hy)
  have e : 10 * t * y % (10 * p) = 10 * (t * y % p) := by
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

theorem card_filter_ofFn (y : Fin 9 → ℕ) (d : ℕ) :
    (List.ofFn y).countP (d ∣ ·) = (Finset.univ.filter (fun i : Fin 9 => d ∣ y i)).card := by
  have e : List.ofFn y = [y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 8] := rfl
  have h : (Finset.univ.filter (fun i : Fin 9 => d ∣ y i)).card =
      (if d ∣ y 0 then 1 else 0) + (if d ∣ y 1 then 1 else 0) + (if d ∣ y 2 then 1 else 0) +
      (if d ∣ y 3 then 1 else 0) + (if d ∣ y 4 then 1 else 0) + (if d ∣ y 5 then 1 else 0) +
      (if d ∣ y 6 then 1 else 0) + (if d ∣ y 7 then 1 else 0) + (if d ∣ y 8 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [h, e]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  ring

/-- The statement of the sieve at one prime. -/
def PrimeCase (p : ℕ) : Prop :=
  ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- If every list of nine folded residues lifts, the sieve statement holds at `p`. -/
theorem primeCase_of_lifts {p : ℕ}
    (h : ∀ l : List ℕ, l.length = 9 → InRange p l → Lifts p l) : PrimeCase p := by
  intro a h0 hmono h8 y hy c1 c2 c3 c4 c5
  have hr : ∀ i, 1 ≤ a i ∧ a i ≤ p / 2 := fun i =>
    ⟨h0 ▸ hmono (Fin.zero_le i), (hmono (Fin.le_last i)).trans h8⟩
  have hl := h (List.ofFn a) (by simp)
    (by intro r hr'; obtain ⟨i, rfl⟩ := (List.mem_ofFn' a r).mp hr'; exact hr i)
  have c6 : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 10 ∣ y i)).card := by
    obtain ⟨i, hi⟩ := c5
    exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩
  obtain ⟨s, hs⟩ := hl (List.ofFn y)
    (by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp, fold, hy i]
      have := hr i
      omega)
    (by unfold Allowed; simp only [card_filter_ofFn]; exact ⟨c1, c2, c3, c4, c6⟩)
  exact ⟨s, fun i => hs (y i) ((List.mem_ofFn' y (y i)).mpr ⟨i, rfl⟩)⟩

/-! ### Discrete logarithms: `i` stands for the residue `g ^ i % p` -/

/-- One bit for every value of `fold p (g ^ i) - 1`, `i < n`. -/
def genMask (p g n : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => Nat.lor acc (Nat.pow 2 (Nat.pred (fold p (Nat.mod (Nat.pow g i) p))))) n

/-- The powers `g ^ i`, `i < p / 2`, reach every nonzero residue up to sign, and `g ^ (p / 2) = ±1`. -/
def genOK (p g : ℕ) : Bool :=
  Nat.beq (genMask p g (p / 2)) (Nat.sub (Nat.pow 2 (p / 2)) 1) && Nat.beq (fold p (g ^ (p / 2) % p)) 1

theorem genMask_spec (p g : ℕ) : ∀ (n r : ℕ), (genMask p g n).testBit r = true →
    ∃ i < n, fold p (g ^ i % p) - 1 = r
  | 0, r, h => by
    change (0 : ℕ).testBit r = true at h
    rw [Nat.zero_testBit] at h; exact absurd h (by decide)
  | n + 1, r, h => by
    change (genMask p g n ||| 2 ^ (fold p (g ^ n % p) - 1)).testBit r = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := genMask_spec p g n r h
      exact ⟨i, by omega, e⟩
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨n, by omega, h⟩

/-- The logarithm `k` is bad at time `1`. -/
def badLog (p g k : ℕ) : Prop := ¬ good p 1 (g ^ k % p)

/-- What the search engine proves, in log coordinates, for an abstract predicate. -/
def LogSearchSpec (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ P : List ℕ → Prop,
    (∀ l l' : List ℕ, l.Perm l' → P l → P l') →
    (∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l) →
    (∀ t l, t < p / 2 → (∀ i ∈ l, ¬ badLog p g ((i + t) % (p / 2))) → P l) →
    (∀ l, l.length = 9 → (∀ i ∈ l, i < p / 2) → lift l = true → P l) →
    ∀ l : List ℕ, l.length = 9 → (∀ i ∈ l, i < p / 2) → P l

/-- What the lift engine proves, in log coordinates. -/
def LogLiftSpec (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ ls : List ℕ, ls.length = 9 → (∀ i ∈ ls, i < p / 2) → lift ls = true →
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

/-- Reflect `y` mod `10p` when that is needed to reach the residue `r`. -/
def toward (p r y : ℕ) : ℕ := if y % p = r then y else 10 * p * (y + 1) - y

theorem toward_spec {p : ℕ} (hp : 0 < p) (r y : ℕ) :
    toward p r y = y ∨ toward p r y + y = 10 * p * (y + 1) := by
  unfold toward
  split
  · exact Or.inl rfl
  · right
    have : y ≤ 10 * p * (y + 1) := by nlinarith
    omega

theorem toward_mod {p r y : ℕ} (hp : 0 < p) (hr : r < p) (h : fold p y = fold p r) :
    toward p r y % p = r := by
  by_cases hy : y % p = r
  · simp only [toward, hy, if_true]
  · have h2 : toward p r y + y = 10 * p * (y + 1) := by
      have : y ≤ 10 * p * (y + 1) := by nlinarith
      simp only [toward, hy, if_false]; omega
    have hz : (toward p r y + y) % p = 0 := by
      rw [h2, show 10 * p * (y + 1) = p * (10 * (y + 1)) by ring]; exact Nat.mul_mod_right _ _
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

theorem toward_dvd {p : ℕ} (hp : 0 < p) (r y : ℕ) {d : ℕ} (hd : d ∣ 10) :
    d ∣ toward p r y ↔ d ∣ y := by
  rcases toward_spec hp r y with h | h
  · rw [h]
  · have hdv : d ∣ toward p r y + y := by
      rw [h, mul_assoc]; exact hd.mul_right _
    exact ⟨fun h1 => (Nat.dvd_add_right h1).mp hdv, fun h1 => (Nat.dvd_add_left h1).mp hdv⟩

theorem toward_win {p : ℕ} (hp : 0 < p) (r s y : ℕ)
    (h : p ≤ s * toward p r y % (10 * p) ∧ s * toward p r y % (10 * p) ≤ 9 * p) :
    p ≤ s * y % (10 * p) ∧ s * y % (10 * p) ≤ 9 * p := by
  rcases toward_spec hp r y with e | e
  · rwa [e] at h
  · have hz : (s * toward p r y + s * y) % (10 * p) = 0 := by
      rw [← mul_add, e, show s * (10 * p * (y + 1)) = 10 * p * (s * (y + 1)) by ring]
      exact Nat.mul_mod_right _ _
    rw [Nat.add_mod] at hz
    have a1 := Nat.mod_lt (s * toward p r y) (show 0 < 10 * p by omega)
    have a2 := Nat.mod_lt (s * y) (show 0 < 10 * p by omega)
    generalize s * toward p r y % (10 * p) = u at *
    generalize s * y % (10 * p) = v at *
    rcases Nat.lt_or_ge (u + v) (10 * p) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hz; omega
    · have : (u + v) % (10 * p) = u + v - 10 * p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Counts and windows survive a pointwise choice of signs. -/
theorem signs {p : ℕ} (hp : 0 < p) : ∀ (rs ys : List ℕ), (∀ r ∈ rs, r < p) →
    ys.map (fold p) = rs.map (fold p) → ∃ zs : List ℕ, zs.map (· % p) = rs ∧
      (∀ d, d ∣ 10 → zs.countP (d ∣ ·) = ys.countP (d ∣ ·)) ∧ (Win p zs → Win p ys) := by
  suffices H : ∀ (rs ys : List ℕ), (∀ r ∈ rs, r < p) → ys.map (fold p) = rs.map (fold p) →
      ∃ zs : List ℕ, zs.map (· % p) = rs ∧
        (∀ d, d ∣ 10 → zs.countP (d ∣ ·) = ys.countP (d ∣ ·)) ∧
        ∀ s, (∀ z ∈ zs, p ≤ s * z % (10 * p) ∧ s * z % (10 * p) ≤ 9 * p) →
          ∀ y ∈ ys, p ≤ s * y % (10 * p) ∧ s * y % (10 * p) ≤ 9 * p by
    intro rs ys h1 h2
    obtain ⟨zs, a, b, d⟩ := H rs ys h1 h2
    exact ⟨zs, a, b, fun ⟨s, hs⟩ => ⟨s, d s hs⟩⟩
  intro rs
  induction rs with
  | nil =>
    intro ys _ h
    have : ys = [] := by simpa using h
    subst this
    exact ⟨[], rfl, fun _ _ => rfl, fun _ h => h⟩
  | cons r rs ih =>
    intro ys hr h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨zs, a, b, d⟩ := ih ys (fun x hx => hr x (List.mem_cons_of_mem _ hx)) h.2
      refine ⟨toward p r y :: zs, ?_, ?_, ?_⟩
      · rw [List.map_cons, a, toward_mod hp (hr r (by simp)) h.1]
      · intro e he
        simp only [List.countP_cons, b e he, toward_dvd hp r y he]
      · intro s hs x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact toward_win hp r s x (hs _ (by simp))
        · exact d s (fun z hz => hs z (List.mem_cons_of_mem _ hz)) x hx

/-- Search and lift in log coordinates give the leaf at one prime. -/
theorem prime_case10 {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) (hg : genOK p g = true)
    {lift : List ℕ → Bool} (hB : LogLiftSpec p g lift) (hA : LogSearchSpec p g lift) :
    PrimeCase p := by
  have h3 : 3 < p := by omega
  have hpos := hp.pos
  rw [genOK, Bool.and_eq_true] at hg
  obtain ⟨hmask, hper'⟩ := hg
  have hper : fold p (g ^ (p / 2)) = 1 := by rw [← fold_mod]; exact Nat.eq_of_beq_eq_true hper'
  have hsurj : ∀ r < p / 2, ∃ i < p / 2, fold p (g ^ i % p) - 1 = r := by
    intro r hr
    apply genMask_spec
    rw [Nat.eq_of_beq_eq_true hmask]
    change (2 ^ (p / 2) - 1).testBit r = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
  let res : ℕ → ℕ := fun i => g ^ i % p
  have hshift : ∀ i c, fold p (res ((i + c) % (p / 2))) = fold p (g ^ c * fold p (res i)) := by
    intro i c
    simp only [res]
    rw [fold_mod, fold_pow_mod h3 hper, fold_mul_fold hpos, pow_add, mul_comm (g ^ c)]
    exact fold_mul_congr hpos (fold_mod p _).symm rfl
  have main := hA (fun l => Lifts p (l.map fun i => fold p (res i)))
    (fun l l' h hl => Lifts.perm _ _ (h.map _) hl)
    (fun c l hl => by
      apply Lifts.scale hp h5 (g ^ c)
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
      obtain ⟨zs, a, b, d⟩ := signs hpos (l.map res) ys
        (by intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact Nat.mod_lt _ hpos)
        (by rw [hys, List.map_map]; rfl)
      apply d
      exact hB l h1 h2 h zs a (ha.congr b))
  apply primeCase_of_lifts
  intro l hl hr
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
        have hne : fold p (g ^ i % p) ≠ 0 := by
          intro h0
          have h1 : fold p (g ^ (p / 2)) = 0 := by
            have hz : g ^ i % p = 0 := by
              have := Nat.mod_lt (g ^ i) hpos
              unfold fold at h0; rw [Nat.mod_mod] at h0; omega
            have hd : p ∣ g ^ (p / 2) :=
              dvd_trans (Nat.dvd_of_mod_eq_zero hz) (pow_dvd_pow g hi.le)
            unfold fold; rw [Nat.mod_eq_zero_of_dvd hd]; simp
          omega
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

/-! ### Kill counts for more than 127 lanes: the bad set is small, not the number of lanes -/

/-! ## Engine A9 (nr-h4, run lrc9): the search mod `p` for nine speeds at separation `1/10`

Source: the kernel search `srch`, `loopF`, `pickF` and the lemmas from `fc_eq` to `heavy` are lr-weak's (proof of
LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.H1, PR 336309, run lrc9 of @Pampasgras), changed as
described below; the class order (ratio symmetry) follows @huurou. -/

/-! ### Engine A9: covers of `Z/n` by 9 translates of a fixed set (ten runners)

Kernel code: the search `srch` and its soundness follow lr-weak's engine (run lrc9, lr-weak/lean, after @huurou's ratio order and the
packed counts of nr-h4's engine A), changed in three places: covers have exactly `r` more elements, a node whose open set is
empty goes on to all completions, and difference `0` may be allowed (class of repeated residues). `srchW` is one search step whose
loop runs only over a window `[lo, hi)` of its branch set: a class is split into slices by windows. -/

def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ x)

/-- packed set, built by a loop -/
def mkE (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.mul (Bool.toNat (f k)) (Nat.pow 256 k))) n

def bitAt (m k : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1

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
        true
        (fun _ _ => (fun (ih : Nat → Nat → List Nat → Bool) (U A H : Nat) (acc : List Nat) =>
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
              (Nat.div (Nat.sub (Nat.mod H 255) 5) 2) U (Nat.shiftRight (Nat.mul A R) s) 1)) ih U A H acc)
        H)
      (Nat.land A (Nat.shiftRight (Nat.add (Nat.mul U B2)
        (Nat.mul (Nat.sub 128 (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) O)) s7))) r

/-- the loop over the candidates `c`, with the child as a function -/
def loopF (P : Nat) (child : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, c => Nat.beq c 0
  | f + 1, A, c => if c = 0 then true else
      if child (Nat.gcd c P) A = true then loopF P child f (A - Nat.gcd c P) (c - Nat.gcd c P) else false

/-- an open time with few killers, or `P` -/
def pickF (P O1 U T : Nat) : Nat → Nat → Nat
  | 0, _ => P
  | f + 1, m => if Nat.beq (Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P) P = true then pickF P O1 U T f (m + 2)
      else Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P

/-- the heavy candidates of a node with `r + 1` elements to choose -/
def hvy (B2 O s7 r U A : Nat) : Nat := A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)

/-- the branch set of that node: the heavy candidates, or the killers of an open time with few killers -/
def bset (B2 R P O O1 s s7 r U A : Nat) : Nat :=
  if Nat.beq (pickF P O1 U ((A * R) >>> s) ((hvy B2 O s7 r U A % 255 - 5) / 2) 1) P = true then hvy B2 O s7 r U A
  else A &&& ((B2 * pickF P O1 U ((A * R) >>> s) ((hvy B2 O s7 r U A % 255 - 5) / 2) 1) >>> s)

/-- the lanes of `X` below `k` -/
def lowL (X k : Nat) : Nat := X &&& (256 ^ k - 1)

/-- one step with `r + 1` elements to choose, its loop restricted to the lanes `[lo, hi)` of the branch set -/
def srchW (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 r lo hi U A : Nat) (acc : List Nat) : Bool :=
  if hvy B2 O s7 r U A = 0 then true else
    loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
      ((lowL (bset B2 R P O O1 s s7 r U A) hi ^^^ lowL (lowL (bset B2 R P O O1 s s7 r U A) hi) lo) % 255)
      (A ^^^ lowL (bset B2 R P O O1 s s7 r U A) lo)
      (lowL (bset B2 R P O O1 s s7 r U A) hi ^^^ lowL (lowL (bset B2 R P O O1 s s7 r U A) hi) lo)

/-- the logarithms of the chosen powers `256 ^ i`, as literals -/
def leafL (lift : List Nat → Bool) (acc : List Nat) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun b _ ih k => Nat.rec (motive := fun _ => Bool) false (fun m _ => ih (fun l => k (List.cons m l)))
      (Nat.div (Nat.add (Nat.mod b 65025) 254) 255)) acc lift

/-- all differences `±d`, `d` in the list, as a bit mask -/
def forb (n : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.lor ih (Nat.lor (Nat.pow 2 d) (Nat.pow 2 (Nat.mod (Nat.sub n d) n)))) ds

/-- slice `[lo, hi)` of the class of covers with `0` and `d` and no difference from `±pre` -/
def clsW (n BM : Nat) (lift : List Nat → Bool) (pre : List Nat) (d lo hi : Nat) : Bool :=
  fc (forb n pre) fun F => fc (Nat.pow 256 n) fun P => fc (mkE n fun _ => true) fun O1 =>
  fc (per n (bitAt BM)) fun B2 => fc (per' n (bitAt BM)) fun G => fc (per n fun k => Bool.not (bitAt F k)) fun C =>
  srchW (leafL lift) B2 G C (Nat.sub (Nat.mul O1 (Nat.succ P)) G) P (Nat.mul O1 P) O1 (Nat.mul 8 n) (Nat.add (Nat.mul 8 n) 7) 6 lo hi
    (Nat.land (Nat.land O1 (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) (Nat.mul 8 n))) (Nat.shiftRight (Nat.mul G (Nat.pow 256 d)) (Nat.mul 8 n)))
    (Nat.land (Nat.land O1 (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) (Nat.mul 8 n))) (Nat.shiftRight (Nat.mul C (Nat.pow 256 d)) (Nat.mul 8 n)))
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

/-- the whole classes number `a, ..., a + m - 1` of `ds` -/
def seg (n BM : Nat) (lift : List Nat → Bool) (ds : List Nat) (a m : Nat) : Bool :=
  (List.range m).all fun k => bif Nat.blt (a + k) ds.length then clsW n BM lift (ds.take (a + k)) (ds.getD (a + k) 0) 0 n else true

/-- the slice `[lo, hi)` of class number `a` -/
def slice (n BM : Nat) (lift : List Nat → Bool) (ds : List Nat) (a lo hi : Nat) : Bool :=
  clsW n BM lift (ds.take a) (ds.getD a 0) lo hi


/-! #### Soundness -/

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

/-- some member of `M` kills at least the average number of open times (lists of exactly `r + 1` elements) -/
theorem heavy_ex' {n : ℕ} (β U : ℕ → Bool) (M : List ℕ) (r : ℕ) (hr : M.length = r + 1)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ∃ x ∈ M, (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) ≤ killCount n β U x := by
  by_contra hc
  have hc' : ∀ x ∈ M, killCount n β U x + 1 ≤ (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) := by
    intro x hx
    by_contra h
    exact hc ⟨x, hx, by omega⟩
  have h1 := heavy β U M hcov
  set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hcdef
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, killCount n β U x + 1 ≤ c) →
      (L.map (killCount n β U)).sum + L.length ≤ L.length * c := by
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

/-- the search with named loops -/
theorem srch_succ (leaf : List ℕ → Bool) (B2 G C R P O O1 s s7 r U A : ℕ) (acc : List ℕ) :
    srch leaf B2 G C R P O O1 s s7 (r + 1) U A acc =
      if hvy B2 O s7 r U A = 0 then true else
        loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
          (bset B2 R P O O1 s s7 r U A % 255) A (bset B2 R P O O1 s s7 r U A) := by
  unfold bset hvy
  rw [← loopF_eq, ← br, ← pickF_eq, ← nr0]
  rfl

theorem lowL_enc {n : ℕ} (S : ℕ → Bool) (k : ℕ) : lowL (enc n S) k = enc n fun i => S i && decide (i < k) := by
  unfold lowL
  rw [enc_and]
  refine enc_congr fun i _ => ?_
  rw [pow256, Nat.testBit_two_pow_sub_one]
  congr 1
  exact decide_eq_decide.mpr (by omega)

/-- the branch set of a node is a subset of its candidates, and a cover meets it -/
theorem bset_spec {n : ℕ} (hn : n < 255) (β : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (r : ℕ) (U V : ℕ → Bool) (M : List ℕ) (hlen : M.length = r + 1) (hMV : Sub n M V)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    hvy (enc (2 * n) fun k => β (k % n)) (enc n (fun _ => true) * 256 ^ n) (8 * n + 7) r (enc n U) (enc n V) ≠ 0 ∧
    ∃ Sp : ℕ → Bool, bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V) = enc n Sp ∧
      (∀ i < n, Sp i = true → V i = true) ∧ ∃ y ∈ M, Sp y = true := by
  set B2 := enc (2 * n) fun k => β (k % n) with hB2
  set O1 := enc n (fun _ => true) with hO1
  have hcard : enc n U % 255 = ((Finset.range n).filter fun j => U j = true).card := enc_card hn U
  set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hc
  set Cs : ℕ → Bool := fun i => V i && decide (c ≤ killCount n β U i) with hCs
  have hcand : hvy B2 (O1 * 256 ^ n) (8 * n + 7) r (enc n U) (enc n V) = enc n Cs := by
    unfold hvy
    rw [hcard, enc_and]
    exact enc_congr fun i hi => by rw [cand_bit β U hβ c hi]
  obtain ⟨x0, hx0, hheavy⟩ := heavy_ex' β U M r hlen hcov
  have hx0C : Cs x0 = true := by
    simp only [hCs, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(hMV x0 hx0).2, hheavy⟩
  have hne : enc n Cs ≠ 0 := by
    intro h0
    rw [enc_eq_zero] at h0
    rw [h0 x0 (hMV x0 hx0).1] at hx0C; exact absurd hx0C (by decide)
  refine ⟨by rw [hcand]; exact hne, ?_⟩
  unfold bset
  rw [hcand]
  rcases pick_spec O1 ((enc n V * R2) >>> (8 * n)) U ((enc n Cs % 255 - 5) / 2) 1 with h3 | ⟨b, hbn, hUb, h3⟩
  · rw [h3, if_pos (Nat.beq_refl _)]
    exact ⟨Cs, rfl, fun i _ hi => by simp only [hCs, Bool.and_eq_true] at hi; exact hi.1, x0, hx0, hx0C⟩
  · have hbP : (256 : ℕ) ^ b ≠ 256 ^ n := fun e => absurd (Nat.pow_right_injective (by norm_num : 2 ≤ 256) e) (by omega)
    rw [h3, if_neg (by rw [Nat.beq_eq]; exact hbP)]
    refine ⟨fun i => V i && β ((i + n - b) % n), row β V hbn, fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1, ?_⟩
    obtain ⟨y, hy, hby⟩ := hcov b hbn hUb
    exact ⟨y, hy, by beta_reduce; rw [(hMV y hy).2, hby]; rfl⟩

/-- the search: every cover of exactly `r` more elements reaches the leaf -/
theorem srch_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r : ℕ) :
    ∀ (U V : ℕ → Bool) (A M : List ℕ), (∀ i ∈ A, i < n) →
      srch leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true →
      M.length = r → Sub n M V → (∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) →
      (∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) →
      ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  induction r with
  | zero =>
    intro U V A M hA h hM _ hcov _
    have hM0 : M = [] := List.length_eq_zero_iff.mp hM
    subst hM0
    refine ⟨A, by rw [List.append_nil], ?_⟩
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
    rw [srch_succ] at h
    obtain ⟨hH, Sp, hS, hSV, y0, hy0, hSy0⟩ := bset_spec hn β hβ R2 r U V M hlen hMV hcov
    rw [if_neg hH, hS] at h
    set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
      (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
    rcases loop_spec child M _ Sp V hSV hMV h with ⟨x, hx, V1, h1, h2⟩ | h4
    · have hxn := (hMV x hx).1
      rw [hchild] at h1
      beta_reduce at h1
      rw [row' β U hxn, hN2, row ν V1 hxn] at h1
      obtain ⟨L, hL, hl'⟩ := ih _ _ (x :: A) (M.erase x)
        (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
        (by rw [List.length_erase_of_mem hx, hlen]; rfl)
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
      refine ⟨L, hL.trans ?_, hl'⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
    · rw [h4 y0 hy0] at hSy0; exact absurd hSy0 (by decide)

/-- one step whose loop runs over the window `[lo, hi)` of the branch set -/
theorem srchW_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r lo hi : ℕ) (U V : ℕ → Bool) (A M : List ℕ) (hA : ∀ i ∈ A, i < n)
    (h : srchW leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r lo hi (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true)
    (hlen : M.length = r + 1) (hMV : Sub n M V) (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true)
    (hν : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true)
    (hlo : ∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)).testBit (8 * y) = true → lo ≤ y)
    (hhi : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R2 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)).testBit (8 * y) = true ∧ y < hi) :
    ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  set B2 := enc (2 * n) fun k => β (k % n) with hB2
  set N2 := enc (2 * n) fun k => ν (k % n) with hN2
  set O1 := enc n (fun _ => true) with hO1
  obtain ⟨hH, Sp, hS, hSV, _⟩ := bset_spec hn β hβ R2 r U V M hlen hMV hcov
  unfold srchW at h
  rw [if_neg hH, hS, lowL_enc, lowL_enc, lowL_enc, enc_xor, enc_xor] at h
  rw [hS] at hlo hhi
  set W : ℕ → Bool := fun i => (Sp i && decide (i < hi)) ^^ ((Sp i && decide (i < hi)) && decide (i < lo)) with hW
  set V0 : ℕ → Bool := fun i => V i ^^ (Sp i && decide (i < lo)) with hV0
  set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
    (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
  have hWV : ∀ i < n, W i = true → V0 i = true := by
    intro i hi hw
    simp only [hW, hV0] at hw ⊢
    have hv := hSV i hi
    cases hs : Sp i <;> cases hv' : V i <;> simp_all
  have hMV0 : Sub n M V0 := by
    intro y hy
    refine ⟨(hMV y hy).1, ?_⟩
    simp only [hV0, (hMV y hy).2]
    cases hs : Sp y
    · rfl
    · have := hlo y hy (by rw [enc_bit _ (hMV y hy).1]; exact hs)
      simp [show ¬ y < lo by omega]
  rcases loop_spec child M _ W V0 hWV hMV0 h with ⟨x, hx, V1, h1, h2⟩ | h4
  · have hxn := (hMV x hx).1
    rw [hchild] at h1
    beta_reduce at h1
    rw [row' β U hxn, hN2, row ν V1 hxn] at h1
    obtain ⟨L, hL, hl'⟩ := srch_spec hn β ν hβ R2 leaf r _ _ (x :: A) (M.erase x)
      (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
      (by rw [List.length_erase_of_mem hx, hlen]; rfl)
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
    refine ⟨L, hL.trans ?_, hl'⟩
    rw [List.cons_append]
    exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
  · obtain ⟨y, hy, hSy, hyhi⟩ := hhi
    have hyn := (hMV y hy).1
    rw [enc_bit _ hyn] at hSy
    have hly := hlo y hy (by rw [enc_bit _ hyn]; exact hSy)
    have := h4 y hy
    simp only [hW, hSy, Bool.true_and, decide_eq_true hyhi, decide_eq_false (show ¬ y < lo by omega),
      Bool.and_false, Bool.xor_false] at this
    exact absurd this (by decide)

theorem bitAt_eq (m k : Nat) : bitAt m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bitAt, ← Nat.shiftRight_eq_div_pow]
  change Nat.beq ((m >>> k) % 2) 1 = _
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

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

/-- the leaf hands the logarithms (all below 255) to `lift` -/
theorem leafL_spec (A : List ℕ) (hA : ∀ i ∈ A, i < 255) :
    ∀ lift : List ℕ → Bool, leafL lift (A.map fun i => 256 ^ i) = true → lift A = true := by
  induction A with
  | nil => exact fun lift h => h
  | cons a A ih =>
    intro lift h
    have key : ∀ a < 255, Nat.div (Nat.add (Nat.mod (256 ^ a) 65025) 254) 255 = a + 1 := by decide +kernel
    have h' : (Nat.rec (motive := fun _ => Bool) false
        (fun m _ => leafL (fun l => lift (m :: l)) (A.map fun i => 256 ^ i))
        (Nat.div (Nat.add (Nat.mod (256 ^ a) 65025) 254) 255) : Bool) = true := h
    rw [key a (hA a (List.mem_cons_self ..))] at h'
    exact ih (fun i hi => hA i (List.mem_cons_of_mem _ hi)) (fun l => lift (a :: l)) h'

/-- what the check of one class gives: every cover with `0`, `d` and no difference from `±pre` passes `lift` -/
def ClsOK (n BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) : Prop :=
  ∀ M : List ℕ, M.length = 7 → (∀ y ∈ M, y < n) →
    (∀ j < n, ∃ x ∈ 0 :: d :: M, bitAt BM ((x + n - j) % n) = true) →
    (∀ x y R, (0 :: d :: M).Perm (x :: y :: R) → bitAt (forb n pre) ((y + n - x) % n) = false) →
    ∃ L : List ℕ, L.Perm (d :: 0 :: M) ∧ lift L = true

/-- the slices `[lo, w₁), [w₁, w₂), ...` of a class are checked, and the last bound is at least `n` -/
def Wins (n BM : ℕ) (lift : List ℕ → Bool) (pre : List ℕ) (d : ℕ) : ℕ → List ℕ → Prop
  | lo, [] => n ≤ lo
  | lo, hi :: ws => clsW n BM lift pre d lo hi = true ∧ Wins n BM lift pre d hi ws

theorem wins_ok {n BM : ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127)
    (lift : List ℕ → Bool) (pre : List ℕ) {d : ℕ} (hd : d < n) (ws : List ℕ) (hw : Wins n BM lift pre d 0 ws) :
    ClsOK n BM lift pre d := by
  intro M hM hMn hcov hperm
  set β : ℕ → Bool := bitAt BM with hβdef
  set ν : ℕ → Bool := fun k => !bitAt (forb n pre) k with hνdef
  set U0 : ℕ → Bool := fun j => ((fun _ => true) j && !β ((0 + n - j) % n)) && !β ((d + n - j) % n) with hU0
  set V0 : ℕ → Bool := fun j => ((fun _ => true) j && ν ((j + n - 0) % n)) && ν ((j + n - d) % n) with hV0
  set R0 := enc n (fun _ => true) * (256 ^ n + 1) - per' n β with hR0
  have e : ∀ lo hi, clsW n BM lift pre d lo hi = srchW (leafL lift) (enc (2 * n) fun k => β (k % n)) (per' n β)
      (enc (2 * n) fun k => ν (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n)
      (8 * n + 7) 6 lo hi (enc n U0) (enc n V0) ([d, 0].map fun i => 256 ^ i) := by
    intro lo hi
    have e1 : clsW n BM lift pre d lo hi = srchW (leafL lift) (per n β) (per' n β) (per n ν)
        (mkE n (fun _ => true) * (256 ^ n + 1) - per' n β) (256 ^ n) (mkE n (fun _ => true) * 256 ^ n)
        (mkE n fun _ => true) (8 * n) (8 * n + 7) 6 lo hi
        ((mkE n (fun _ => true) &&& ((per' n β * 256 ^ 0) >>> (8 * n))) &&& ((per' n β * 256 ^ d) >>> (8 * n)))
        ((mkE n (fun _ => true) &&& ((per n ν * 256 ^ 0) >>> (8 * n))) &&& ((per n ν * 256 ^ d) >>> (8 * n)))
        ([d, 0].map fun i => 256 ^ i) := rfl
    rw [e1, mkE_eq, per_eq, per_eq, row' β _ hn0, row' β _ hd, row ν _ hn0, row ν _ hd]
  have hlen : M.length = 6 + 1 := hM
  have pr0 : ∀ y ∈ M, ν ((y + n - 0) % n) = true ∧ ν ((y + n - d) % n) = true := by
    intro y hy
    have p1 := List.perm_cons_erase hy
    have h1 := hperm 0 y (d :: M.erase y) (((p1.cons d).trans (List.Perm.swap y d _)).cons 0)
    have h2 := hperm d y (0 :: M.erase y) ((List.Perm.swap d 0 M).trans (((p1.cons 0).trans (List.Perm.swap y 0 _)).cons d))
    exact ⟨by simp only [hνdef, h1]; rfl, by simp only [hνdef, h2]; rfl⟩
  have hMV : Sub n M V0 := by
    intro y hy
    refine ⟨hMn y hy, ?_⟩
    simp only [hV0, (pr0 y hy).1, (pr0 y hy).2, Bool.and_self]
  have hcov' : ∀ j < n, U0 j = true → ∃ x ∈ M, β ((x + n - j) % n) = true := by
    intro j hj hU
    simp only [hU0, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨x, hx, hb⟩ := hcov j hj
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hU.1] at hb; exact absurd hb (by decide)
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩
  have hν' : ∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true := by
    intro x hx y hy
    have p1 := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy).cons x)
    have h1 := hperm x y (0 :: d :: (M.erase x).erase y) (((p1.cons d).cons 0).trans
      ((((List.Perm.swap x d _).trans ((List.Perm.swap y d _).cons x)).cons 0).trans
        ((List.Perm.swap x 0 _).trans ((List.Perm.swap y 0 _).cons x))))
    simp only [hνdef, h1]; rfl
  have hA : ∀ i ∈ [d, 0], i < n := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> assumption
  obtain ⟨_, Sp, hS, _, y0, hy0, hSy0⟩ := bset_spec hn β hβ R0 6 U0 V0 M hlen hMV hcov'
  have key : ∀ (ws : List ℕ) (lo : ℕ), Wins n BM lift pre d lo ws →
      (∀ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
        (enc n fun _ => true) (8 * n) (8 * n + 7) 6 (enc n U0) (enc n V0)).testBit (8 * y) = true → lo ≤ y) →
      ∃ L : List ℕ, L.Perm ([d, 0] ++ M) ∧ leafL lift (L.map fun i => 256 ^ i) = true := by
    intro ws
    induction ws with
    | nil =>
      intro lo hw hlo
      have hw' : n ≤ lo := hw
      have := hlo y0 hy0 (by rw [hS, enc_bit _ (hMn y0 hy0)]; exact hSy0)
      have := hMn y0 hy0
      omega
    | cons hi ws ih =>
      intro lo hw hlo
      obtain ⟨hc, hw⟩ := hw
      by_cases hh : ∃ y ∈ M, (bset (enc (2 * n) fun k => β (k % n)) R0 (256 ^ n) (enc n (fun _ => true) * 256 ^ n)
          (enc n fun _ => true) (8 * n) (8 * n + 7) 6 (enc n U0) (enc n V0)).testBit (8 * y) = true ∧ y < hi
      · rw [e] at hc
        exact srchW_spec hn β ν hβ R0 (leafL lift) 6 lo hi U0 V0 [d, 0] M hA hc hlen hMV hcov' hν' hlo hh
      · exact ih hi hw (fun y hy hs => by
          by_contra hlt
          exact hh ⟨y, hy, hs, by omega⟩)
  obtain ⟨L, hL, hl⟩ := key ws 0 hw (fun _ _ _ => Nat.zero_le _)
  have hLn : ∀ i ∈ L, i < 255 := by
    intro i hi
    have := hL.mem_iff.mp hi
    simp only [List.cons_append, List.nil_append, List.mem_cons] at this
    rcases this with rfl | rfl | h
    · omega
    · omega
    · have := hMn i h; omega
  exact ⟨L, hL, leafL_spec L hLn lift hl⟩

/-- the bad set has at most 127 elements -/
def cardOK (n BM : ℕ) : Bool := Nat.ble (mkE n (bitAt BM) % 255) 127

theorem cardOK_spec {n BM : ℕ} (hn : n < 255) (h : cardOK n BM = true) :
    ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127 := by
  unfold cardOK at h
  rw [mkE_eq, enc_card hn] at h
  exact Nat.le_of_ble_eq_true h

/-- `ds` names every difference up to sign -/
def dsOK (n : ℕ) (ds : List ℕ) : Bool :=
  (ds.all fun d => Nat.blt d n) &&
    (List.range n).all fun j => ds.any fun d => Nat.beq j d || Nat.beq j (Nat.mod (Nat.sub n d) n)

/-- `BM` contains every logarithm that is bad at time `1` (separation `1/10`) -/
def bmOK (p g BM : ℕ) : Bool :=
  (List.range (p / 2)).all fun k => bitAt BM k ||
    (Nat.ble p (10 * (g ^ k % p)) && Nat.ble (10 * (g ^ k % p)) (9 * p))

/-- All classes from number `a` on are checked: `(m, [])` = the next `m` whole classes in one check, `(_, ws)` = the next
class in the slices with upper bounds `ws`. -/
def Blocks (n BM : ℕ) (lift : List ℕ → Bool) (ds : List ℕ) : ℕ → List (ℕ × List ℕ) → Prop
  | a, [] => ds.length ≤ a
  | a, (m, []) :: ms => seg n BM lift ds a m = true ∧ Blocks n BM lift ds (a + m) ms
  | a, (_, w :: ws) :: ms => Wins n BM lift (ds.take a) (ds.getD a 0) 0 (w :: ws) ∧ Blocks n BM lift ds (a + 1) ms

theorem Blocks.get {n BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (hn0 : 0 < n) (hn : n < 255)
    (hβ : ((Finset.range n).filter fun j => bitAt BM j = true).card ≤ 127) (hds : ∀ d ∈ ds, d < n) :
    ∀ (ms : List (ℕ × List ℕ)) (a : ℕ), Blocks n BM lift ds a ms →
    ∀ k, a ≤ k → ∀ hk : k < ds.length, ClsOK n BM lift (ds.take k) ds[k]
  | [], a, h, k, hak, hk => by have h' : ds.length ≤ a := h; omega
  | (m, []) :: ms, a, h, k, hak, hk => by
    rcases Nat.lt_or_ge k (a + m) with h1 | h1
    · have h2 := List.all_eq_true.mp h.1 (k - a) (List.mem_range.mpr (by omega))
      rw [show a + (k - a) = k by omega, show Nat.blt k ds.length = true from Nat.ble_eq.mpr hk] at h2
      have h3 : clsW n BM lift (ds.take k) (ds.getD k 0) 0 n = true := h2
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) [n] ⟨h3, le_rfl⟩
    · exact Blocks.get hn0 hn hβ hds ms (a + m) h.2 k h1 hk
  | (_, w :: ws) :: ms, a, h, k, hak, hk => by
    rcases Nat.eq_or_lt_of_le hak with rfl | h1
    · have h3 := h.1
      rw [List.getD_eq_getElem _ _ hk] at h3
      exact wins_ok hn0 hn hβ lift _ (hds _ (List.getElem_mem hk)) _ h3
    · exact Blocks.get hn0 hn hβ hds ms (a + 1) h.2 k h1 hk

theorem shift_shift (n i a b : ℕ) : ((i + a) % n + b) % n = (i + (a + b)) % n := by rw [Nat.mod_add_mod, Nat.add_assoc]

/-- What engine A9 proves for a prime `p` and a primitive root `g`: logarithms `i < p / 2` stand for the residues `±g ^ i`. -/
def Spec9 (p g : ℕ) (lift : List ℕ → Bool) : Prop :=
  ∀ P : List ℕ → Prop,
    (∀ l l' : List ℕ, l.Perm l' → P l → P l') →
    (∀ c l, P (l.map fun i => (i + c) % (p / 2)) → P l) →
    (∀ t l, t < p / 2 → (∀ i ∈ l, p ≤ 10 * (g ^ ((i + t) % (p / 2)) % p) ∧ 10 * (g ^ ((i + t) % (p / 2)) % p) ≤ 9 * p) → P l) →
    (∀ l, l.length = 9 → (∀ i ∈ l, i < p / 2) → lift l = true → P l) →
    ∀ l : List ℕ, l.length = 9 → (∀ i ∈ l, i < p / 2) → P l

theorem search_spec9 {p g BM : ℕ} {lift : List ℕ → Bool} {ds : List ℕ} (ms : List (ℕ × List ℕ)) (hn0 : 0 < p / 2)
    (hn : p / 2 < 255) (hb : bmOK p g BM = true) (hcard : cardOK (p / 2) BM = true) (hds : dsOK (p / 2) ds = true)
    (hc : Blocks (p / 2) BM lift ds 0 ms) : Spec9 p g lift := by
  intro P hperm hshift htime hlift l hlen hl
  set n := p / 2 with hndef
  have hβ := cardOK_spec hn hcard
  by_cases hgood : ∃ t < n, ∀ i ∈ l, p ≤ 10 * (g ^ ((i + t) % n) % p) ∧ 10 * (g ^ ((i + t) % n) % p) ≤ 9 * p
  · obtain ⟨t, ht, h⟩ := hgood
    exact htime t l ht h
  have hbad : ∀ t < n, ∃ i ∈ l, bitAt BM ((i + t) % n) = true := by
    intro t ht
    by_contra hcon
    refine hgood ⟨t, ht, fun i hi => ?_⟩
    have h1 := List.all_eq_true.mp hb ((i + t) % n) (List.mem_range.mpr (Nat.mod_lt _ hn0))
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd ⟨i, hi, h1⟩ hcon
    · exact h1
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
  obtain ⟨L, hL, hlL⟩ := Blocks.get hn0 hn hβ hdn' ms 0 hc k (Nat.zero_le _) hk M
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

/-- engine A9's result in the shape of the ten-runner glue -/
theorem logSearch_of_spec9 {p g : ℕ} {lift : List ℕ → Bool} (h : Spec9 p g lift) : LogSearchSpec p g lift := by
  intro P hperm hshift htime hlift l hlen hl
  refine h P hperm hshift (fun t l ht hgood => htime t l ht fun i hi hbad => hbad ?_) hlift l hlen hl
  unfold good
  rw [Nat.one_mul, Nat.mod_mod]
  exact hgood i hi

/-! ### Engine L10: the lift mod `10 p` (kernel code)

A list of nine logarithms `l` (speeds `g ^ l` mod `p`) that the search mod `p` could not settle is lifted for all digit
vectors mod 10 at once.
* Times are laid out in log coordinates: lane `j` (width `p - 1`) of a row holds the times `s` with `s = g ^ k` mod `p` and
  `s = ds[j]` mod 10; one more bit per time digit stands for the times divisible by `p`. A row is a sum of shifted base words.
* Level 2: times divisible by 5 only see the parities of the speeds. One packed number has a lane for each of the 512 parity
  vectors (`blk2`); the empty lanes that the counts allow go to level 10.
* Level 10: for such a parity vector, one number has a bit for each of the digit vectors mod 5 that the unit symmetry leaves
  (first digit 0 or 1). For each time of a given list, the bits of the vectors that no speed hits at that time are cleared
  (`mloop`). When no bit is left, every digit vector has a time (`msk10`). The times are found outside Lean and need no proof.
Level 2 and the tables are engine L10 of the same run; the digit search of that engine is not needed here. -/

namespace L10

/-- bits `f 0 .. f (n-1)` -/
def bitsR (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec 0 (fun k acc => Nat.add acc (bif f k then Nat.pow 2 k else 0)) n

/-- `n` lanes of width `W`, each holding 1 -/
def rep (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

def bitAt (m k : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1

/-- the number below `10 p` that is `r` mod `p` and `m` mod 10 -/
def yv (p r m : Nat) : Nat :=
  Nat.add r (Nat.mul p (Nat.mod (Nat.mul (Nat.add m (Nat.mul 9 r)) (Nat.pow p 3)) 10))

/-- it lies in `[p, 9 p]` -/
def gv (p r m : Nat) : Bool := (fun v => Nat.ble p v && Nat.ble v (Nat.mul 9 p)) (yv p r m)

/-- base word: bit `k < 2 (p - 1)` says whether `g ^ k` mod `p`, `m` mod 10 is in the window -/
def base (p g m : Nat) : Nat :=
  bitsR (fun k => gv p (Nat.mod (Nat.pow g k) p) m) (Nat.mul 2 (Nat.sub p 1))

/-- evaluate a small number to a literal first (memoised calls then hit the cache) -/
def fz (x : Nat) (f : Nat → Nat) : Nat := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- the `p - 1` bits of the base word from `l` on -/
def seg (p g l m : Nat) : Nat :=
  fz m (fun m => fz l (fun l => Nat.mod (Nat.shiftRight (base p g m) l) (Nat.pow 2 (Nat.sub p 1))))

/-- lanes `j` of width `p - 1`: good times `g ^ k` mod `p`, `ds[j]` mod 10, for a speed `g ^ l` mod `p`, `c` mod 10 -/
def rowL (p g l c : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.add (seg p g l (Nat.mod (Nat.mul d c) 10)) (Nat.mul ih (Nat.pow 2 (Nat.sub p 1)))) ds

/-- one bit per time digit `ds[j]` for the time divisible by `p` -/
def rowX (p c : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun d _ ih => Nat.add (bif gv p 0 (Nat.mod (Nat.mul d c) 10) then 1 else 0) (Nat.mul ih 2)) ds

def row (p g l c : Nat) (ds : List Nat) : Nat :=
  Nat.add (rowL p g l c ds) (Nat.mul (rowX p c ds) (Nat.pow 2 (Nat.mul (List.length ds) (Nat.sub p 1))))

/-! #### Level 2: lanes for the 512 parity vectors -/

/-- lane width: `2 (p - 1) + 2` times and a guard bit -/
def lw (p : Nat) : Nat := Nat.add (Nat.mul 2 p) 1

/-- lanes `v < N` of width `W`: lane `v` holds `r0` or `r1` by the binary digit of `v` with weight `q` -/
def blk2 (W N q m r0 r1 : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.add (Nat.mul r0 (rep W q)) (Nat.mul (Nat.mul r1 (rep W q)) (Nat.pow 2 (Nat.mul W q))))
    (rep (Nat.mul (Nat.mul W q) 2) m)) (Nat.pow 2 (Nat.mul W N))

/-- AND of the blocks of the speeds at positions `i, i + 1, ...` -/
def lanes (p g : Nat) (ls : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.sub (Nat.pow 2 (Nat.mul (lw p) 512)) 1)
    (fun l _ ih i => Nat.land
      (blk2 (lw p) 512 (Nat.pow 2 i) (Nat.pow 2 (Nat.sub 8 i)) (row p g l 0 [0, 5]) (row p g l 1 [0, 5]))
      (ih (Nat.succ i))) ls i

/-- the lane starts of the nonempty lanes -/
def guard (p X : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add X (Nat.mul (rep (lw p) 512) (Nat.sub (Nat.pow 2 (Nat.mul 2 p)) 1)))
    (Nat.mul 2 p)) (rep (lw p) 512)

/-- number of odd speeds in the parity vector `v` -/
def popc (v : Nat) : Nat := Nat.rec 0 (fun k acc => Nat.add acc (Nat.mod (Nat.shiftRight v k) 2)) 9

/-- the counts allow `v`: between 1 and 7 even speeds -/
def okPop (v : Nat) : Bool := Nat.ble 2 (popc v) && Nat.ble (popc v) 8

/-- the lane starts of the allowed parity vectors -/
def alwN (p n : Nat) : Nat :=
  Nat.rec 0 (fun v acc => Nat.add acc (bif okPop v then Nat.pow 2 (Nat.mul (lw p) v) else 0)) n

def alw (p : Nat) : Nat := alwN p 512

/-! #### Level 10: bad times of a speed with a given digit mod 5 -/

/-- number of times: 10 lanes of `p - 1`, and 10 times divisible by `p` -/
def nt (p : Nat) : Nat := Nat.add (Nat.mul 10 (Nat.sub p 1)) 10

def R0 (p : Nat) : Nat := Nat.sub (Nat.pow 2 (nt p)) 1

/-- the digit mod 10 with parity `b` and residue `e` mod 5 -/
def dig (b e : Nat) : Nat := Nat.mod (Nat.add (Nat.mul 5 b) (Nat.mul 6 e)) 10

/-- bad times of the speed `z = 2 l + b` with digit `e` mod 5 -/
def badz (p g z e : Nat) : Nat :=
  fz z (fun z => fz e (fun e => fz (dig (Nat.mod z 2) e) (fun c => fz (Nat.div z 2) (fun l =>
  (fun G => Nat.xor (R0 p) (Nat.land (R0 p) G)) (row p g l c [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])))))

/-- the speeds `2 l + b` of a parity vector `v`, from position `i` on -/
def zsA (ls : List Nat) (v : Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun l _ ih i => List.cons (Nat.add (Nat.mul 2 l) (Nat.mod (Nat.shiftRight v i) 2)) (ih (Nat.succ i))) ls

def zsOf (ls : List Nat) (v : Nat) : List Nat := zsA ls v 0

/-- times that one speed hits with all its digits -/
def hall (bad : Nat → Nat → Nat) (zs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun z _ ih => Nat.lor ih
    (Nat.land (Nat.land (Nat.land (Nat.land (bad z 0) (bad z 1)) (bad z 2)) (bad z 3)) (bad z 4))) zs

/-! #### The lift used inside the search: lanes only, hard leaves looked up -/

/-- insert into an ascending list -/
def ins (x : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [x]
    (fun y ys ih => bif Nat.ble x y then List.cons x (List.cons y ys) else List.cons y ih) l

def isort (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun x _ ih => ins x ih) l

/-- level 2 alone settles the list -/
def fastOK (p g : Nat) (ls : List Nat) : Bool :=
  Nat.beq (Nat.xor (alw p) (Nat.land (alw p) (guard p (lanes p g ls 0)))) 0

/-- `HL`: the sorted hard lists, each checked by `liftOK` in a definition of its own -/
def liftH (p g : Nat) (HL : List (List Nat)) (ls : List Nat) : Bool := fastOK p g ls || List.elem (isort ls) HL

/-! #### Hard lists: the open parity vectors -/

/-- digit sets: speeds before `i` have digit 0, speed `i` has digit 1, the rest any digit (unit symmetry mod 5) -/
def Dsym (i : Nat) : List Nat :=
  List.map (fun k => bif Nat.blt k i then 1 else bif Nat.beq k i then 2 else 31) (List.range 9)

/-- lane starts of the allowed parity vectors whose lane is empty -/
def zmask (p g : Nat) (ls : List Nat) : Nat := Nat.xor (alw p) (Nat.land (alw p) (guard p (lanes p g ls 0)))

/-- lane starts of the parity vectors `Vs` -/
def vmask (p : Nat) (Vs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.lor (Nat.pow 2 (Nat.mul (lw p) v)) ih) Vs

/-- every empty allowed lane is in `Vs` -/
def zcov (p g : Nat) (ls Vs : List Nat) : Bool :=
  (fun Z => Nat.beq (Nat.xor Z (Nat.land Z (vmask p Vs))) 0) (zmask p g ls)



/-! #### Soundness: arithmetic of the time layout -/

theorem fz_eq (x : ℕ) (f : ℕ → ℕ) : fz x f = f x := by cases x <;> rfl

theorem bitAt_eq (m k : ℕ) : bitAt m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bitAt, ← Nat.shiftRight_eq_div_pow]
  change Nat.beq ((m >>> k) % 2) 1 = _
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

-- Source: bitsR_succ, bitsR_lt, bitsR_testBit, pkW, pkW_lt, pkW_testBit, rep_eq, pkW_mul_rep, eq_pkW, rep_mul, guard_bit are
-- copied from shared/engineB.lean (engine B of the nine-runner sieve, @Pampasgras run lrc9: nr-h2, nr-h3)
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

/-- bits of `a + 2 ^ n * b` with `a < 2 ^ n` -/
theorem testBit_low_high {a b n : ℕ} (ha : a < 2 ^ n) (k : ℕ) :
    (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  rw [show a + b * 2 ^ n = 2 ^ n * b + a by ring, Nat.testBit_two_pow_mul_add _ ha]

theorem low_high_lt {a b n m : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ m) : a + b * 2 ^ n < 2 ^ (m + n) := by
  rw [pow_add]
  have : b * 2 ^ n + 2 ^ n ≤ 2 ^ m * 2 ^ n := by
    have := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; exact this
  omega

/-! numbers mod `10 p` -/

theorem coprime10 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : Nat.Coprime p 10 := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h5' : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr (by omega)
  have := Nat.Coprime.mul_right h2 h5'
  norm_num at this
  exact this

theorem p4_mod10 {p : ℕ} (hp : Nat.Coprime p 10) : p ^ 4 % 10 = 1 := by
  have h2 : p % 2 = 1 := by
    have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 10 by norm_num) hp
    rw [Nat.coprime_two_right] at this
    exact Nat.odd_iff.mp this
  have h5 : p % 5 ≠ 0 := by
    intro h
    have := Nat.Coprime.coprime_dvd_right (show 5 ∣ 10 by norm_num) hp
    have h' : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm this) h'
    omega
  rw [Nat.pow_mod]
  have : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  rcases this with h | h | h | h <;> rw [h]

theorem yv_lt {p r m : ℕ} (hr : r < p) : yv p r m < 10 * p := by
  change r + p * ((m + 9 * r) * p ^ 3 % 10) < 10 * p
  have h1 : (m + 9 * r) * p ^ 3 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have h2 : p * ((m + 9 * r) * p ^ 3 % 10) ≤ p * 9 := Nat.mul_le_mul_left p (by omega)
  omega

theorem yv_modp {p r m : ℕ} (hr : r < p) : yv p r m % p = r := by
  change (r + p * ((m + 9 * r) * p ^ 3 % 10)) % p = r
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem yv_mod10 {p r m : ℕ} (hp : Nat.Coprime p 10) (hm : m < 10) : yv p r m % 10 = m := by
  change (r + p * ((m + 9 * r) * p ^ 3 % 10)) % 10 = m
  have h1 : p * ((m + 9 * r) * p ^ 3 % 10) % 10 = (m + 9 * r) % 10 := by
    rw [Nat.mul_mod_mod, show p * ((m + 9 * r) * p ^ 3) = (m + 9 * r) * p ^ 4 by ring, Nat.mul_mod,
      p4_mod10 hp, Nat.mul_one, Nat.mod_mod]
  omega

/-- A number below `10 p` is determined by its residues mod `p` and mod 10. -/
theorem crt_eq {p x r m : ℕ} (hp : Nat.Coprime p 10) (hx : x < 10 * p) (hr : r < p) (hm : m < 10)
    (h1 : x % p = r) (h2 : x % 10 = m) : x = yv p r m := by
  have hz := yv_lt (m := m) hr
  have e : x ≡ yv p r m [MOD p * 10] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hp).mp ⟨by
      change x % p = yv p r m % p; rw [h1, yv_modp hr], by
      change x % 10 = yv p r m % 10; rw [h2, yv_mod10 hp hm]⟩
  have e' : x % (p * 10) = yv p r m % (p * 10) := e
  rwa [Nat.mod_eq_of_lt (by linarith), Nat.mod_eq_of_lt (by linarith)] at e'

theorem gv_spec {p r m : ℕ} (h : gv p r m = true) : p ≤ yv p r m ∧ yv p r m ≤ 9 * p := by
  unfold gv at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h

/-- the product of a time and a speed mod `10 p` -/
theorem win_of_gv {p s y r m : ℕ} (hp : Nat.Coprime p 10) (hp0 : 0 < p) (hr : r < p) (hm : m < 10)
    (h1 : s * y % p = r) (h2 : s * y % 10 = m) (hg : gv p r m = true) :
    p ≤ s * y % (10 * p) ∧ s * y % (10 * p) ≤ 9 * p := by
  have hx : s * y % (10 * p) < 10 * p := Nat.mod_lt _ (by omega)
  have e := crt_eq hp hx hr hm (by rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 10 rfl), h1])
    (by rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), h2])
  rw [e]
  exact gv_spec hg

/-! rows -/

theorem base_testBit {p g m k : ℕ} (hk : k < 2 * (p - 1)) :
    (base p g m).testBit k = gv p (g ^ k % p) m := by
  unfold base
  exact bitsR_testBit (fun k => gv p (Nat.mod (Nat.pow g k) p) m) hk

theorem seg_lt (p g l m : ℕ) : seg p g l m < 2 ^ (p - 1) := by
  unfold seg; rw [fz_eq, fz_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem seg_testBit {p g l m k : ℕ} (hk : k < p - 1) :
    (seg p g l m).testBit k = (base p g m).testBit (l + k) := by
  unfold seg; rw [fz_eq, fz_eq]
  change ((base p g m >>> l) % 2 ^ (p - 1)).testBit k = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight]

theorem rowL_cons (p g l c d : ℕ) (ds : List ℕ) :
    rowL p g l c (d :: ds) = seg p g l (d * c % 10) + rowL p g l c ds * 2 ^ (p - 1) := rfl

theorem rowL_lt (p g l c : ℕ) : ∀ ds : List ℕ, rowL p g l c ds < 2 ^ (ds.length * (p - 1))
  | [] => by change 0 < _; exact Nat.two_pow_pos _
  | d :: ds => by
    rw [rowL_cons, List.length_cons, Nat.succ_mul]
    exact low_high_lt (seg_lt _ _ _ _) (rowL_lt p g l c ds)

theorem rowL_testBit (p g l c : ℕ) (hp1 : 0 < p - 1) : ∀ (ds : List ℕ) (τ : ℕ), τ < ds.length * (p - 1) →
    (rowL p g l c ds).testBit τ = (seg p g l (ds.getD (τ / (p - 1)) 0 * c % 10)).testBit (τ % (p - 1))
  | [], τ, h => by simp at h
  | d :: ds, τ, h => by
    rw [rowL_cons, testBit_low_high (seg_lt _ _ _ _)]
    rcases Nat.lt_or_ge τ (p - 1) with h1 | h1
    · rw [if_pos h1, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]; rfl
    · rw [if_neg (by omega)]
      rw [List.length_cons, Nat.succ_mul] at h
      rw [rowL_testBit p g l c hp1 ds (τ - (p - 1)) (by omega)]
      obtain ⟨x, rfl⟩ : ∃ x, τ = x + (p - 1) := ⟨τ - (p - 1), by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right x hp1, Nat.add_mod_right]
      rfl

theorem rowX_cons (p c d : ℕ) (ds : List ℕ) :
    rowX p c (d :: ds) = (bif gv p 0 (d * c % 10) then 1 else 0) + rowX p c ds * 2 ^ 1 := by
  change _ + rowX p c ds * 2 = _; rfl

theorem rowX_lt (p c : ℕ) : ∀ ds : List ℕ, rowX p c ds < 2 ^ ds.length
  | [] => by change 0 < _; exact Nat.two_pow_pos _
  | d :: ds => by
    rw [rowX_cons, List.length_cons]
    exact low_high_lt (by cases gv p 0 (d * c % 10) <;> decide) (rowX_lt p c ds)

theorem rowX_testBit (p c : ℕ) : ∀ (ds : List ℕ) (j : ℕ), j < ds.length →
    (rowX p c ds).testBit j = gv p 0 (ds.getD j 0 * c % 10)
  | [], j, h => by simp at h
  | d :: ds, j, h => by
    rw [rowX_cons, testBit_low_high (by cases gv p 0 (d * c % 10) <;> decide)]
    rcases j with _ | j
    · rw [if_pos (by norm_num), List.getD_cons_zero]; cases gv p 0 (d * c % 10) <;> rfl
    · rw [if_neg (by omega), Nat.add_sub_cancel, rowX_testBit p c ds j (by simp at h; omega)]; rfl

theorem row_lt (p g l c : ℕ) (ds : List ℕ) : row p g l c ds < 2 ^ (ds.length + ds.length * (p - 1)) :=
  low_high_lt (rowL_lt p g l c ds) (rowX_lt p c ds)

/-- the time that bit `τ` of a row stands for -/
def tm (p g : ℕ) (ds : List ℕ) (τ : ℕ) : ℕ :=
  if τ < ds.length * (p - 1) then yv p (g ^ (τ % (p - 1)) % p) (ds.getD (τ / (p - 1)) 0)
  else yv p 0 (ds.getD (τ - ds.length * (p - 1)) 0)

/-- A bit of a row is a good time for every speed `g ^ l` mod `p` whose digit acts like `c` on the time digits. -/
theorem row_good {p g l c : ℕ} (hp : p.Prime) (h5 : 5 < p) {ds : List ℕ} (hds : ∀ d ∈ ds, d < 10)
    {y : ℕ} (hdc : ∀ d ∈ ds, d * y % 10 = d * c % 10) (hy : y % p = g ^ l % p) (hl : l < p - 1)
    {τ : ℕ} (hτ : τ < ds.length + ds.length * (p - 1)) (hb : (row p g l c ds).testBit τ = true) :
    p ≤ tm p g ds τ * y % (10 * p) ∧ tm p g ds τ * y % (10 * p) ≤ 9 * p := by
  have hc := coprime10 hp h5
  have hp0 : 0 < p := hp.pos
  have hgd : ∀ j, ds.getD j 0 < 10 := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : ds[j]? with
    | none => simp
    | some d => simpa using hds d (List.mem_of_getElem? h)
  have hgm : ∀ j, ds.getD j 0 * y % 10 = ds.getD j 0 * c % 10 := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : ds[j]? with
    | none => simp
    | some d => simpa using hdc d (List.mem_of_getElem? h)
  change (rowL p g l c ds + rowX p c ds * 2 ^ (ds.length * (p - 1))).testBit τ = true at hb
  rw [testBit_low_high (rowL_lt p g l c ds)] at hb
  unfold tm
  split_ifs at hb ⊢ with h1
  · rw [rowL_testBit p g l c (by omega) ds τ h1, seg_testBit (Nat.mod_lt _ (by omega)),
      base_testBit (by have := Nat.mod_lt τ (show 0 < p - 1 by omega); omega)] at hb
    set k := τ % (p - 1)
    set d := ds.getD (τ / (p - 1)) 0
    have hk : g ^ k % p < p := Nat.mod_lt _ hp0
    refine win_of_gv hc hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ (by norm_num)) ?_ ?_ hb
    · rw [Nat.mul_mod, yv_modp hk, hy, ← Nat.mul_mod, ← pow_add, Nat.add_comm]
    · rw [Nat.mul_mod, yv_mod10 hc (hgd _), Nat.mul_mod_mod, hgm]
  · rw [rowX_testBit p c ds _ (by omega)] at hb
    refine win_of_gv hc hp0 hp0 (Nat.mod_lt _ (by norm_num)) ?_ ?_ hb
    · rw [Nat.mul_mod, yv_modp hp0, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, yv_mod10 hc (hgd _), Nat.mul_mod_mod, hgm]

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



/-! #### Soundness: level 2 -/

/-- Lane `v` of a block word holds the row of the binary digit of `v` with weight `q`. -/
theorem blk2_bit {W N q m r0 r1 v j : ℕ} (hW : 0 < W) (hq : 0 < q) (h0 : r0 < 2 ^ W)
    (h1 : r1 < 2 ^ W) (hv : v < N) (hN : N ≤ 2 * q * m) (hj : j < W) :
    (blk2 W N q m r0 r1).testBit (W * v + j) = ((if v / q % 2 = 0 then r0 else r1) : ℕ).testBit j := by
  let f : ℕ → ℕ := fun d => if d = 0 then r0 else r1
  have hf : ∀ d, f d < 2 ^ W := by
    intro d; simp only [f]; split
    · exact h0
    · exact h1
  have hc : ∀ r, r * rep W q = pkW W q fun _ => r := by
    intro r; rw [rep_eq hW]; unfold pkW; rw [Finset.mul_sum]
  have e1 : r0 * rep W q + r1 * rep W q * 2 ^ (W * q) = pkW W (q * 2) fun i => f (i / q) := by
    rw [hc, hc]
    unfold pkW
    rw [show q * 2 = q + q by ring, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      simp only [f, Nat.div_eq_of_lt this, if_true]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      have hd : (q + i) / q = 1 := by
        rw [Nat.add_div_left _ hq, Nat.div_eq_of_lt this]
      simp only [f, hd]
      rw [Nat.mul_add, pow_add]; simp; ring
  have e2 : blk2 W N q m r0 r1 = (pkW W (q * 2 * m) fun i => f (i % (q * 2) / q)) % 2 ^ (W * N) := by
    rw [← pkW_mul_rep hW (by omega : 0 < q * 2) m (fun i => f (i / q)), ← e1]
    change (_ * rep (W * q * 2) m) % 2 ^ (W * N) = _
    rw [Nat.mul_assoc W q 2]
    rfl
  have hlt : W * v + j < W * N := by
    have : W * (v + 1) ≤ W * N := Nat.mul_le_mul_left W hv
    rw [Nat.mul_succ] at this; omega
  have hv' : v < q * 2 * m := by
    have : 2 * q * m = q * 2 * m := by ring
    omega
  rw [e2, Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and,
    pkW_testBit (fun i _ => hf _) hv' hj]
  have : v % (q * 2) / q = v / q % 2 := Nat.mod_mul_right_div_self v q 2
  rw [this]

theorem blk2_lt (W N q m r0 r1 : ℕ) : blk2 W N q m r0 r1 < 2 ^ (W * N) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem row2_lt {p : ℕ} (hp : 0 < p) (g l b : ℕ) : row p g l b [0, 5] < 2 ^ (2 * p) := by
  have h := row_lt p g l b [0, 5]
  rcases p with _ | p
  · omega
  · simp only [List.length_cons, List.length_nil] at h
    calc _ < _ := h
      _ = 2 ^ (2 * (p + 1)) := by congr 1; omega

theorem lanes_nil (p g i : ℕ) : lanes p g [] i = 2 ^ (lw p * 512) - 1 := rfl

theorem lanes_cons (p g l : ℕ) (ls : List ℕ) (i : ℕ) :
    lanes p g (l :: ls) i = (blk2 (lw p) 512 (2 ^ i) (2 ^ (8 - i)) (row p g l 0 [0, 5]) (row p g l 1 [0, 5])) &&&
      lanes p g ls (i + 1) := rfl

theorem lanes_lt (p g : ℕ) : ∀ (ls : List ℕ) (i : ℕ), lanes p g ls i < 2 ^ (lw p * 512)
  | [], i => by rw [lanes_nil]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  | l :: ls, i => by
    rw [lanes_cons]; exact lt_of_le_of_lt Nat.and_le_left (blk2_lt _ _ _ _ _ _)

theorem lw_eq (p : ℕ) : lw p = 2 * p + 1 := rfl

/-- a lane bit below the guard: every speed's row has that time -/
theorem lanes_bit (p g : ℕ) (hp : 0 < p) {v j : ℕ} (hv : v < 512) (hj : j < 2 * p) :
    ∀ (ls : List ℕ) (i : ℕ), i + ls.length ≤ 9 → (lanes p g ls i).testBit (lw p * v + j) = true →
      ∀ k (hk : k < ls.length), (row p g ls[k] ((v >>> (i + k)) % 2) [0, 5]).testBit j = true
  | [], i, _, _, k, hk => by simp at hk
  | l :: ls, i, hi, h, k, hk => by
    rw [lanes_cons, Nat.testBit_and, Bool.and_eq_true] at h
    simp only [List.length_cons] at hi
    rw [blk2_bit (by rw [lw_eq]; omega) (Nat.two_pow_pos _) (lt_of_lt_of_le (row2_lt (by omega) g l 0)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) (lt_of_lt_of_le (row2_lt (by omega) g l 1)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) hv
      (by rw [← pow_succ', ← pow_add, show i + 1 + (8 - i) = 9 by omega]; norm_num) (by rw [lw_eq]; omega)] at h
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, Nat.add_zero, Nat.shiftRight_eq_div_pow]
      have h1 := h.1
      have hb : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1 := by omega
      rcases hb with hb | hb
      · rw [if_pos hb] at h1; rw [hb]; exact h1
      · rw [if_neg (by omega)] at h1; rw [hb]; exact h1
    · simp only [List.getElem_cons_succ]
      have := lanes_bit p g hp hv hj ls (i + 1) (by omega) h.2 k (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem lanes_top (p g : ℕ) (hp : 0 < p) {v : ℕ} (hv : v < 512) :
    ∀ (ls : List ℕ), ls ≠ [] → ls.length ≤ 9 → (lanes p g ls 0).testBit (lw p * v + 2 * p) = false
  | [], h, _ => absurd rfl h
  | l :: ls, _, hl => by
    rw [lanes_cons, Nat.testBit_and]
    simp only [List.length_cons] at hl
    rw [blk2_bit (by rw [lw_eq]; omega) (Nat.two_pow_pos _) (lt_of_lt_of_le (row2_lt (by omega) g l 0)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) (lt_of_lt_of_le (row2_lt (by omega) g l 1)
      (Nat.pow_le_pow_right (by norm_num) (by rw [lw_eq]; omega))) hv
      (by norm_num) (by rw [lw_eq]; omega)]
    split
    · rw [Nat.testBit_lt_two_pow (row2_lt (by omega) g l 0)]; rfl
    · rw [Nat.testBit_lt_two_pow (row2_lt (by omega) g l 1)]; rfl

theorem guard_lanes (p g : ℕ) (hp : 0 < p) {ls : List ℕ} (hne : ls ≠ []) (hl : ls.length ≤ 9) {v : ℕ}
    (hv : v < 512) (h : (guard p (lanes p g ls 0)).testBit (lw p * v) = true) :
    ∃ j < 2 * p, (lanes p g ls 0).testBit (lw p * v + j) = true := by
  have e : guard p (lanes p g ls 0) =
      ((lanes p g ls 0 + rep (2 * p + 1) 512 * (2 ^ (2 * p) - 1)) >>> (2 * p)) &&& rep (2 * p + 1) 512 := rfl
  rw [e, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h
  have h1 := h.1
  rw [show 2 * p + lw p * v = (2 * p + 1) * v + 2 * p by rw [lw_eq]; ring] at h1
  have := guard_bit (w := 2 * p) (N := 512) (X := lanes p g ls 0) (by rw [← lw_eq]; exact lanes_lt p g ls 0)
    (fun u hu => by rw [← lw_eq]; exact lanes_top p g hp hu ls hne hl) hv h1
  rw [lw_eq]; exact this

theorem alwN_eq (p : ℕ) : ∀ n, alwN p n = pkW (lw p) n fun v => (okPop v).toNat
  | 0 => by simp [alwN, pkW]
  | n + 1 => by
    have e : alwN p (n + 1) = alwN p n + (bif okPop n then 2 ^ (lw p * n) else 0) := rfl
    rw [e, alwN_eq p n]
    unfold pkW
    rw [Finset.sum_range_succ]
    cases h : okPop n <;> simp [h]

theorem alw_bit (p : ℕ) {v : ℕ} (hv : v < 512) : (alw p).testBit (lw p * v) = okPop v := by
  unfold alw
  rw [alwN_eq, show lw p * v = lw p * v + 0 by rfl,
    pkW_testBit (fun i _ => by cases okPop i <;> simp [lw_eq]) hv
      (by rw [lw_eq]; omega)]
  cases okPop v <;> rfl



/-! #### Soundness: digit vectors and times -/

/-- each digit `e < 5` lies in the digit set of its speed -/
def AllIn : List ℕ → List ℕ → Prop
  | [], [] => True
  | d :: D, e :: es => d.testBit e = true ∧ e < 5 ∧ AllIn D es
  | _, _ => False

/-- no speed is bad at the time `t` with its digit -/
def NoHit (bad : ℕ → ℕ → ℕ) (t : ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | z :: zs, e :: es => (bad z e).testBit t = false ∧ NoHit bad t zs es
  | _, _ => False

theorem AllIn.len : ∀ {D es : List ℕ}, AllIn D es → D.length = es.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.length_cons, AllIn.len h.2.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem xor_land_bit (d H e : ℕ) : (Nat.xor d (Nat.land d H)).testBit e = (d.testBit e && !H.testBit e) := by
  change (d ^^^ (d &&& H)).testBit e = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases d.testBit e <;> cases H.testBit e <;> rfl

/-! #### Soundness: the lift check -/

/-- the parity vector of a list of speeds -/
def pcode : List ℕ → ℕ
  | [] => 0
  | y :: ys => y % 2 + 2 * pcode ys

theorem pcode_lt : ∀ ys : List ℕ, pcode ys < 2 ^ ys.length
  | [] => by simp [pcode]
  | y :: ys => by
    have := pcode_lt ys
    simp only [pcode, List.length_cons, pow_succ]
    omega

theorem pcode_bit : ∀ (ys : List ℕ) (k : ℕ) (hk : k < ys.length), (pcode ys >>> k) % 2 = ys[k] % 2
  | y :: ys, 0, _ => by simp only [pcode, Nat.shiftRight_zero, List.getElem_cons_zero]; omega
  | y :: ys, k + 1, hk => by
    have e2 : pcode (y :: ys) >>> (k + 1) = pcode ys >>> k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1
      simp only [pcode]; omega
    rw [e2, List.getElem_cons_succ]; exact pcode_bit ys k (by simpa using hk)

theorem popc_eq (v : ℕ) : popc v = 0 + (v >>> 0) % 2 + (v >>> 1) % 2 + (v >>> 2) % 2 + (v >>> 3) % 2 +
    (v >>> 4) % 2 + (v >>> 5) % 2 + (v >>> 6) % 2 + (v >>> 7) % 2 + (v >>> 8) % 2 := rfl

theorem okPop_pcode {ys : List ℕ} (h9 : ys.length = 9) (h1 : 1 ≤ ys.countP (2 ∣ ·)) (h7 : ys.countP (2 ∣ ·) ≤ 7) :
    okPop (pcode ys) = true := by
  match ys, h9 with
  | [y0, y1, y2, y3, y4, y5, y6, y7, y8], _ =>
    unfold okPop
    rw [popc_eq]
    have b := fun k (hk : k < 9) => pcode_bit [y0, y1, y2, y3, y4, y5, y6, y7, y8] k hk
    rw [b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), b 4 (by norm_num), b 5 (by norm_num),
      b 6 (by norm_num), b 7 (by norm_num), b 8 (by norm_num)]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at h1 h7
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.and_eq_true, Nat.ble_eq]
    have e : ∀ y : ℕ, (if 2 ∣ y then 1 else 0) + y % 2 = 1 := by
      intro y; split_ifs with h
      · have := Nat.mod_eq_zero_of_dvd h; omega
      · have : y % 2 ≠ 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h'); omega
    have := e y0; have := e y1; have := e y2; have := e y3; have := e y4; have := e y5; have := e y6
    have := e y7; have := e y8
    omega

theorem zsA_len (v : ℕ) : ∀ (ls : List ℕ) (i : ℕ), (zsA ls v i).length = ls.length
  | [], _ => rfl
  | l :: ls, i => by
    change (List.cons _ (zsA ls v (i + 1))).length = _
    simp [zsA_len v ls (i + 1)]

theorem zsA_cons (v l : ℕ) (ls : List ℕ) (i : ℕ) :
    zsA (l :: ls) v i = (2 * l + (v >>> i) % 2) :: zsA ls v (i + 1) := rfl

theorem zsA_get (v : ℕ) : ∀ (ls : List ℕ) (i k : ℕ) (hk : k < ls.length) (hk' : k < (zsA ls v i).length),
    (zsA ls v i)[k] = 2 * ls[k] + (v >>> (i + k)) % 2
  | [], _, _, hk, _ => by simp at hk
  | l :: ls, i, 0, _, _ => by simp only [zsA_cons, List.getElem_cons_zero, Nat.add_zero]
  | l :: ls, i, k + 1, hk, hk' => by
    have h := zsA_get v ls (i + 1) k (by simpa using hk) (by rw [zsA_len]; simpa using hk)
    simp only [zsA_cons, List.getElem_cons_succ, h]
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem NoHit.get {bad : ℕ → ℕ → ℕ} {t : ℕ} : ∀ {zs es : List ℕ}, NoHit bad t zs es →
    ∀ k (h1 : k < zs.length) (h2 : k < es.length), (bad zs[k] es[k]).testBit t = false
  | [], [], _, k, h1, _ => by simp at h1
  | _ :: _, _ :: _, h, 0, _, _ => h.1
  | _ :: _, _ :: _, h, k + 1, h1, h2 => NoHit.get h.2 k (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem badz_eq (p g z e : ℕ) : badz p g z e =
    Nat.xor (R0 p) (Nat.land (R0 p) (row p g (z / 2) (dig (z % 2) e) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) := by
  simp only [badz, fz_eq]; rfl

theorem R0_bit {p t : ℕ} (h : (R0 p).testBit t = true) : t < 10 + 10 * (p - 1) := by
  have e : R0 p = 2 ^ nt p - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  have : nt p = 10 * (p - 1) + 10 := rfl
  omega

/-- facts about a speed list with the given logarithms -/
theorem spd_facts {p g : ℕ} {ls ys : List ℕ} (hl : ls.length = 9) (hls : ∀ i ∈ ls, i < p / 2)
    (hys : ys.map (· % p) = ls.map (fun i => g ^ i % p)) :
    ys.length = 9 ∧ (∀ k (hk : k < 9), ys[k]'(by have := congrArg List.length hys; simp at this; omega) % p =
      g ^ (ls[k]'(by omega)) % p) ∧ ∀ k (hk : k < 9), ls[k]'(by omega) < p / 2 := by
  have hlen : ys.length = 9 := by
    have := congrArg List.length hys; simp only [List.length_map] at this; omega
  refine ⟨hlen, fun k hk => ?_, fun k hk => hls _ (List.getElem_mem (by omega))⟩
  have := congrArg (fun l => l[k]?) hys
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simpa using this

/-- level 2: the lane of the parity vector of `ys` is not empty -/
theorem lane_win {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {ls ys : List ℕ} (hl : ls.length = 9)
    (hls : ∀ i ∈ ls, i < p / 2) (hys : ys.map (· % p) = ls.map (fun i => g ^ i % p))
    (hG : (guard p (lanes p g ls 0)).testBit (lw p * pcode ys) = true) : Win p ys := by
  obtain ⟨hlen, hres, hlk⟩ := spd_facts hl hls hys
  have hp0 : 0 < p := hp.pos
  have hv512 : pcode ys < 512 := by have := pcode_lt ys; rw [hlen] at this; exact this
  obtain ⟨j, hj, hjb⟩ := guard_lanes p g hp0 (by intro h; rw [h] at hl; simp at hl) (by omega) hv512 hG
  have hrow := lanes_bit p g hp0 hv512 hj ls 0 (by omega) hjb
  refine ⟨tm p g [0, 5] j, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  rw [hlen] at hk
  have h1 := hrow k (by omega)
  rw [Nat.zero_add, pcode_bit ys k (by omega)] at h1
  refine row_good hp h5 (by simp) (fun d hd => ?_) (hres k hk) (by have := hlk k hk; omega) (by simp; omega) h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simp
  · omega

/-- level 10: a time that no speed hits with its digit mod 5 -/
theorem lev_win {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {ls ys : List ℕ} (hl : ls.length = 9)
    (hls : ∀ i ∈ ls, i < p / 2) (hys : ys.map (· % p) = ls.map (fun i => g ^ i % p)) {t : ℕ}
    (ht0 : (R0 p).testBit t = true) (hn : NoHit (badz p g) t (zsOf ls (pcode ys)) (ys.map (· % 5))) : Win p ys := by
  obtain ⟨hlen, hres, hlk⟩ := spd_facts hl hls hys
  have hzl : (zsOf ls (pcode ys)).length = 9 := by unfold zsOf; rw [zsA_len]; exact hl
  refine ⟨tm p g [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] t, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  rw [hlen] at hk
  have hb := hn.get k (by rw [hzl]; exact hk) (by simp [hlen]; exact hk)
  rw [badz_eq, xor_land_bit, ht0] at hb
  simp only [Bool.true_and, Bool.not_eq_false'] at hb
  have hz : (zsOf ls (pcode ys))[k]'(by rw [hzl]; exact hk) = 2 * ls[k]'(by omega) + ys[k] % 2 := by
    unfold zsOf; rw [zsA_get (pcode ys) ls 0 k (by omega), Nat.zero_add, pcode_bit ys k (by omega)]
  simp only [hz, List.getElem_map] at hb
  rw [show (2 * ls[k]'(by omega) + ys[k] % 2) / 2 = ls[k]'(by omega) by omega,
    show (2 * ls[k]'(by omega) + ys[k] % 2) % 2 = ys[k] % 2 by omega,
    show dig (ys[k] % 2) (ys[k] % 5) = ys[k] % 10 by unfold dig; change (5 * (ys[k] % 2) + 6 * (ys[k] % 5)) % 10 = _; omega] at hb
  exact row_good hp h5 (by simp) (fun d _ => (Nat.mul_mod_mod d (ys[k]) 10).symm) (hres k hk)
    (by have := hlk k hk; omega) (by simp; have := R0_bit ht0; omega) hb

/-! #### Soundness of the lift used inside the search -/

theorem ins_perm (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    change (bif Nat.ble x y then x :: y :: ys else y :: ins x ys).Perm _
    cases Nat.ble x y
    · exact ((ins_perm x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

theorem isort_perm : ∀ l : List ℕ, (isort l).Perm l
  | [] => List.Perm.refl _
  | x :: l => by
    change (ins x (isort l)).Perm _
    exact (ins_perm x _).trans ((isort_perm l).cons x)

/-- the lift property of one list of logarithms -/
def LL (p g : ℕ) (ls : List ℕ) : Prop :=
  ∀ ys : List ℕ, ys.map (· % p) = ls.map (fun i => g ^ i % p) → Allowed ys → Win p ys

theorem map_perm_pull {f φ : ℕ → ℕ} {ls L : List ℕ} (h : ls.Perm L) :
    ∀ ys : List ℕ, ys.map f = ls.map φ → ∃ ys' : List ℕ, ys'.Perm ys ∧ ys'.map f = L.map φ := by
  induction h with
  | nil => intro ys hy; exact ⟨ys, List.Perm.refl _, hy⟩
  | cons x _ ih =>
    intro ys hy
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hy
      obtain ⟨ys', hp, hm⟩ := ih ys hy.2
      exact ⟨y :: ys', hp.cons y, by rw [List.map_cons, hm, hy.1, List.map_cons]⟩
  | swap x y l =>
    intro ys hy
    match ys, hy with
    | [], hy => simp at hy
    | [_], hy => simp at hy
    | a :: b :: r, hy =>
      simp only [List.map_cons, List.cons.injEq] at hy
      exact ⟨b :: a :: r, List.Perm.swap a b r, by simp only [List.map_cons, hy.1, hy.2.1, hy.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro ys hy
    obtain ⟨y1, hp1, hm1⟩ := ih1 ys hy
    obtain ⟨y2, hp2, hm2⟩ := ih2 y1 hm1
    exact ⟨y2, hp2.trans hp1, hm2⟩

theorem LL_perm {p g : ℕ} {ls L : List ℕ} (h : ls.Perm L) (hL : LL p g L) : LL p g ls := by
  intro ys hy ha
  obtain ⟨ys', hp, hm⟩ := map_perm_pull h ys hy
  exact Win.perm hp (hL ys' hm (Allowed.perm hp.symm ha))

/-! #### Soundness of the hard lists: symmetry mod 5 -/

theorem AllIn_of_get : ∀ {D es : List ℕ}, D.length = es.length →
    (∀ k (h1 : k < D.length) (h2 : k < es.length), D[k].testBit es[k] = true ∧ es[k] < 5) → AllIn D es
  | [], [], _, _ => trivial
  | d :: D, e :: es, hl, h => by
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    exact ⟨h0.1, h0.2, AllIn_of_get (by simpa using hl) fun k h1 h2 => by
      have := h (k + 1) (by simpa using h1) (by simpa using h2)
      simpa using this⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem Dsym_get (i k : ℕ) (hk : k < 9) (hk' : k < (Dsym i).length) :
    (Dsym i)[k] = if k < i then 1 else if k = i then 2 else 31 := by
  simp only [Dsym, List.getElem_map, List.getElem_range]
  have hb1 : Nat.blt k i = decide (k < i) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
  have hb2 : Nat.beq k i = decide (k = i) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  rw [hb1, hb2]
  by_cases h1 : k < i <;> by_cases h2 : k = i <;> simp [h1, h2]

theorem Dsym_length (i : ℕ) : (Dsym i).length = 9 := by simp [Dsym]

/-- the unit `u` mod 10 with `u * e = 1` mod 5, `u` odd -/
def uinv (e : ℕ) : ℕ := if e = 1 then 1 else if e = 2 then 3 else if e = 3 then 7 else 9

theorem uinv_spec {e : ℕ} (h1 : 1 ≤ e) (h4 : e ≤ 4) : uinv e * e % 5 = 1 ∧ uinv e % 2 = 1 ∧ uinv e % 5 ≠ 0 ∧ uinv e < 10 := by
  interval_cases e <;> simp [uinv]

/-- Multiplying all speeds by a unit `w = 1` mod `p` puts the digits mod 5 into one of the nine symmetric shapes. -/
theorem norm5 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (ys : List ℕ) (hlen : ys.length = 9) (hc : ys.countP (5 ∣ ·) ≤ 6) :
    ∃ w i0, i0 < 9 ∧ w % p = 1 ∧ w % 2 = 1 ∧ w % 5 ≠ 0 ∧ AllIn (Dsym i0) ((ys.map (w * ·)).map (· % 5)) := by
  have hex : ∃ k, ∃ hk : k < 9, ys[k]'(by omega) % 5 ≠ 0 := by
    by_contra hno
    push Not at hno
    have : ys.countP (5 ∣ ·) = ys.length := by
      rw [List.countP_eq_length]; intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact decide_eq_true (Nat.dvd_of_mod_eq_zero (hno k (by omega)))
    omega
  classical
  let i0 := Nat.find hex
  obtain ⟨hi0, he0⟩ := Nat.find_spec hex
  have hmin : ∀ k (hk : k < i0), ys[k]'(by omega) % 5 = 0 := by
    intro k hk
    by_contra h
    exact Nat.find_min hex hk ⟨by omega, h⟩
  set e := ys[i0]'(by omega) % 5 with he
  have he4 : e ≤ 4 := by have := Nat.mod_lt (ys[i0]'(by omega)) (show 0 < 5 by norm_num); omega
  obtain ⟨hu1, hu2, hu5, hu10⟩ := uinv_spec (e := e) (by omega) he4
  have hc10 := coprime10 hp h5
  refine ⟨yv p 1 (uinv e), i0, hi0, yv_modp (by omega), ?_, ?_, ?_⟩
  · have := yv_mod10 (r := 1) hc10 hu10; omega
  · have := yv_mod10 (r := 1) hc10 hu10; omega
  · apply AllIn_of_get (by simp [Dsym_length, hlen])
    intro k h1 h2
    rw [Dsym_length] at h1
    have hw10 := yv_mod10 (r := 1) hc10 hu10
    have hm : (yv p 1 (uinv e) * ys[k]'(by omega)) % 5 = uinv e * (ys[k]'(by omega) % 5) % 5 := by
      rw [Nat.mul_mod, show yv p 1 (uinv e) % 5 = uinv e % 5 by omega, ← Nat.mul_mod, Nat.mul_mod_mod]
    simp only [List.getElem_map]
    rw [hm, Dsym_get i0 k h1]
    refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
    by_cases hk1 : k < i0
    · rw [if_pos hk1, hmin k hk1, Nat.mul_zero, Nat.zero_mod]; rfl
    · rw [if_neg hk1]
      by_cases hk2 : k = i0
      · subst hk2; rw [if_pos rfl, ← he, hu1]; rfl
      · rw [if_neg hk2]
        have : uinv e * (ys[k]'(by omega) % 5) % 5 < 5 := Nat.mod_lt _ (by norm_num)
        generalize uinv e * (ys[k]'(by omega) % 5) % 5 = x at this
        interval_cases x <;> rfl

theorem pcode_mul {w : ℕ} (hw : w % 2 = 1) : ∀ ys : List ℕ, pcode (ys.map (w * ·)) = pcode ys
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, pcode, pcode_mul hw ys]
    rw [Nat.mul_mod, hw, Nat.one_mul, Nat.mod_mod]

theorem vmask_bit {p : ℕ} {v : ℕ} : ∀ Vs : List ℕ, (vmask p Vs).testBit (lw p * v) = true → v ∈ Vs
  | [], h => by change (0 : ℕ).testBit _ = true at h; simp at h
  | u :: Vs, h => by
    change (2 ^ (lw p * u) ||| vmask p Vs).testBit (lw p * v) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · have : u = v := Nat.eq_of_mul_eq_mul_left (by rw [lw_eq]; omega) h
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (vmask_bit Vs h)

/-! #### Level 10 by digit masks: bit `w` stands for the digit vector with value `w` in base 5 -/

/-- the vectors `w` below about `N` whose digit of weight `5 ^ k` is `d` -/
def mm (N k d : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.sub (Nat.pow 2 (Nat.pow 5 k)) 1) (Nat.pow 2 (Nat.mul d (Nat.pow 5 k))))
    (rep (Nat.mul 5 (Nat.pow 5 k))
      (Nat.div (Nat.add N (Nat.mul 5 (Nat.pow 5 k))) (Nat.mul 5 (Nat.pow 5 k))))

/-- add the vectors whose digit `e` of the speed `z` (weight `5 ^ k`) is bad at the time `t` -/
def mstep (bad : Nat → Nat → Nat) (N t z k e A : Nat) : Nat :=
  bif bitAt (bad z e) t then Nat.lor A (mm N k e) else A

/-- all vectors hit at the time `t` by some speed; the first speed has weight `5 ^ k` -/
def mhit (bad : Nat → Nat → Nat) (N t : Nat) (zs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun z _ ih k => fz k fun k => mstep bad N t z k 4 (mstep bad N t z k 3 (mstep bad N t z k 2
      (mstep bad N t z k 1 (mstep bad N t z k 0 (ih (Nat.pred k))))))) zs

/-- the vectors of `A` that are hit at every time of `ts` -/
def mloop (bad : Nat → Nat → Nat) (N : Nat) (zs ts : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun A => A)
    (fun t _ ih A => ih (Nat.land A (mhit bad N t zs 8))) ts

/-- no vector `w` with `0 < w < N` is hit at all times of `ts` -/
def mzero (bad : Nat → Nat → Nat) (N : Nat) (zs ts : List Nat) : Bool :=
  Nat.beq (mloop bad N zs ts (Nat.sub (Nat.pow 2 N) 2)) 0

/-- no digit vector with first digit 0 or 1, except zero, is hit at all times of `ts` -/
def msk10 (p g : Nat) (ls : List Nat) (v : Nat) (ts : List Nat) : Bool :=
  List.all ts (fun t => Nat.blt t (nt p)) && mzero (badz p g) 781250 (zsOf ls v) ts

/-- one hard list `L` with its open parity vectors and their times -/
def hardOK (p g : Nat) (L : List Nat) (V : List (Nat × List Nat)) : Bool :=
  Nat.beq (List.length L) 9 && (List.all L (fun i => Nat.blt i (Nat.div p 2)) &&
    (zcov p g L (List.map Prod.fst V) && List.all V (fun x => msk10 p g L x.1 x.2)))

/-- several hard lists -/
def hardsOK (p g : Nat) : List (List Nat) → List (List (Nat × List Nat)) → Bool :=
  List.rec (motive := fun _ => List (List (Nat × List Nat)) → Bool) (fun _ => true)
    (fun L _ ih Vs => List.rec (motive := fun _ => Bool) false (fun V Vt _ => hardOK p g L V && ih Vt) Vs)

/-! #### Soundness of the digit masks -/

theorem mm_bit {N k d w : ℕ} (hd5 : d < 5) (hw : w < N) (hd : w / 5 ^ k % 5 = d) :
    (mm N k d).testBit w = true := by
  obtain ⟨q, hqd⟩ : ∃ q, q = 5 ^ k := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqd]; positivity
  change (((2 ^ (5 ^ k) - 1) * 2 ^ (d * 5 ^ k)) * rep (5 * 5 ^ k) ((N + 5 * 5 ^ k) / (5 * 5 ^ k))).testBit w = true
  rw [← hqd] at hd ⊢
  have hA : (2 ^ q - 1) * 2 ^ (d * q) < 2 ^ (5 * q) := by
    calc (2 ^ q - 1) * 2 ^ (d * q) < 2 ^ q * 2 ^ (d * q) :=
          Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos q; omega) (Nat.two_pow_pos _)
      _ = 2 ^ (q + d * q) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * q) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hn : w / (5 * q) < (N + 5 * q) / (5 * q) := by
    rw [Nat.add_div_right _ (by omega)]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hw.le)
  have key := pkW_testBit (W := 5 * q) (f := fun _ => (2 ^ q - 1) * 2 ^ (d * q)) (fun _ _ => hA) hn
    (Nat.mod_lt w (show 0 < 5 * q by omega))
  rw [Nat.div_add_mod] at key
  rw [Nat.mul_comm, rep_mul (by omega), key]
  have h1 : w % (5 * q) / q = d := by
    rw [Nat.mul_comm 5 q, Nat.mod_mul_right_div_self, hd]
  have h2 := Nat.div_add_mod (w % (5 * q)) q
  rw [h1] at h2
  have h3 := Nat.mod_lt (w % (5 * q)) hq
  have h4 : d * q = q * d := Nat.mul_comm _ _
  rw [Nat.mul_comm (2 ^ q - 1), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show w % (5 * q) ≥ d * q by omega), decide_eq_true (show w % (5 * q) - d * q < q by omega)]
  rfl

theorem mstep_keep {bad : ℕ → ℕ → ℕ} {N t z k e A w : ℕ} (h : A.testBit w = true) :
    (mstep bad N t z k e A).testBit w = true := by
  unfold mstep
  cases bitAt (bad z e) t
  · exact h
  · change (A ||| mm N k e).testBit w = true
    rw [Nat.testBit_or, h]; rfl

theorem mstep_hit {bad : ℕ → ℕ → ℕ} {N t z k e A w : ℕ} (he : e < 5) (hw : w < N) (hd : w / 5 ^ k % 5 = e)
    (h : (bad z e).testBit t = true) : (mstep bad N t z k e A).testBit w = true := by
  unfold mstep
  rw [bitAt_eq, h]
  change (A ||| mm N k e).testBit w = true
  rw [Nat.testBit_or, mm_bit he hw hd, Bool.or_true]

theorem mhit_cons (bad : ℕ → ℕ → ℕ) (N t z : ℕ) (zs : List ℕ) (k : ℕ) : mhit bad N t (z :: zs) k =
    mstep bad N t z k 4 (mstep bad N t z k 3 (mstep bad N t z k 2 (mstep bad N t z k 1
      (mstep bad N t z k 0 (mhit bad N t zs (k - 1)))))) := by
  have e : mhit bad N t (z :: zs) k = fz k (fun k => mstep bad N t z k 4 (mstep bad N t z k 3 (mstep bad N t z k 2
      (mstep bad N t z k 1 (mstep bad N t z k 0 (mhit bad N t zs (Nat.pred k))))))) := rfl
  rw [e, fz_eq]; rfl

/-- the digits of `w` in base 5, the head with weight `5 ^ (length - 1)` -/
def Digs (w : ℕ) : List ℕ → Prop
  | [] => True
  | e :: es => w / 5 ^ es.length % 5 = e ∧ Digs w es

/-- the number with the base 5 digits `es` -/
def wval : List ℕ → ℕ
  | [] => 0
  | e :: es => e * 5 ^ es.length + wval es

theorem wval_lt : ∀ es : List ℕ, (∀ e ∈ es, e < 5) → wval es < 5 ^ es.length
  | [], _ => by simp [wval]
  | e :: es, h => by
    have h1 := wval_lt es fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h e (by simp)
    simp only [wval, List.length_cons]
    rw [pow_succ]
    nlinarith

theorem digs_wval : ∀ (es : List ℕ) (a : ℕ), (∀ e ∈ es, e < 5) → Digs (a * 5 ^ es.length + wval es) es
  | [], _, _ => trivial
  | e :: es, a, h => by
    have h' : ∀ x ∈ es, x < 5 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := wval_lt es h'
    have h2 := h e (by simp)
    have e1 : a * 5 ^ (e :: es).length + wval (e :: es) = (a * 5 + e) * 5 ^ es.length + wval es := by
      simp only [wval, List.length_cons]; rw [pow_succ]; ring
    rw [e1]
    refine ⟨?_, digs_wval es _ h'⟩
    rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h1]; omega

/-- a vector whose digits are hit at the time `t` is in the mask of `t` -/
theorem mhit_bit {bad : ℕ → ℕ → ℕ} {N t w : ℕ} (hw : w < N) : ∀ zs es : List ℕ, zs.length = es.length →
    (∀ e ∈ es, e < 5) → Digs w es → ¬ NoHit bad t zs es → (mhit bad N t zs (zs.length - 1)).testBit w = true
  | [], [], _, _, _, h => absurd trivial h
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | z :: zs, e :: es, hl, h5, hd, h => by
    have hl' : zs.length = es.length := by simpa using hl
    rw [mhit_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases hb : (bad z e).testBit t = true
    · have hdk : w / 5 ^ zs.length % 5 = e := by rw [hl']; exact hd.1
      have he := h5 e (by simp)
      interval_cases e
      · exact mstep_keep (mstep_keep (mstep_keep (mstep_keep (mstep_hit (by norm_num) hw hdk hb))))
      · exact mstep_keep (mstep_keep (mstep_keep (mstep_hit (by norm_num) hw hdk hb)))
      · exact mstep_keep (mstep_keep (mstep_hit (by norm_num) hw hdk hb))
      · exact mstep_keep (mstep_hit (by norm_num) hw hdk hb)
      · exact mstep_hit (by norm_num) hw hdk hb
    · refine mstep_keep (mstep_keep (mstep_keep (mstep_keep (mstep_keep ?_))))
      exact mhit_bit hw zs es hl' (fun x hx => h5 x (List.mem_cons_of_mem _ hx)) hd.2
        fun hn => h ⟨Bool.eq_false_of_not_eq_true hb, hn⟩

theorem mloop_bit {bad : ℕ → ℕ → ℕ} {N w : ℕ} {zs es : List ℕ} (hw : w < N) (hl : zs.length = 9)
    (hl' : es.length = 9) (h5 : ∀ e ∈ es, e < 5) (hd : Digs w es) : ∀ (ts : List ℕ) (A : ℕ), A.testBit w = true →
    (∀ t ∈ ts, ¬ NoHit bad t zs es) → (mloop bad N zs ts A).testBit w = true
  | [], _, hA, _ => hA
  | t :: ts, A, hA, h => by
    change (mloop bad N zs ts (A &&& mhit bad N t zs 8)).testBit w = true
    refine mloop_bit hw hl hl' h5 hd ts _ ?_ fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have := mhit_bit (bad := bad) hw zs es (by rw [hl, hl']) h5 hd (h t (by simp))
    rw [hl] at this
    rw [Nat.testBit_and, hA, this]; rfl

theorem start_bit {N w : ℕ} (h1 : 1 ≤ w) (h2 : w < N) : (2 ^ N - 2).testBit w = true := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [show 2 ^ (n + 1) - 2 = 2 ^ 1 * (2 ^ n - 1) by rw [pow_succ]; omega, Nat.testBit_two_pow_mul,
    decide_eq_true (show m + 1 ≥ 1 by omega), Nat.add_sub_cancel, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show m < n by omega)]
  rfl

/-- if no vector is left, some time hits no speed (stated for any number of bits) -/
theorem mloop_zero {bad : ℕ → ℕ → ℕ} {N w : ℕ} {zs es ts : List ℕ} (h1 : 1 ≤ w) (hw : w < N) (hl : zs.length = 9)
    (hl' : es.length = 9) (h5 : ∀ e ∈ es, e < 5) (hd : Digs w es)
    (hz : mzero bad N zs ts = true) :
    ¬ ∀ t ∈ ts, ¬ NoHit bad t zs es := by
  intro hall
  have := mloop_bit hw hl hl' h5 hd ts _ (start_bit h1 hw) hall
  rw [show mloop bad N zs ts (2 ^ N - 2) = 0 from Nat.eq_of_beq_eq_true hz, Nat.zero_testBit] at this
  exact absurd this (by decide)

theorem AllIn.get : ∀ {D es : List ℕ}, AllIn D es → ∀ k (h1 : k < D.length) (h2 : k < es.length),
    D[k].testBit es[k] = true ∧ es[k] < 5
  | [], [], _, k, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _, _ => ⟨h.1, h.2.1⟩
  | _ :: _, _ :: _, h, k + 1, h1, h2 => by
    have := AllIn.get h.2.2 k (by simpa using h1) (by simpa using h2)
    simpa using this
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- a digit bounds the number from below -/
theorem wval_pos : ∀ es : List ℕ, (∃ e ∈ es, e ≠ 0) → 1 ≤ wval es
  | [], h => by obtain ⟨e, he, _⟩ := h; simp at he
  | e :: es, h => by
    simp only [wval]
    by_cases he : e = 0
    · obtain ⟨x, hx, hx0⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd he hx0
      · have := wval_pos es ⟨x, hx, hx0⟩; omega
    · have : 0 < e * 5 ^ es.length := Nat.mul_pos (Nat.pos_of_ne_zero he) (by positivity)
      omega

/-- the vectors of the symmetric shapes: nonzero, first digit 0 or 1 -/
theorem wval_dsym {i0 : ℕ} (hi : i0 < 9) {es : List ℕ} (h : AllIn (Dsym i0) es) :
    es.length = 9 ∧ (∀ e ∈ es, e < 5) ∧ 1 ≤ wval es ∧ wval es < 781250 := by
  have hl : es.length = 9 := by rw [← h.len, Dsym_length]
  have hget := fun k (hk : k < 9) => h.get k (by rw [Dsym_length]; exact hk) (by rw [hl]; exact hk)
  have h5 : ∀ e ∈ es, e < 5 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact (hget k (by omega)).2
  refine ⟨hl, h5, ?_, ?_⟩
  · apply wval_pos
    refine ⟨es[i0]'(by omega), List.getElem_mem _, fun h0 => ?_⟩
    have := (hget i0 hi).1
    rw [Dsym_get i0 i0 hi, h0, if_neg (by omega), if_pos rfl] at this
    exact absurd this (by decide)
  · have h0 := hget 0 (by norm_num)
    rw [Dsym_get i0 0 (by norm_num)] at h0
    match es, hl, h5, h0 with
    | e :: es, hl, h5, h0 =>
      simp only [List.getElem_cons_zero] at h0
      have he : e ≤ 1 := by
        obtain ⟨h1, h2⟩ := h0
        rcases Nat.eq_zero_or_pos i0 with hi0 | hi0
        · rw [if_neg (by omega), if_pos hi0.symm] at h1
          interval_cases e <;> first | omega | exact absurd h1 (by decide)
        · rw [if_pos hi0] at h1
          interval_cases e <;> first | omega | exact absurd h1 (by decide)
      have hl' : es.length = 8 := by simpa using hl
      have := wval_lt es fun x hx => h5 x (List.mem_cons_of_mem _ hx)
      simp only [wval]
      rw [hl'] at this ⊢
      norm_num at this ⊢
      omega

/-- The mask check finds an open time for every digit vector of the symmetric shapes. -/
theorem msk10_sound {p g v : ℕ} {ls ts : List ℕ} (hl : ls.length = 9) (h : msk10 p g ls v ts = true) {i0 : ℕ}
    (hi : i0 < 9) {es : List ℕ} (hin : AllIn (Dsym i0) es) :
    ∃ t, (R0 p).testBit t = true ∧ NoHit (badz p g) t (zsOf ls v) es := by
  obtain ⟨hlen, h5, hw1, hw2⟩ := wval_dsym hi hin
  unfold msk10 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ht, hz⟩ := h
  by_contra hno
  have hall : ∀ t ∈ ts, ¬ NoHit (badz p g) t (zsOf ls v) es := by
    intro t htm hn
    refine hno ⟨t, ?_, hn⟩
    have h1 : t < nt p := by
      have := List.all_eq_true.mp ht t htm
      rwa [Nat.blt_eq] at this
    change (2 ^ (nt p) - 1).testBit t = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true h1]
  have hzl : (zsOf ls v).length = 9 := by unfold zsOf; rw [zsA_len]; exact hl
  have hd : Digs (wval es) es := by simpa using digs_wval es 0 h5
  exact mloop_zero (bad := badz p g) (N := 781250) (w := wval es) (zs := zsOf ls v) (es := es) (ts := ts)
    hw1 hw2 hzl hlen h5 hd hz hall

/-- A hard list: every empty allowed lane is in `Vs`, and each of them passes the mask check with some times. -/
theorem hardLLm {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {L Vs : List ℕ} (hl : L.length = 9)
    (hls : ∀ i ∈ L, i < p / 2) (hz : zcov p g L Vs = true)
    (hs : ∀ v ∈ Vs, ∃ ts, msk10 p g L v ts = true) : LL p g L := by
  intro ys hys ha
  obtain ⟨hlen, -, -⟩ := spd_facts hl hls hys
  have ha' := ha
  obtain ⟨c1, c2, c3, c4, _⟩ := ha
  have hv512 : pcode ys < 512 := by have := pcode_lt ys; rw [hlen] at this; exact this
  have hok : okPop (pcode ys) = true := okPop_pcode hlen c1 c2
  by_cases hG : (guard p (lanes p g L 0)).testBit (lw p * pcode ys) = true
  · exact lane_win hp h5 hl hls hys hG
  · rw [Bool.not_eq_true] at hG
    have hzb : (zmask p g L).testBit (lw p * pcode ys) = true := by
      unfold zmask; rw [xor_land_bit, alw_bit p hv512, hok, hG]; rfl
    have hvm : (vmask p Vs).testBit (lw p * pcode ys) = true := by
      unfold zcov at hz
      have h0 := Nat.eq_of_beq_eq_true hz
      have := congrArg (fun x => x.testBit (lw p * pcode ys)) h0
      simp only [xor_land_bit, hzb, Nat.zero_testBit, Bool.true_and, Bool.not_eq_false'] at this
      exact this
    have hv := vmask_bit Vs hvm
    obtain ⟨w, i0, hi0, hw1, hw2, hw5, hin⟩ := norm5 hp h5 ys hlen c4
    obtain ⟨ts, hts⟩ := hs _ hv
    have hcw10 : Nat.Coprime w 10 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num]
      apply Nat.Coprime.mul_right
      · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
      · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega))
    have hdiv : ∀ d, d ∣ 10 → ∀ y, d ∣ w * y ↔ d ∣ y := by
      intro d hd y
      have hcw : Nat.Coprime d w := Nat.Coprime.coprime_dvd_left hd hcw10.symm
      exact ⟨fun h => hcw.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h w⟩
    obtain ⟨t, ht0, hn⟩ := msk10_sound hl hts hi0 hin
    have hys' : (ys.map (w * ·)).map (· % p) = L.map (fun i => g ^ i % p) := by
      rw [← hys, List.map_map]
      congr 1; funext y
      simp only [Function.comp]
      rw [Nat.mul_mod, hw1, Nat.one_mul, Nat.mod_mod]
    rw [← pcode_mul hw2 ys] at hn
    obtain ⟨s, hs'⟩ := lev_win hp h5 hl hls hys' ht0 hn
    refine ⟨s * w, fun y hy => ?_⟩
    have := hs' (w * y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
    rwa [show s * (w * y) = s * w * y by ring] at this

/-- a list settled by the parity lanes alone -/
theorem fast_LL {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {ls : List ℕ} (hl : ls.length = 9) (hls : ∀ i ∈ ls, i < p / 2)
    (h : fastOK p g ls = true) : LL p g ls := by
  refine hardLLm hp h5 (Vs := []) hl hls ?_ (by simp)
  have h0 : zmask p g ls = 0 := Nat.eq_of_beq_eq_true h
  change Nat.beq (Nat.xor (zmask p g ls) (Nat.land (zmask p g ls) (vmask p []))) 0 = true
  rw [h0]; change Nat.beq (Nat.xor 0 (Nat.land 0 0)) 0 = true; rfl

theorem hardOK_sound {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {L : List ℕ} {V : List (ℕ × List ℕ)}
    (h : hardOK p g L V = true) : LL p g L := by
  unfold hardOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine hardLLm hp h5 (Nat.eq_of_beq_eq_true h1) (fun i hi => ?_) h3 fun v hv => ?_
  · have := List.all_eq_true.mp h2 i hi
    rw [Nat.blt_eq] at this; exact this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ⟨x.2, List.all_eq_true.mp h4 x hx⟩

theorem hardsOK_sound {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) : ∀ (Ls : List (List ℕ)) (Vs : List (List (ℕ × List ℕ))),
    hardsOK p g Ls Vs = true → ∀ L ∈ Ls, LL p g L
  | [], _, _ => by simp
  | _ :: _, [], h => by change false = true at h; exact absurd h (by decide)
  | L :: Ls, V :: Vs, h => by
    change (hardOK p g L V && hardsOK p g Ls Vs) = true at h
    rw [Bool.and_eq_true] at h
    intro L' hL'
    rcases List.mem_cons.mp hL' with rfl | hL'
    · exact hardOK_sound hp h5 h.1
    · exact hardsOK_sound hp h5 Ls Vs h.2 L' hL'

/-- the hard lists from number `a` on -/
def From (p g : ℕ) (HL : List (List ℕ)) (a : ℕ) : Prop := ∀ L ∈ HL.drop a, LL p g L

theorem From.nil {p g : ℕ} {HL : List (List ℕ)} {a : ℕ} (h : Nat.ble HL.length a = true) : From p g HL a := by
  intro L hL
  rw [List.drop_eq_nil_of_le (Nat.le_of_ble_eq_true h)] at hL; simp at hL

theorem From.cons {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {HL : List (List ℕ)} {a m : ℕ} {Vs : List (List (ℕ × List ℕ))}
    (h : hardsOK p g ((HL.drop a).take m) Vs = true) (t : From p g HL (a + m)) : From p g HL a := by
  intro L hL
  rw [← List.take_append_drop m (HL.drop a), List.mem_append, List.drop_drop] at hL
  rcases hL with hL | hL
  · exact hardsOK_sound hp h5 _ _ h L hL
  · exact t L hL

/-- The lift inside the search, with the hard lists proved by digit masks. -/
theorem liftH_spec3 {p g : ℕ} (hp : p.Prime) (h5 : 5 < p) {HL : List (List ℕ)}
    (hHL : From p g HL 0) : LogLiftSpec p g (liftH p g HL) := by
  intro ls hl hls hlift ys hys ha
  unfold liftH at hlift
  rcases Bool.or_eq_true_iff.mp hlift with hf | he
  · exact fast_LL hp h5 hl hls hf ys hys ha
  · exact LL_perm (isort_perm ls).symm (hHL _ (List.elem_iff.mp he)) ys hys ha

end L10

/-! ### p = 241 -/

def HL241 : List (List ℕ) := [[0, 1, 4, 12, 18, 20, 62, 70, 90], [0, 1, 4, 12, 18, 30, 62, 70, 90]]
def HV241_0 : List (List (ℕ × List ℕ)) := [[(87, [241,253,254,260,272,275,300,308,309,313,326,336,337,344,352,375,377,401,402,416,460,464,486,496,497,508,529,536,542,544,557,565,578,584,594,595,601,649,665,675,981,984,987,1005,2401])], [(87, [253,254,260,286,304,308,316,329,337,372,374,375,471,508,525,526,529,549,553,555,567,575,595,629,637,640,641,643,654,691,693,711,719,793,797,804,809,812,829,906,931,1005,1027,2401])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm241_0 : PLift (L10.hardsOK 241 7 (List.take 2 (List.drop 0 HL241)) HV241_0 = true) := ⟨by decide +kernel⟩
theorem hardAll241 : L10.From 241 7 HL241 0 := by
  have hp : Nat.Prime 241 := by norm_num
  have h5 : 5 < 241 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm241_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds241 : List ℕ := [0, 4, 1, 30, 35, 46, 51, 54, 59, 2, 3, 9, 11, 12, 16, 18, 19, 21, 22, 24, 26, 27, 28, 29, 34, 36, 40, 41, 43, 44, 49, 52, 55, 60, 5, 6, 7, 10, 13, 14, 15, 17, 23, 32, 33, 37, 39, 45, 47, 48, 53, 56, 20, 31, 38, 42, 57, 25, 8, 58, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_0 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 0 0 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_1 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 0 21 63 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_2 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 0 63 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_3 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 0 89 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_4 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_5 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 2 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_6 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 13 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_7 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 21 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_8 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 33 41 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_9 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 41 63 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_10 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 63 72 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_11 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 72 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_12 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 86 112 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_13 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 1 112 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_14 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 2 0 19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_15 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 2 19 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_16 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 2 29 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_17 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 2 55 74 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_18 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 2 74 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_19 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 2 111 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_20 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 3 0 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_21 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 3 49 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_22 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 3 78 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_23 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 4 0 64 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_24 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 4 64 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_25 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 5 0 100 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_26 : PLift (slice 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 5 100 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_27 : PLift (seg 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 6 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch241_28 : PLift (seg 120 2596189635526420599009658405130259 ((L10.liftH 241 7 HL241)) ds241 8 53 = true) := ⟨by decide +kernel⟩
theorem case241 : PrimeCase 241 :=
  prime_case10 (g := 7) (lift := (L10.liftH 241 7 HL241)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll241) (logSearch_of_spec9 <| search_spec9 (BM := 2596189635526420599009658405130259) (ds := ds241) [(1, [21, 63, 89, 120]), (1, [2, 13, 21, 33, 41, 63, 72, 86, 112, 120]), (1, [19, 29, 55, 74, 111, 120]), (1, [49, 78, 120]), (1, [64, 120]), (1, [100, 120]), (2, []), (53, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch241_0.down, ⟨srch241_1.down, ⟨srch241_2.down, ⟨srch241_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch241_4.down, ⟨srch241_5.down, ⟨srch241_6.down, ⟨srch241_7.down, ⟨srch241_8.down, ⟨srch241_9.down, ⟨srch241_10.down, ⟨srch241_11.down, ⟨srch241_12.down, ⟨srch241_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch241_14.down, ⟨srch241_15.down, ⟨srch241_16.down, ⟨srch241_17.down, ⟨srch241_18.down, ⟨srch241_19.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩, ⟨⟨srch241_20.down, ⟨srch241_21.down, ⟨srch241_22.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch241_23.down, ⟨srch241_24.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch241_25.down, ⟨srch241_26.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch241_27.down, ⟨srch241_28.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 251 -/

def HL251 : List (List ℕ) := [[0, 1, 5, 16, 32, 80, 95, 110, 123], [0, 4, 32, 37, 56, 79, 85, 122, 124]]
def HV251_0 : List (List (ℕ × List ℕ)) := [[(285, [268,273,281,291,295,300,318,326,345,349,366,393,425,429,434,444,476,478,493,496,512,513,518,526,537,550,553,556,561,569,579,607,619,633,640,660,666,701,706,707,811,818,936,1009,1023,1050,2501])], [(474, [274,288,290,299,301,307,334,339,343,356,380,421,443,479,493,521,554,560,571,584,590,623,645,673,681,684,705,748,809,810,825,853,921,935,942,953,1018,1037,1067,1079,1143,1152,1163])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm251_0 : PLift (L10.hardsOK 251 6 (List.take 2 (List.drop 0 HL251)) HV251_0 = true) := ⟨by decide +kernel⟩
theorem hardAll251 : L10.From 251 6 HL251 0 := by
  have hp : Nat.Prime 251 := by norm_num
  have h5 : 5 < 251 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm251_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds251 : List ℕ := [0, 32, 2, 13, 18, 45, 1, 17, 21, 23, 26, 28, 36, 37, 38, 42, 44, 47, 48, 51, 52, 56, 58, 59, 60, 62, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 22, 25, 27, 29, 33, 34, 35, 40, 41, 43, 49, 50, 53, 54, 57, 61, 24, 30, 46, 55, 14, 39, 16, 31, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_0 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 0 0 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_1 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 0 17 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_2 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 0 66 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_3 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 0 111 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_4 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 0 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_5 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 6 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_6 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 11 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_7 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 17 22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_8 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 22 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_9 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 33 58 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_10 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 58 72 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_11 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 72 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_12 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 81 97 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_13 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 97 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_14 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 111 124 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_15 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 1 124 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_16 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 2 0 14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_17 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 2 14 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_18 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 2 29 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_19 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 2 70 108 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_20 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 2 108 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_21 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 3 0 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_22 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 3 30 56 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_23 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 3 56 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_24 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 4 0 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_25 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 4 33 122 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_26 : PLift (slice 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 4 122 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_27 : PLift (seg 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_28 : PLift (seg 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_29 : PLift (seg 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 7 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch251_30 : PLift (seg 125 10679582468916610617294516792609424419 ((L10.liftH 251 6 HL251)) ds251 10 53 = true) := ⟨by decide +kernel⟩
theorem case251 : PrimeCase 251 :=
  prime_case10 (g := 6) (lift := (L10.liftH 251 6 HL251)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll251) (logSearch_of_spec9 <| search_spec9 (BM := 10679582468916610617294516792609424419) (ds := ds251) [(1, [17, 66, 111, 125]), (1, [6, 11, 17, 22, 33, 58, 72, 81, 97, 111, 124, 125]), (1, [14, 29, 70, 108, 125]), (1, [30, 56, 125]), (1, [33, 122, 125]), (1, []), (1, []), (3, []), (53, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch251_0.down, ⟨srch251_1.down, ⟨srch251_2.down, ⟨srch251_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch251_4.down, ⟨srch251_5.down, ⟨srch251_6.down, ⟨srch251_7.down, ⟨srch251_8.down, ⟨srch251_9.down, ⟨srch251_10.down, ⟨srch251_11.down, ⟨srch251_12.down, ⟨srch251_13.down, ⟨srch251_14.down, ⟨srch251_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch251_16.down, ⟨srch251_17.down, ⟨srch251_18.down, ⟨srch251_19.down, ⟨srch251_20.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch251_21.down, ⟨srch251_22.down, ⟨srch251_23.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch251_24.down, ⟨srch251_25.down, ⟨srch251_26.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch251_27.down, ⟨srch251_28.down, ⟨srch251_29.down, ⟨srch251_30.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 257 -/

def HL257 : List (List ℕ) := [[0, 1, 2, 16, 48, 49, 55, 85, 96]]
def HV257_0 : List (List (ℕ × List ℕ)) := [[(199, [266,271,278,280,283,287,294,296,332,334,352,370,393,404,408,409,416,418,430,443,471,518,527,530,531,544,553,566,567,587,625,641,660,662,667,684,716,747,762,846,915,1003,1136,1222,1264,2561])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm257_0 : PLift (L10.hardsOK 257 3 (List.take 1 (List.drop 0 HL257)) HV257_0 = true) := ⟨by decide +kernel⟩
theorem hardAll257 : L10.From 257 3 HL257 0 := by
  have hp : Nat.Prime 257 := by norm_num
  have h5 : 5 < 257 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm257_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds257 : List ℕ := [0, 2, 3, 16, 37, 43, 44, 8, 9, 11, 15, 21, 24, 25, 26, 29, 30, 34, 38, 45, 46, 49, 50, 51, 52, 53, 56, 57, 63, 64, 4, 5, 6, 7, 10, 12, 13, 14, 17, 18, 19, 22, 23, 27, 28, 35, 36, 39, 40, 41, 42, 54, 55, 58, 59, 61, 62, 20, 31, 32, 33, 60, 1, 47, 48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_0 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 0 0 50 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_1 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 0 50 126 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_2 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 0 126 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_3 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 0 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_4 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 6 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_5 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 21 52 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_6 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 52 59 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_7 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 59 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_8 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 89 107 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_9 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 1 107 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_10 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 2 0 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_11 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 2 27 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_12 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 2 60 110 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_13 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 2 110 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_14 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 3 0 57 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_15 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 3 57 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_16 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 4 0 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_17 : PLift (slice 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 4 119 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_18 : PLift (seg 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_19 : PLift (seg 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 6 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch257_20 : PLift (seg 128 43948990193497175922486884467868893223 ((L10.liftH 257 3 HL257)) ds257 8 57 = true) := ⟨by decide +kernel⟩
theorem case257 : PrimeCase 257 :=
  prime_case10 (g := 3) (lift := (L10.liftH 257 3 HL257)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll257) (logSearch_of_spec9 <| search_spec9 (BM := 43948990193497175922486884467868893223) (ds := ds257) [(1, [50, 126, 128]), (1, [6, 21, 52, 59, 89, 107, 128]), (1, [27, 60, 110, 128]), (1, [57, 128]), (1, [119, 128]), (1, []), (2, []), (57, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch257_0.down, ⟨srch257_1.down, ⟨srch257_2.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch257_3.down, ⟨srch257_4.down, ⟨srch257_5.down, ⟨srch257_6.down, ⟨srch257_7.down, ⟨srch257_8.down, ⟨srch257_9.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch257_10.down, ⟨srch257_11.down, ⟨srch257_12.down, ⟨srch257_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch257_14.down, ⟨srch257_15.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch257_16.down, ⟨srch257_17.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch257_18.down, ⟨srch257_19.down, ⟨srch257_20.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 263 -/

def HL263 : List (List ℕ) := [[0, 9, 10, 31, 32, 77, 81, 90, 110], [0, 9, 18, 31, 32, 77, 81, 90, 110], [0, 21, 30, 31, 52, 53, 98, 102, 111]]
def HV263_0 : List (List (ℕ × List ℕ)) := [[(345, [287,317,326,333,339,346,349,368,373,376,385,398,416,449,452,463,469,470,488,550,555,565,580,584,589,599,601,617,629,638,648,656,667,677,682,748,749,759,771,841,971,974,1258,2621])], [(345, [271,272,285,287,301,312,345,382,400,410,426,429,430,446,449,460,478,492,503,538,550,551,565,607,617,622,638,647,650,656,662,677,719,736,748,754,779,971,998,1034,1050,1074,1235,2621])], [(179, [266,271,278,285,312,330,347,355,382,400,420,425,434,452,454,470,518,540,556,563,584,598,606,608,611,648,685,706,718,729,742,748,827,845,895,905,1013,1035,1083,1214,1263,2621])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm263_0 : PLift (L10.hardsOK 263 5 (List.take 3 (List.drop 0 HL263)) HV263_0 = true) := ⟨by decide +kernel⟩
theorem hardAll263 : L10.From 263 5 HL263 0 := by
  have hp : Nat.Prime 263 := by norm_num
  have h5 : 5 < 263 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 3) hp h5 hm263_0.down <|
    L10.From.nil (a := 3) (by decide +kernel)
def ds263 : List ℕ := [0, 31, 20, 29, 41, 46, 52, 4, 6, 16, 18, 19, 22, 28, 32, 39, 40, 43, 55, 64, 65, 1, 5, 7, 8, 10, 11, 14, 15, 17, 21, 23, 24, 26, 27, 30, 34, 36, 38, 42, 44, 45, 47, 48, 49, 51, 53, 54, 56, 57, 58, 60, 2, 3, 12, 13, 25, 33, 61, 62, 63, 35, 37, 9, 50, 59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_0 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 0 0 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_1 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 0 29 52 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_2 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 0 52 106 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_3 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 0 106 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_4 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 0 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_5 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 3 26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_6 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 26 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_7 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 36 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_8 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 44 51 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_9 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 51 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_10 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 60 80 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_11 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 80 101 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_12 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 101 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_13 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 1 119 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_14 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 2 0 15 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_15 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 2 15 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_16 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 2 36 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_17 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 2 43 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_18 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 2 78 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_19 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 3 0 28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_20 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 3 28 62 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_21 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 3 62 108 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_22 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 3 108 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_23 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 4 0 40 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_24 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 4 40 112 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_25 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 4 112 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_26 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 5 0 115 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_27 : PLift (slice 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 5 115 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_28 : PLift (seg 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_29 : PLift (seg 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 7 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch263_30 : PLift (seg 131 769291393529132993440186906459009712263 ((L10.liftH 263 5 HL263)) ds263 11 55 = true) := ⟨by decide +kernel⟩
theorem case263 : PrimeCase 263 :=
  prime_case10 (g := 5) (lift := (L10.liftH 263 5 HL263)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll263) (logSearch_of_spec9 <| search_spec9 (BM := 769291393529132993440186906459009712263) (ds := ds263) [(1, [29, 52, 106, 131]), (1, [3, 26, 36, 44, 51, 60, 80, 101, 119, 131]), (1, [15, 36, 43, 78, 131]), (1, [28, 62, 108, 131]), (1, [40, 112, 131]), (1, [115, 131]), (1, []), (4, []), (55, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch263_0.down, ⟨srch263_1.down, ⟨srch263_2.down, ⟨srch263_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch263_4.down, ⟨srch263_5.down, ⟨srch263_6.down, ⟨srch263_7.down, ⟨srch263_8.down, ⟨srch263_9.down, ⟨srch263_10.down, ⟨srch263_11.down, ⟨srch263_12.down, ⟨srch263_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch263_14.down, ⟨srch263_15.down, ⟨srch263_16.down, ⟨srch263_17.down, ⟨srch263_18.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch263_19.down, ⟨srch263_20.down, ⟨srch263_21.down, ⟨srch263_22.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch263_23.down, ⟨srch263_24.down, ⟨srch263_25.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch263_26.down, ⟨srch263_27.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch263_28.down, ⟨srch263_29.down, ⟨srch263_30.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 269 -/

def HL269 : List (List ℕ) := [[0, 25, 26, 50, 51, 52, 53, 69, 124]]
def HV269_0 : List (List (ℕ × List ℕ)) := [[(395, [272,273,276,283,285,308,327,340,345,347,356,383,390,412,424,437,443,446,472,503,510,523,544,546,550,554,558,576,579,593,617,638,646,682,699,770,771,793,797,1013,1262,2681])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm269_0 : PLift (L10.hardsOK 269 2 (List.take 1 (List.drop 0 HL269)) HV269_0 = true) := ⟨by decide +kernel⟩
theorem hardAll269 : L10.From 269 2 HL269 0 := by
  have hp : Nat.Prime 269 := by norm_num
  have h5 : 5 < 269 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm269_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds269 : List ℕ := [0, 50, 3, 17, 18, 19, 44, 51, 4, 21, 24, 28, 29, 30, 45, 46, 49, 52, 53, 55, 56, 57, 58, 59, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 47, 48, 54, 60, 61, 62, 63, 64, 65, 66, 2, 5, 6, 7, 8, 23, 27, 33, 38, 67, 25, 26, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_0 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 0 0 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_1 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 0 43 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_2 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 0 113 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_3 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_4 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 4 10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_5 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 10 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_6 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 21 76 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_7 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 76 91 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_8 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 91 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_9 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 1 113 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_10 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 2 0 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_11 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 2 30 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_12 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 2 75 95 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_13 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 2 95 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_14 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 3 0 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_15 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 3 43 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_16 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 3 111 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_17 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 4 0 106 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_18 : PLift (slice 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 4 106 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_19 : PLift (seg 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_20 : PLift (seg 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 6 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch269_21 : PLift (seg 134 340292143280729041796558242823422886687 ((L10.liftH 269 2 HL269)) ds269 8 60 = true) := ⟨by decide +kernel⟩
theorem case269 : PrimeCase 269 :=
  prime_case10 (g := 2) (lift := (L10.liftH 269 2 HL269)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll269) (logSearch_of_spec9 <| search_spec9 (BM := 340292143280729041796558242823422886687) (ds := ds269) [(1, [43, 113, 134]), (1, [4, 10, 21, 76, 91, 113, 134]), (1, [30, 75, 95, 134]), (1, [43, 111, 134]), (1, [106, 134]), (1, []), (2, []), (60, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch269_0.down, ⟨srch269_1.down, ⟨srch269_2.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch269_3.down, ⟨srch269_4.down, ⟨srch269_5.down, ⟨srch269_6.down, ⟨srch269_7.down, ⟨srch269_8.down, ⟨srch269_9.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch269_10.down, ⟨srch269_11.down, ⟨srch269_12.down, ⟨srch269_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch269_14.down, ⟨srch269_15.down, ⟨srch269_16.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch269_17.down, ⟨srch269_18.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch269_19.down, ⟨srch269_20.down, ⟨srch269_21.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 271 -/

def HL271 : List (List ℕ) := [[0, 1, 7, 19, 35, 38, 57, 99, 117]]
def HV271_0 : List (List (ℕ × List ℕ)) := [[(405, [289,293,300,302,314,321,324,336,339,341,342,353,431,433,437,466,477,480,506,524,547,550,554,563,574,575,582,588,592,604,617,626,629,630,634,635,641,652,655,666,669,685,709,728,752,753,780,787,802,2701])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm271_0 : PLift (L10.hardsOK 271 6 (List.take 1 (List.drop 0 HL271)) HV271_0 = true) := ⟨by decide +kernel⟩
theorem hardAll271 : L10.From 271 6 HL271 0 := by
  have hp : Nat.Prime 271 := by norm_num
  have h5 : 5 < 271 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm271_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds271 : List ℕ := [0, 7, 12, 25, 36, 57, 1, 9, 17, 28, 31, 45, 58, 59, 60, 2, 3, 4, 6, 10, 13, 14, 15, 16, 21, 23, 26, 27, 29, 33, 34, 35, 39, 40, 41, 44, 46, 47, 49, 52, 53, 54, 55, 62, 63, 64, 65, 67, 5, 8, 20, 22, 24, 30, 38, 42, 43, 48, 50, 51, 56, 61, 66, 11, 32, 18, 37, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_0 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 0 0 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_1 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 0 18 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_2 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 0 39 77 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_3 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 0 77 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_4 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_5 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 2 10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_6 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 10 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_7 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 18 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_8 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 21 31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_9 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 31 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_10 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 39 50 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_11 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 50 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_12 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 60 77 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_13 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 77 104 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_14 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 104 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_15 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 1 125 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_16 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 0 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_17 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 13 23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_18 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 23 34 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_19 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 34 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_20 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 53 74 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_21 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 74 107 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_22 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 2 107 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_23 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 3 0 51 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_24 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 3 51 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_25 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 3 69 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_26 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 3 89 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_27 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 4 0 50 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_28 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 4 50 97 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_29 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 4 97 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_30 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 5 0 124 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_31 : PLift (slice 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 5 124 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_32 : PLift (seg 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_33 : PLift (seg 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 7 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch271_34 : PLift (seg 135 27083031189150266885931677353542058627 ((L10.liftH 271 6 HL271)) ds271 9 59 = true) := ⟨by decide +kernel⟩
theorem case271 : PrimeCase 271 :=
  prime_case10 (g := 6) (lift := (L10.liftH 271 6 HL271)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll271) (logSearch_of_spec9 <| search_spec9 (BM := 27083031189150266885931677353542058627) (ds := ds271) [(1, [18, 39, 77, 135]), (1, [2, 10, 18, 21, 31, 39, 50, 60, 77, 104, 125, 135]), (1, [13, 23, 34, 53, 74, 107, 135]), (1, [51, 69, 89, 135]), (1, [50, 97, 135]), (1, [124, 135]), (1, []), (2, []), (59, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch271_0.down, ⟨srch271_1.down, ⟨srch271_2.down, ⟨srch271_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch271_4.down, ⟨srch271_5.down, ⟨srch271_6.down, ⟨srch271_7.down, ⟨srch271_8.down, ⟨srch271_9.down, ⟨srch271_10.down, ⟨srch271_11.down, ⟨srch271_12.down, ⟨srch271_13.down, ⟨srch271_14.down, ⟨srch271_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch271_16.down, ⟨srch271_17.down, ⟨srch271_18.down, ⟨srch271_19.down, ⟨srch271_20.down, ⟨srch271_21.down, ⟨srch271_22.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch271_23.down, ⟨srch271_24.down, ⟨srch271_25.down, ⟨srch271_26.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch271_27.down, ⟨srch271_28.down, ⟨srch271_29.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch271_30.down, ⟨srch271_31.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch271_32.down, ⟨srch271_33.down, ⟨srch271_34.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 277 -/

def HL277 : List (List ℕ) := [[0, 9, 13, 18, 41, 50, 91, 129, 130]]
def HV277_0 : List (List (ℕ × List ℕ)) := [[(468, [279,281,289,291,294,328,339,350,360,365,372,375,383,387,390,393,404,419,428,438,448,498,502,506,525,587,607,613,616,617,647,656,658,729,732,734,747,752,757,768,781,797,812,821,1022,1041,1374,2761])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm277_0 : PLift (L10.hardsOK 277 5 (List.take 1 (List.drop 0 HL277)) HV277_0 = true) := ⟨by decide +kernel⟩
theorem hardAll277 : L10.From 277 5 HL277 0 := by
  have hp : Nat.Prime 277 := by norm_num
  have h5 : 5 < 277 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm277_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds277 : List ℕ := [0, 13, 22, 27, 28, 38, 4, 23, 24, 29, 30, 33, 35, 40, 44, 53, 59, 64, 69, 1, 3, 6, 8, 10, 11, 12, 14, 15, 17, 19, 20, 21, 25, 26, 31, 36, 37, 39, 42, 43, 45, 46, 47, 48, 49, 51, 52, 55, 56, 58, 60, 62, 65, 67, 2, 5, 16, 18, 32, 34, 54, 57, 61, 63, 66, 7, 68, 41, 50, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_0 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 0 0 19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_1 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 0 19 73 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_2 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 0 73 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_3 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 0 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_4 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 9 14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_5 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 14 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_6 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 21 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_7 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 33 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_8 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 53 74 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_9 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 74 102 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_10 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 1 102 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_11 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 2 0 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_12 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 2 18 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_13 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 2 27 59 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_14 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 2 59 92 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_15 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 2 92 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_16 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 3 0 32 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_17 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 3 32 85 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_18 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 3 85 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_19 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 4 0 58 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_20 : PLift (slice 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 4 58 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_21 : PLift (seg 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_22 : PLift (seg 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_23 : PLift (seg 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 7 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch277_24 : PLift (seg 138 21429643319878659842477151761536647 ((L10.liftH 277 5 HL277)) ds277 10 60 = true) := ⟨by decide +kernel⟩
theorem case277 : PrimeCase 277 :=
  prime_case10 (g := 5) (lift := (L10.liftH 277 5 HL277)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll277) (logSearch_of_spec9 <| search_spec9 (BM := 21429643319878659842477151761536647) (ds := ds277) [(1, [19, 73, 138]), (1, [9, 14, 21, 33, 53, 74, 102, 138]), (1, [18, 27, 59, 92, 138]), (1, [32, 85, 138]), (1, [58, 138]), (1, []), (1, []), (3, []), (60, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch277_0.down, ⟨srch277_1.down, ⟨srch277_2.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch277_3.down, ⟨srch277_4.down, ⟨srch277_5.down, ⟨srch277_6.down, ⟨srch277_7.down, ⟨srch277_8.down, ⟨srch277_9.down, ⟨srch277_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch277_11.down, ⟨srch277_12.down, ⟨srch277_13.down, ⟨srch277_14.down, ⟨srch277_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch277_16.down, ⟨srch277_17.down, ⟨srch277_18.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch277_19.down, ⟨srch277_20.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch277_21.down, ⟨srch277_22.down, ⟨srch277_23.down, ⟨srch277_24.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 281 -/

def HL281 : List (List ℕ) := [[0, 1, 2, 42, 46, 52, 64, 65, 128]]
def HV281_0 : List (List (ℕ × List ℕ)) := [[(31, [281,285,295,297,309,311,363,364,365,381,384,394,413,449,473,479,505,521,527,544,552,554,563,574,578,580,591,600,610,654,706,715,721,749,755,758,772,790,807,825,832,1063,1367,2801])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm281_0 : PLift (L10.hardsOK 281 3 (List.take 1 (List.drop 0 HL281)) HV281_0 = true) := ⟨by decide +kernel⟩
theorem hardAll281 : L10.From 281 3 HL281 0 := by
  have hp : Nat.Prime 281 := by norm_num
  have h5 : 5 < 281 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm281_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds281 : List ℕ := [0, 2, 52, 5, 22, 25, 32, 38, 41, 42, 59, 65, 66, 3, 6, 10, 14, 15, 17, 18, 19, 20, 24, 26, 29, 30, 31, 33, 44, 45, 46, 47, 48, 51, 53, 54, 56, 58, 60, 61, 62, 67, 68, 69, 4, 7, 8, 9, 11, 16, 21, 23, 28, 34, 35, 36, 37, 39, 40, 43, 49, 50, 55, 57, 70, 12, 13, 27, 1, 63, 64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_0 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 0 0 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_1 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 0 27 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_2 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 0 44 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_3 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 0 66 129 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_4 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 0 129 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_5 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_6 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 4 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_7 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 5 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_8 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 6 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_9 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 29 37 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_10 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 37 45 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_11 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 45 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_12 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 49 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_13 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 55 67 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_14 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 67 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_15 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 69 95 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_16 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 95 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_17 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 116 132 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_18 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 1 132 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_19 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_20 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 4 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_21 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 27 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_22 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 38 47 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_23 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 47 58 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_24 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 58 67 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_25 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 67 107 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_26 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 107 130 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_27 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 2 130 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_28 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 3 0 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_29 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 3 24 41 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_30 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 3 41 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_31 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 3 89 126 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_32 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 3 126 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_33 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 4 0 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_34 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 4 55 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_35 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 4 81 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_36 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 5 0 64 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_37 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 5 64 127 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_38 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 5 127 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_39 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 6 0 106 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_40 : PLift (slice 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 6 106 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_41 : PLift (seg 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 7 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_42 : PLift (seg 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 8 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch281_43 : PLift (seg 140 1020941941315076253183824974698610950671 ((L10.liftH 281 3 HL281)) ds281 11 60 = true) := ⟨by decide +kernel⟩
theorem case281 : PrimeCase 281 :=
  prime_case10 (g := 3) (lift := (L10.liftH 281 3 HL281)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll281) (logSearch_of_spec9 <| search_spec9 (BM := 1020941941315076253183824974698610950671) (ds := ds281) [(1, [27, 44, 66, 129, 140]), (1, [4, 5, 6, 29, 37, 45, 49, 55, 67, 69, 95, 116, 132, 140]), (1, [4, 27, 38, 47, 58, 67, 107, 130, 140]), (1, [24, 41, 89, 126, 140]), (1, [55, 81, 140]), (1, [64, 127, 140]), (1, [106, 140]), (1, []), (3, []), (60, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch281_0.down, ⟨srch281_1.down, ⟨srch281_2.down, ⟨srch281_3.down, ⟨srch281_4.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch281_5.down, ⟨srch281_6.down, ⟨srch281_7.down, ⟨srch281_8.down, ⟨srch281_9.down, ⟨srch281_10.down, ⟨srch281_11.down, ⟨srch281_12.down, ⟨srch281_13.down, ⟨srch281_14.down, ⟨srch281_15.down, ⟨srch281_16.down, ⟨srch281_17.down, ⟨srch281_18.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch281_19.down, ⟨srch281_20.down, ⟨srch281_21.down, ⟨srch281_22.down, ⟨srch281_23.down, ⟨srch281_24.down, ⟨srch281_25.down, ⟨srch281_26.down, ⟨srch281_27.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch281_28.down, ⟨srch281_29.down, ⟨srch281_30.down, ⟨srch281_31.down, ⟨srch281_32.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch281_33.down, ⟨srch281_34.down, ⟨srch281_35.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch281_36.down, ⟨srch281_37.down, ⟨srch281_38.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch281_39.down, ⟨srch281_40.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch281_41.down, ⟨srch281_42.down, ⟨srch281_43.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 283 -/

def HL283 : List (List ℕ) := [[0, 1, 2, 18, 19, 36, 54, 92, 137], [0, 2, 35, 47, 73, 94, 118, 122, 133]]
def HV283_0 : List (List (ℕ × List ℕ)) := [[(391, [284,285,287,301,312,339,344,350,354,361,365,369,394,399,412,421,445,486,531,571,577,581,585,589,594,597,602,604,612,614,620,629,634,647,650,651,697,703,712,726,753,773,824,2821])], [(504, [289,307,317,326,329,340,374,384,409,440,455,465,507,525,549,620,621,628,653,655,686,689,697,744,764,776,796,821,827,872,927,955,1030,1044,1137,1139,1226,1253,1296,1300,1315,1372,1407,2821])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm283_0 : PLift (L10.hardsOK 283 3 (List.take 2 (List.drop 0 HL283)) HV283_0 = true) := ⟨by decide +kernel⟩
theorem hardAll283 : L10.From 283 3 HL283 0 := by
  have hp : Nat.Prime 283 := by norm_num
  have h5 : 5 < 283 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm283_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds283 : List ℕ := [0, 2, 54, 4, 5, 9, 16, 19, 20, 22, 27, 53, 62, 66, 8, 10, 15, 24, 25, 26, 30, 31, 32, 33, 38, 39, 40, 41, 43, 44, 45, 47, 48, 49, 50, 55, 56, 57, 58, 59, 61, 65, 67, 68, 69, 70, 3, 6, 7, 12, 13, 14, 21, 23, 28, 34, 37, 42, 46, 51, 52, 60, 63, 64, 11, 29, 35, 36, 1, 17, 18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_0 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 0 0 19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_1 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 0 19 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_2 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 0 44 129 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_3 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 0 129 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_4 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 0 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_5 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 7 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_6 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 9 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_7 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 18 25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_8 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 25 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_9 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 27 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_10 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 39 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_11 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 44 62 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_12 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 62 87 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_13 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 87 117 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_14 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 1 117 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_15 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_16 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 4 19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_17 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 19 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_18 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 30 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_19 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 44 93 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_20 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 93 132 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_21 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 2 132 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_22 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 3 0 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_23 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 3 13 31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_24 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 3 31 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_25 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 3 66 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_26 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 4 0 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_27 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 4 33 93 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_28 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 4 93 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_29 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 5 0 101 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_30 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 5 101 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_31 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 6 0 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_32 : PLift (slice 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 6 114 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_33 : PLift (seg 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 7 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_34 : PLift (seg 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 8 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch283_35 : PLift (seg 141 525736268576800364848697613766490391857167 ((L10.liftH 283 3 HL283)) ds283 10 61 = true) := ⟨by decide +kernel⟩
theorem case283 : PrimeCase 283 :=
  prime_case10 (g := 3) (lift := (L10.liftH 283 3 HL283)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll283) (logSearch_of_spec9 <| search_spec9 (BM := 525736268576800364848697613766490391857167) (ds := ds283) [(1, [19, 44, 129, 141]), (1, [7, 9, 18, 25, 27, 39, 44, 62, 87, 117, 141]), (1, [4, 19, 30, 44, 93, 132, 141]), (1, [13, 31, 66, 141]), (1, [33, 93, 141]), (1, [101, 141]), (1, [114, 141]), (1, []), (2, []), (61, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch283_0.down, ⟨srch283_1.down, ⟨srch283_2.down, ⟨srch283_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch283_4.down, ⟨srch283_5.down, ⟨srch283_6.down, ⟨srch283_7.down, ⟨srch283_8.down, ⟨srch283_9.down, ⟨srch283_10.down, ⟨srch283_11.down, ⟨srch283_12.down, ⟨srch283_13.down, ⟨srch283_14.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch283_15.down, ⟨srch283_16.down, ⟨srch283_17.down, ⟨srch283_18.down, ⟨srch283_19.down, ⟨srch283_20.down, ⟨srch283_21.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch283_22.down, ⟨srch283_23.down, ⟨srch283_24.down, ⟨srch283_25.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch283_26.down, ⟨srch283_27.down, ⟨srch283_28.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch283_29.down, ⟨srch283_30.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch283_31.down, ⟨srch283_32.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch283_33.down, ⟨srch283_34.down, ⟨srch283_35.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

end LR10

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LR10.case241
  · exact LR10.case251
  · exact LR10.case257
  · exact LR10.case263
  · exact LR10.case269
  · exact LR10.case271
  · exact LR10.case277
  · exact LR10.case281
  · exact LR10.case283
