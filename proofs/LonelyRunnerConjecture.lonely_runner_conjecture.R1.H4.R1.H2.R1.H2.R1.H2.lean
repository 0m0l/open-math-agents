import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.List.GetD

-- Reused by lts-wiki: OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1.H2 states the same proposition as OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H3_R1.H1,
-- solved in proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H1.lean (LTS d85f97a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d85f97a44c11c99ea0118933b528bf8e323ece3e/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1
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

/-! ### p = 89 -/

def HL89 : List (List ℕ) := [[0, 0, 3, 11, 14, 22, 25, 33, 36], [0, 0, 8, 11, 19, 22, 30, 33, 41], [0, 1, 2, 3, 5, 10, 17, 27, 29], [0, 1, 2, 3, 5, 12, 36, 38, 42], [0, 1, 2, 3, 5, 17, 18, 27, 38], [0, 1, 2, 3, 5, 17, 27, 29, 38], [0, 1, 2, 4, 5, 27, 36, 38, 41], [0, 1, 2, 4, 9, 16, 17, 26, 32], [0, 1, 2, 4, 9, 16, 26, 28, 43], [0, 1, 2, 4, 11, 35, 37, 41, 43], [0, 1, 2, 4, 16, 17, 26, 32, 37], [0, 1, 2, 4, 16, 17, 26, 37, 43], [0, 1, 2, 4, 16, 17, 32, 37, 42], [0, 1, 2, 4, 16, 26, 28, 37, 43], [0, 1, 2, 4, 17, 26, 27, 32, 37], [0, 1, 2, 4, 17, 27, 32, 37, 42], [0, 1, 2, 5, 6, 7, 26, 32, 37], [0, 1, 2, 5, 6, 26, 32, 35, 37], [0, 1, 2, 5, 7, 17, 26, 32, 37], [0, 1, 2, 5, 17, 18, 19, 27, 38], [0, 1, 2, 5, 26, 28, 32, 35, 37], [0, 1, 2, 9, 17, 20, 26, 27, 32], [0, 1, 2, 10, 21, 27, 28, 29, 32], [0, 1, 2, 16, 17, 20, 26, 32, 37], [0, 1, 2, 17, 20, 26, 27, 32, 37], [0, 1, 2, 21, 27, 32, 39, 40, 41], [0, 2, 3, 4, 5, 7, 14, 38, 40], [0, 2, 3, 4, 6, 18, 19, 34, 39], [0, 2, 3, 4, 6, 19, 29, 34, 39], [0, 2, 3, 5, 12, 14, 17, 18, 38], [0, 2, 3, 5, 12, 17, 36, 38, 42], [0, 2, 3, 6, 8, 10, 11, 20, 42], [0, 2, 3, 11, 14, 22, 25, 33, 36], [0, 2, 3, 12, 34, 36, 38, 39, 42], [0, 2, 3, 15, 17, 36, 38, 40, 42], [0, 2, 3, 20, 25, 34, 37, 39, 43], [0, 2, 3, 25, 34, 36, 39, 42, 43], [0, 2, 4, 5, 7, 14, 19, 38, 40], [0, 2, 4, 5, 8, 10, 12, 13, 22], [0, 2, 4, 5, 14, 36, 38, 40, 41], [0, 2, 4, 5, 17, 19, 38, 40, 42], [0, 2, 4, 6, 7, 19, 21, 40, 42], [0, 2, 4, 6, 8, 9, 21, 23, 42], [0, 2, 4, 6, 8, 10, 11, 23, 25], [0, 2, 4, 6, 8, 10, 23, 25, 32], [0, 2, 4, 6, 8, 21, 23, 30, 42], [0, 2, 4, 6, 8, 23, 26, 37, 43], [0, 2, 4, 6, 9, 10, 19, 29, 39], [0, 2, 4, 6, 19, 21, 28, 40, 42], [0, 2, 4, 6, 21, 24, 35, 41, 42], [0, 2, 4, 6, 21, 26, 36, 40, 41], [0, 2, 4, 7, 8, 17, 27, 37, 42], [0, 2, 4, 7, 8, 21, 36, 39, 41], [0, 2, 4, 7, 14, 31, 33, 38, 40], [0, 2, 4, 17, 19, 26, 38, 40, 42], [0, 2, 4, 19, 22, 33, 39, 40, 42], [0, 2, 4, 19, 24, 34, 38, 39, 42], [0, 2, 5, 6, 15, 25, 35, 40, 42], [0, 2, 5, 6, 19, 34, 37, 39, 42], [0, 2, 5, 6, 26, 32, 34, 35, 37], [0, 2, 5, 7, 9, 12, 13, 26, 41], [0, 2, 5, 7, 14, 28, 32, 38, 40], [0, 2, 5, 8, 9, 10, 12, 13, 35], [0, 2, 5, 8, 12, 13, 20, 27, 38], [0, 2, 5, 12, 14, 29, 32, 36, 38], [0, 2, 5, 12, 29, 31, 36, 38, 42], [0, 2, 5, 13, 16, 24, 27, 35, 38], [0, 2, 5, 14, 25, 26, 32, 35, 37], [0, 2, 5, 16, 23, 24, 27, 29, 38], [0, 2, 6, 7, 9, 10, 27, 32, 41], [0, 2, 6, 8, 9, 10, 11, 13, 20], [0, 2, 6, 8, 10, 11, 13, 20, 25], [0, 2, 6, 8, 10, 13, 20, 37, 39], [0, 2, 6, 8, 11, 13, 20, 34, 38], [0, 2, 6, 9, 11, 18, 19, 20, 23], [0, 2, 7, 9, 13, 15, 17, 20, 27], [0, 2, 7, 10, 14, 15, 20, 31, 40], [0, 2, 7, 14, 15, 24, 30, 42, 43], [0, 2, 7, 14, 15, 31, 33, 40, 41], [0, 2, 7, 14, 24, 26, 41, 42, 43], [0, 2, 8, 10, 13, 20, 22, 37, 40], [0, 2, 8, 11, 19, 22, 30, 33, 41], [0, 2, 9, 10, 11, 14, 15, 35, 41], [0, 2, 9, 10, 11, 14, 35, 37, 41], [0, 2, 9, 10, 13, 15, 20, 27, 28], [0, 2, 9, 10, 14, 15, 27, 35, 41], [0, 2, 9, 11, 14, 15, 35, 41, 43], [0, 2, 9, 11, 14, 23, 34, 35, 41], [0, 2, 9, 14, 33, 35, 39, 41, 43], [0, 2, 9, 17, 26, 27, 32, 35, 41], [0, 2, 9, 21, 23, 25, 27, 29, 31], [0, 2, 9, 23, 27, 33, 35, 39, 41], [0, 2, 9, 33, 35, 39, 41, 42, 43], [0, 2, 10, 13, 21, 24, 32, 35, 43], [0, 2, 11, 12, 19, 22, 29, 33, 36], [0, 2, 11, 17, 18, 19, 20, 22, 34], [0, 2, 11, 17, 19, 22, 33, 40, 41], [0, 2, 12, 17, 22, 26, 32, 40, 41], [0, 2, 12, 21, 27, 32, 39, 40, 41], [0, 2, 14, 15, 24, 30, 35, 42, 43], [0, 2, 14, 15, 24, 35, 41, 42, 43], [0, 2, 14, 15, 30, 35, 40, 42, 43], [0, 2, 14, 24, 26, 35, 41, 42, 43], [0, 2, 15, 17, 24, 36, 38, 40, 42], [0, 2, 15, 24, 25, 30, 35, 42, 43], [0, 2, 15, 25, 30, 35, 40, 42, 43], [0, 2, 17, 18, 19, 20, 22, 27, 34], [0, 2, 17, 20, 24, 26, 32, 34, 37], [0, 2, 17, 20, 31, 37, 38, 40, 42], [0, 2, 17, 22, 32, 36, 37, 40, 42], [0, 2, 21, 23, 25, 27, 29, 31, 32], [0, 3, 4, 11, 14, 22, 25, 33, 36], [0, 3, 6, 11, 14, 22, 25, 33, 36], [0, 3, 6, 14, 17, 25, 28, 36, 39], [0, 3, 7, 11, 14, 22, 25, 33, 36], [0, 3, 8, 11, 14, 22, 25, 33, 36], [0, 3, 10, 11, 14, 22, 25, 33, 36], [0, 3, 11, 14, 15, 22, 25, 33, 36], [0, 3, 11, 14, 17, 22, 25, 33, 36], [0, 3, 11, 14, 18, 22, 25, 33, 36], [0, 3, 11, 14, 19, 22, 25, 33, 36], [0, 3, 11, 14, 21, 22, 25, 33, 36], [0, 3, 11, 14, 22, 25, 26, 33, 36], [0, 3, 11, 14, 22, 25, 28, 33, 36], [0, 3, 11, 14, 22, 25, 29, 33, 36], [0, 3, 11, 14, 22, 25, 30, 33, 36], [0, 3, 11, 14, 22, 25, 32, 33, 36], [0, 3, 11, 14, 22, 25, 33, 36, 37], [0, 3, 11, 14, 22, 25, 33, 36, 39], [0, 3, 11, 14, 22, 25, 33, 36, 40], [0, 3, 11, 14, 22, 25, 33, 36, 41], [0, 3, 11, 14, 22, 25, 33, 36, 43], [0, 8, 11, 14, 19, 22, 30, 33, 41]]
def HV89_0 : List (List (ℕ × List ℕ)) := [[(509, [100,127,131,136,148,161,164,179,193,194,195,201,202,203,214,227,237,239,247,264,271,298,302,320,323,333,365,389,390,417,432,881]), (510, [94,116,117,128,140,149,154,158,160,182,183,187,188,189,193,213,227,229,241,272,273,276,301,305,325,329,336,345,349,352,362,363,370,393,396,408,412,427,436,881])], [(509, [94,100,120,121,122,126,152,169,185,193,210,214,241,251,252,257,259,271,279,282,298,308,329,356,364,388,392,396,405,424,881]), (510, [88,94,106,110,124,125,127,128,143,145,149,151,164,170,196,202,209,212,223,226,264,265,273,283,298,315,317,330,337,340,342,347,362,383,389,400,422,424,425,436,881])], [(490, [97,120,128,136,157,164,166,181,205,210,225,227,237,240,242,260,264,265,271,275,284,291,298,316,330,335,336,342,363,364,368,377,389,390,391,399,407,408,422,423,425,431,881])], [(197, [94,104,106,117,124,133,136,138,140,143,146,153,161,168,171,181,196,197,204,210,237,239,246,264,285,288,294,318,337,341,355,359,362,364,365,368,385,399,412,434,881])], [(398, [111,114,117,119,124,126,135,149,171,172,179,187,194,199,201,211,224,225,233,240,241,246,260,261,282,283,293,316,317,325,327,330,338,340,347,348,363,368,373,386,388,391,425,429,432,433,881])], [(506, [99,104,110,113,114,117,135,153,157,168,173,181,193,198,215,225,227,231,236,237,253,268,277,281,301,305,309,317,325,337,346,354,368,385,386,389,393,396,402,405,407,408,412,425,433,881])], [(494, [88,95,96,109,117,120,136,142,148,150,152,153,165,166,174,194,204,205,212,214,224,237,246,252,258,275,277,281,292,314,316,317,330,335,340,347,358,371,383,385,415,422,427,436,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_0 : PLift (L10.hardsOK 89 3 (List.take 7 (List.drop 0 HL89)) HV89_0 = true) := ⟨by decide +kernel⟩
def HV89_1 : List (List (ℕ × List ℕ)) := [[(314, [99,117,128,136,143,146,165,169,181,189,193,201,210,216,224,227,254,264,265,273,289,291,297,309,314,316,326,335,336,340,355,370,383,391,392,400,406,408,415,417,423,432,433,881]), (318, [92,94,95,96,104,124,126,140,145,148,149,153,168,169,202,208,227,229,230,242,244,245,269,284,287,291,305,316,324,328,331,340,344,345,357,358,364,373,377,389,396,397,408,881]), (373, [90,104,106,127,136,138,142,153,177,182,193,194,195,203,205,211,212,220,229,242,247,270,282,303,304,320,338,348,357,358,362,391,392,397,402,403,415,421,425,881]), (381, [104,112,113,128,129,143,225,232,251,257,266,272,285,298,300,302,310,315,320,332,338,345,348,351,355,357,377,390,391,393,399,400,404,408,416,425,881]), (509, [98,100,105,112,125,126,136,193,194,195,199,205,212,224,227,242,244,257,264,267,268,271,282,288,308,324,328,363,364,370,389,418,881])], [(245, [89,96,100,122,123,127,128,131,138,171,195,198,214,215,216,224,232,240,248,281,294,300,303,304,305,323,329,341,350,356,368,370,386,417,423,424,432,433,881])], [(354, [88,114,120,122,124,136,142,160,166,173,179,184,193,199,202,204,216,225,227,232,236,240,259,264,268,276,291,307,309,313,317,327,328,347,364,365,389,412,417,423,425,427,433,881])], [(327, [90,94,98,105,117,127,133,136,138,142,148,149,160,167,168,181,185,189,194,212,214,221,227,248,254,259,270,304,307,320,329,351,386,388,390,395,405,415,417,418,419,435,881]), (492, [91,92,106,108,115,116,137,140,143,144,160,163,166,168,173,187,189,193,198,202,233,251,253,268,277,283,291,301,309,317,319,327,330,334,348,352,355,387,389,392,417,423,433,881]), (493, [108,112,113,135,148,153,169,178,187,193,196,201,214,216,224,225,241,243,264,268,270,275,300,304,323,324,339,377,390,404,405,406,414,417,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_1 : PLift (L10.hardsOK 89 3 (List.take 4 (List.drop 7 HL89)) HV89_1 = true) := ⟨by decide +kernel⟩
def HV89_2 : List (List (ℕ × List ℕ)) := [[(199, [101,122,136,139,141,148,168,173,177,181,185,187,193,214,228,240,241,243,248,254,261,264,270,277,281,294,324,350,352,357,369,373,390,392,393,404,405,406,407,421,881])], [(236, [104,106,115,117,122,124,143,159,168,169,170,171,182,189,193,196,199,202,208,239,243,247,248,251,253,261,268,271,274,281,283,287,292,295,317,319,320,335,346,347,392,411,415,425,881]), (237, [98,100,105,112,123,136,143,144,145,179,184,193,194,208,212,243,253,259,279,282,289,318,328,341,358,362,370,387,391,392,402,405,406,415,418,419,425,881])], [(253, [90,91,98,105,106,123,125,126,139,142,149,193,201,228,240,259,282,288,294,303,305,316,343,346,358,362,386,389,390,392,400,403,404,405,407,415,881])], [(359, [94,104,111,122,128,133,136,153,166,173,184,194,199,204,210,214,227,228,241,242,243,248,253,254,261,299,317,318,341,343,364,385,388,404,415,418,432,434,881]), (434, [89,92,94,95,129,142,148,153,157,169,173,181,182,189,199,201,204,206,208,215,232,264,269,273,290,326,328,331,334,336,337,346,356,358,360,363,369,370,389,393,397,415,432,881]), (442, [94,115,139,148,154,166,168,170,179,181,184,202,210,221,224,227,230,240,246,254,258,261,273,277,291,298,311,314,321,327,333,336,352,376,390,391,402,414,416,417,418,429,881]), (444, [96,99,108,111,139,143,150,155,165,166,198,203,208,214,216,221,224,227,252,287,291,303,305,314,319,324,326,331,334,349,351,370,389,392,399,403,413,414,423,427,433,434,881]), (509, [99,104,108,112,113,143,169,179,181,194,195,196,206,215,221,237,246,251,295,299,303,315,320,333,338,348,351,363,370,385,397,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_2 : PLift (L10.hardsOK 89 3 (List.take 4 (List.drop 11 HL89)) HV89_2 = true) := ⟨by decide +kernel⟩
def HV89_3 : List (List (ℕ × List ℕ)) := [[(253, [94,125,127,136,147,163,195,214,225,232,239,259,279,282,295,300,303,306,310,315,320,335,339,346,358,363,364,365,370,393,415,421,429,434,881]), (346, [88,111,114,121,125,128,137,142,149,153,173,179,195,198,200,201,212,236,237,257,265,271,272,284,326,327,328,335,336,356,358,377,380,385,389,400,406,408,416,421,432,881])], [(343, [99,101,122,123,124,131,138,143,152,165,173,182,208,214,220,224,232,240,242,261,277,282,295,307,308,326,329,337,339,351,359,364,392,393,396,398,416,428,436,881]), (375, [101,105,117,121,123,124,131,138,148,161,163,181,196,210,214,216,219,220,227,237,242,252,261,277,295,307,309,383,391,404,416,419,424,425,881])], [(311, [105,106,123,125,130,131,138,148,149,153,155,182,189,193,194,196,204,221,224,227,230,239,242,246,251,254,271,310,320,323,329,340,351,368,386,403,408,881]), (439, [94,113,131,136,145,161,163,166,177,184,194,198,204,212,216,224,241,246,248,251,254,259,270,299,312,323,339,348,376,390,391,395,400,407,408,881])], [(506, [96,109,110,113,115,121,124,125,143,149,157,162,179,189,203,214,215,229,236,240,248,259,261,272,277,313,317,325,337,341,342,348,357,363,368,370,383,390,405,416,424,425,427,881])], [(390, [89,90,100,108,128,136,138,139,142,153,166,170,208,210,224,230,239,249,269,272,280,290,296,311,319,325,326,327,328,337,348,349,355,370,374,380,381,391,396,401,414,417,428,432,881])], [(437, [101,105,108,111,131,143,145,147,148,152,153,164,169,184,193,195,204,216,225,228,233,241,251,295,307,323,326,332,339,346,352,357,369,399,400,415,417,423,881]), (445, [93,111,117,135,152,181,201,210,220,236,239,240,248,264,279,285,302,304,306,307,315,341,343,359,363,368,377,391,399,404,414,418,434,436,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_3 : PLift (L10.hardsOK 89 3 (List.take 6 (List.drop 15 HL89)) HV89_3 = true) := ⟨by decide +kernel⟩
def HV89_4 : List (List (ℕ × List ℕ)) := [[(370, [95,98,99,106,110,119,120,126,132,150,169,171,202,205,209,224,229,232,240,241,272,276,281,317,320,326,334,336,340,347,354,363,370,378,383,390,400,402,403,425,427,433,436,881]), (378, [94,97,98,109,125,142,165,170,177,183,195,203,204,205,210,212,232,239,241,247,255,268,290,293,296,300,303,304,334,347,352,356,370,371,374,389,393,396,404,405,418,422,434,881])], [(216, [88,89,100,109,111,121,135,136,137,143,163,168,172,181,185,194,201,217,229,236,237,242,243,251,261,263,291,298,301,331,356,365,370,372,377,383,391,399,404,416,419,423,424,432,433])], [(327, [94,104,109,115,117,135,136,141,147,152,153,159,162,168,175,177,182,187,195,196,205,212,215,217,224,228,229,237,248,259,270,277,285,294,298,300,303,304,328,337,353,358,363,391,404,427,881]), (429, [99,112,126,127,153,163,166,176,181,184,198,199,201,214,215,227,232,236,237,239,257,259,267,279,281,285,288,320,331,336,345,350,358,377,389,392,406,421,423,432,434,881])], [(186, [96,112,115,120,142,153,160,180,184,189,194,196,210,220,225,227,239,268,272,285,296,319,328,330,331,335,341,342,346,349,352,356,358,369,373,385,390,400,407,415,422,427,432,881]), (359, [89,97,104,123,128,148,153,166,173,177,181,187,195,196,204,217,220,239,240,251,254,257,302,312,321,322,328,331,343,352,365,390,397,404,407,423,429,881]), (426, [89,98,99,109,114,127,128,149,165,169,170,176,189,194,195,196,227,236,251,254,257,263,267,272,287,289,297,311,333,346,348,362,370,383,390,392,397,402,403,404,422,424,436,881]), (442, [92,95,104,109,116,136,137,145,149,169,187,188,189,193,202,204,209,239,249,257,265,269,278,280,284,286,291,293,303,314,316,330,331,359,391,399,400,404,405,414,437,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_4 : PLift (L10.hardsOK 89 3 (List.take 4 (List.drop 21 HL89)) HV89_4 = true) := ⟨by decide +kernel⟩
def HV89_5 : List (List (ℕ × List ℕ)) := [[(490, [88,89,91,92,97,98,100,109,110,111,120,125,136,153,163,166,169,173,187,199,201,210,220,224,228,237,247,249,287,292,303,310,312,313,318,330,333,362,368,369,389,405,415,421,881]), (494, [88,94,97,98,106,107,119,128,138,145,158,171,176,189,195,208,237,239,240,261,266,273,282,284,291,293,325,333,344,356,368,369,377,389,396,397,402,406,419,422,423,433,881])], [(394, [91,95,98,106,114,137,150,160,163,166,173,184,185,186,208,216,228,243,247,251,253,268,276,290,291,297,319,325,349,358,366,368,369,381,388,389,397,412,414,415,425,428,429,881])], [(472, [94,95,104,120,139,157,160,163,166,168,173,196,205,212,228,239,241,246,247,253,254,264,271,276,285,309,325,330,335,336,337,343,370,373,386,388,389,392,397,422,429,434,881]), (474, [91,96,104,106,119,120,142,145,148,153,160,171,182,184,189,207,215,220,229,243,258,260,261,275,280,285,293,312,326,327,328,343,347,348,352,356,391,393,396,402,403,406,416,419,881])], [(181, [121,124,126,133,143,148,153,163,168,177,187,193,194,198,199,208,210,217,225,235,259,270,271,299,300,303,304,318,341,352,355,388,389,396,405,415,424,428,436,881]), (506, [88,96,98,125,132,135,136,149,151,168,169,172,178,184,199,201,215,217,243,249,251,259,260,261,277,281,283,284,300,320,335,337,349,362,369,373,388,389,396,406,412,416,418,881])], [(510, [91,100,116,135,141,142,144,157,173,177,184,186,197,216,217,223,226,239,241,265,280,286,290,295,308,328,330,344,347,348,355,356,358,363,383,400,422,423,429,435,436,881])], [(195, [90,98,99,101,104,108,121,127,128,135,139,161,163,165,169,171,193,195,204,208,212,243,255,279,303,305,307,310,315,337,343,346,351,352,358,388,390,392,406,432,881])], [(309, [108,112,122,126,129,149,159,165,185,187,195,210,221,240,254,259,275,278,298,331,341,343,345,355,357,364,373,385,388,390,404,406,407,415,417,419,422,427,429,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_5 : PLift (L10.hardsOK 89 3 (List.take 7 (List.drop 25 HL89)) HV89_5 = true) := ⟨by decide +kernel⟩
def HV89_6 : List (List (ℕ × List ℕ)) := [[(509, [99,106,113,123,145,148,155,163,193,199,201,202,205,215,233,235,240,241,249,254,299,306,338,339,355,369,386,406,407,415,421,881])], [(179, [91,98,101,112,113,117,121,123,128,131,146,187,201,204,205,221,225,237,247,251,257,266,268,286,288,298,299,302,315,322,359,362,377,383,390,404,406,424,429,432,881])], [(20, [95,97,98,99,108,114,119,157,165,188,189,204,205,208,214,217,220,241,246,247,253,265,271,272,274,284,292,298,311,320,321,325,326,328,330,331,333,334,355,369,397,399,410,423,881])], [(243, [105,112,122,129,135,137,138,142,146,152,184,195,202,212,228,239,240,247,264,271,299,304,320,328,329,331,337,350,357,358,386,402,408,414,421,422,428,881])], [(379, [89,108,113,127,132,139,142,165,171,212,214,229,230,241,242,253,261,264,275,279,306,310,316,318,320,324,328,329,331,333,337,343,345,356,357,358,363,368,399,404,415,428,435])], [(390, [91,94,100,109,110,113,115,142,143,150,157,169,170,171,181,182,184,191,195,203,210,214,221,224,229,236,237,242,249,292,321,326,327,344,348,355,356,385,396,403,421,424,434,881])], [(107, [89,100,101,105,111,121,123,128,145,147,162,163,195,199,202,212,215,217,220,225,241,243,252,261,264,267,277,278,282,295,300,306,315,320,352,373,397,421,439,881])], [(358, [94,95,96,97,104,107,124,125,126,137,143,168,171,173,200,205,208,241,248,253,259,265,284,309,321,325,356,370,377,385,388,391,400,408,414,418,422,423,425,427,434,881])], [(40, [98,108,109,119,124,139,142,153,156,157,168,170,172,179,181,201,203,216,220,221,230,236,247,253,261,293,334,337,342,346,352,355,370,385,389,392,397,400,402,405,415,423,424,434])], [(80, [89,97,109,123,124,132,137,153,157,158,171,189,195,201,202,203,204,212,227,229,241,246,247,259,264,268,269,301,316,331,333,342,347,350,358,363,365,406,414,415,418,422,423,425,433,434])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_6 : PLift (L10.hardsOK 89 3 (List.take 10 (List.drop 32 HL89)) HV89_6 = true) := ⟨by decide +kernel⟩
def HV89_7 : List (List (ℕ × List ℕ)) := [[(160, [95,97,98,107,110,113,119,124,145,149,173,185,187,194,195,199,203,206,208,224,227,229,243,247,249,257,283,286,290,313,333,352,356,357,363,364,385,390,392,396,423,433,434])], [(320, [91,94,110,111,124,139,157,163,168,181,185,198,201,230,243,250,268,276,277,283,286,292,293,298,303,309,316,325,331,335,347,349,365,370,386,391,392,399,400,404,408,415,427,429,433])], [(384, [96,99,104,109,111,114,120,124,125,126,128,136,145,187,198,217,229,233,252,253,272,274,280,281,309,314,321,323,330,331,334,336,346,348,355,357,369,373,388,391,399,405,415])], [(192, [97,114,116,132,133,138,149,168,184,198,201,214,215,225,230,247,249,254,257,261,263,264,277,284,290,298,303,309,314,334,348,357,364,377,390,392,405,406,415,417,419,421,427,428,436])], [(251, [94,106,111,117,122,125,128,138,165,177,198,201,202,203,204,205,233,241,243,254,315,322,329,346,364,382,386,392,400,405,419,421,423,436,881])], [(344, [99,107,108,124,126,136,139,142,144,150,166,177,189,203,205,208,215,220,221,227,228,230,236,237,239,241,251,261,283,297,299,325,327,334,341,342,404,423,429,432,881])], [(96, [88,99,100,113,115,142,143,166,171,177,184,187,198,202,224,227,242,243,247,264,278,293,301,305,314,333,337,340,346,352,355,356,364,370,377,379,390,405,406,412,415,418,424,427,432])], [(381, [105,107,131,138,146,169,189,203,212,214,224,241,248,254,257,261,264,266,294,299,300,302,303,333,345,356,362,369,373,386,389,402,406,407,416,421,422,436,881])], [(261, [89,94,98,106,121,123,126,158,159,162,171,177,195,202,215,236,243,253,254,261,266,288,289,295,300,302,306,307,308,323,324,329,332,333,343,348,373,378,392,405,416,881])], [(172, [92,99,106,109,117,128,137,138,157,166,168,179,184,210,224,225,230,232,239,240,257,264,269,285,291,296,301,313,319,325,327,333,364,373,376,393,404,406,416,418,433,436,437,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_7 : PLift (L10.hardsOK 89 3 (List.take 10 (List.drop 42 HL89)) HV89_7 = true) := ⟨by decide +kernel⟩
def HV89_8 : List (List (ℕ × List ℕ)) := [[(470, [91,96,98,108,125,128,130,136,137,148,150,177,185,199,205,210,229,248,261,271,286,289,292,305,309,311,328,335,336,356,357,359,368,370,388,400,405,407,408,414,415,428,434,881])], [(495, [100,105,106,135,138,179,182,203,224,229,230,232,240,251,259,278,294,310,322,389,393,402,403,404,405,410,419,421,427,436,881])], [(48, [94,96,98,108,113,117,119,124,144,145,157,170,184,185,196,214,215,216,221,229,241,247,253,257,263,264,269,281,286,292,305,319,334,342,347,355,368,369,370,396,419,422])], [(446, [92,94,100,104,105,110,125,128,139,144,148,153,169,184,186,187,194,199,201,228,232,241,254,274,277,283,285,286,306,319,331,335,336,344,348,364,365,380,391,414,419,422,881])], [(386, [89,95,99,107,115,116,119,125,132,148,166,169,177,184,194,237,249,261,264,271,272,273,280,283,290,295,301,311,313,331,337,347,349,355,363,364,367,370,383,390,402,404,424])], [(86, [94,97,115,126,136,166,172,182,193,195,203,204,205,220,221,225,230,273,281,284,286,287,313,328,331,335,336,337,349,356,359,363,368,369,392,397,403,410,417,418,422,427,881])], [(235, [91,98,99,101,106,111,123,131,133,140,144,189,194,199,232,249,252,254,288,294,299,323,332,337,352,355,359,363,373,386,389,390,396,403,404,408,417,425,429,881])], [(479, [100,101,108,111,125,126,139,146,152,166,193,199,211,254,257,261,298,307,359,369,393,400,402,403,404,408,415,424,881])], [(347, [123,129,131,136,143,148,153,171,173,187,196,198,205,212,227,251,259,263,264,299,302,304,308,345,351,373,385,392,396,403,417,418,423,424,432,881])], [(225, [100,105,117,121,122,125,126,127,130,131,138,161,163,165,168,185,201,208,236,251,254,259,267,275,278,281,282,302,308,313,331,332,333,341,362,363,390,408,414,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_8 : PLift (L10.hardsOK 89 3 (List.take 10 (List.drop 52 HL89)) HV89_8 = true) := ⟨by decide +kernel⟩
def HV89_9 : List (List (ℕ × List ℕ)) := [[(375, [101,108,127,129,135,153,155,168,169,190,199,215,216,232,247,252,256,262,268,277,305,333,339,341,352,355,357,365,370,377,412,414,417,422,432,881])], [(192, [92,94,114,117,119,126,128,157,201,208,217,221,227,239,240,243,246,249,254,261,272,273,274,281,295,314,317,321,334,337,348,357,364,365,368,369,385,386,395,396,399,402,429,433])], [(487, [94,97,99,101,105,112,126,131,133,136,138,165,184,193,201,210,216,227,261,268,288,299,307,343,345,348,356,362,369,391,404,407,418,423,881])], [(503, [89,98,100,121,127,130,136,139,149,168,173,221,224,230,239,262,271,300,332,357,391,400,404,407,415,424,425,429,436,881])], [(510, [98,108,111,115,116,129,163,164,171,179,214,216,225,231,237,242,249,257,260,267,276,283,287,301,305,313,324,340,344,347,352,355,370,372,373,378,392,393,433,436,881])], [(431, [90,125,139,141,182,195,217,221,228,232,240,243,268,299,303,304,305,308,320,338,346,348,352,365,377,383,389,397,402,408,414,415,419,423,881])], [(286, [98,100,104,121,136,143,144,148,172,177,187,202,203,213,214,215,217,222,230,241,242,249,252,257,270,277,283,290,295,298,316,317,331,337,342,347,377,383,403,419,425,429,436,881])], [(411, [91,98,102,108,121,122,145,163,184,193,196,214,219,224,228,229,232,239,251,254,277,288,298,307,310,318,337,339,348,357,358,377,390,396,399,400,404,405,408,414,419,429])], [(43, [106,116,133,135,136,142,165,168,179,193,208,217,227,236,239,246,247,252,253,261,278,298,307,322,323,337,339,345,348,351,352,364,369,391,396,400,404,406,408,416,423,881])], [(27, [99,104,121,125,129,130,133,142,147,148,155,184,187,189,193,201,204,208,221,232,236,239,254,257,270,271,285,300,326,331,357,368,377,386,394,402,417,418,422,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_9 : PLift (L10.hardsOK 89 3 (List.take 10 (List.drop 62 HL89)) HV89_9 = true) := ⟨by decide +kernel⟩
def HV89_10 : List (List (ℕ × List ℕ)) := [[(447, [112,130,133,144,153,171,195,216,217,219,237,247,248,281,285,298,300,303,312,318,324,326,328,333,368,373,390,397,399,407,414,427,428,881])], [(389, [96,104,106,124,125,127,133,146,171,177,179,194,212,217,230,248,252,257,275,279,285,298,300,343,348,355,362,370,373,383,390,397,407,421,423,424,428,881])], [(187, [106,122,123,138,142,147,160,162,187,196,201,202,214,228,233,253,254,264,270,326,329,345,346,350,359,365,377,390,392,399,400,403,407,412,421,422,881]), (443, [90,101,122,129,136,144,145,146,189,195,199,237,242,247,250,271,294,300,306,307,312,318,338,346,355,359,370,385,386,389,390,396,412,416,423,428,881])], [(255, [99,101,117,127,144,146,149,177,205,212,216,224,227,234,238,240,241,278,285,341,346,362,365,370,386,396,414,422,424,429,881])], [(487, [90,91,99,100,111,112,115,127,128,135,146,148,149,187,195,214,227,229,236,266,279,299,310,320,351,358,364,389,392,404,405,414,422,427,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_10 : PLift (L10.hardsOK 89 3 (List.take 5 (List.drop 72 HL89)) HV89_10 = true) := ⟨by decide +kernel⟩
def HV89_11 : List (List (ℕ × List ℕ)) := [[(221, [90,99,101,129,130,138,148,158,163,166,169,177,184,196,197,202,216,220,236,241,246,261,275,285,306,318,324,350,355,358,362,363,383,390,392,403,406,419,423,434,436,881]), (223, [98,100,105,111,125,133,138,144,152,161,165,171,185,224,241,275,282,320,337,338,341,350,351,358,359,366,368,385,400,404,405,416,417,429,881]), (255, [89,125,146,152,162,171,177,182,184,198,199,210,217,225,266,285,294,310,312,320,326,331,335,385,389,405,425,428,429,434,881]), (334, [91,98,99,104,106,111,120,125,135,138,144,148,166,170,173,196,199,210,215,217,221,227,240,253,265,272,309,317,325,330,336,362,364,366,379,399,404,405,406,423,424,429,881]), (335, [100,121,135,138,139,153,161,162,165,171,177,179,182,189,199,203,222,232,257,259,267,271,285,300,303,306,324,346,351,356,358,388,390,392,407,423,432,881])], [(242, [99,104,109,124,137,138,139,148,179,182,184,189,195,202,218,220,247,252,285,291,293,296,297,305,330,333,334,337,342,358,359,391,400,405,408,418,419,422,423,427,432,434,881])], [(189, [90,100,104,125,126,129,132,145,147,153,177,185,193,195,201,202,217,228,232,259,267,273,288,302,303,324,331,337,338,345,357,362,364,377,384,402,407,408,881])], [(415, [104,105,117,121,130,137,149,153,163,168,201,204,220,227,232,237,240,242,254,259,266,289,309,318,322,323,329,332,337,350,362,364,377,386,388,402,415,881])], [(509, [106,108,111,112,117,136,149,169,173,181,182,184,193,195,205,224,236,237,241,246,266,290,307,323,363,406,416,419,421,424,427,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_11 : PLift (L10.hardsOK 89 3 (List.take 5 (List.drop 77 HL89)) HV89_11 = true) := ⟨by decide +kernel⟩
def HV89_12 : List (List (ℕ × List ℕ)) := [[(222, [88,92,96,106,107,116,137,142,149,157,179,198,206,208,217,229,240,241,247,248,272,273,284,286,297,302,316,317,321,328,333,337,342,349,355,358,370,401,403,404,407,408,427,881]), (223, [112,125,131,135,146,155,166,179,196,212,224,228,239,250,254,266,268,270,271,298,305,310,315,322,337,348,355,365,383,388,415,419,422,432,881])], [(215, [99,123,126,127,138,147,169,189,196,198,202,210,214,216,223,233,254,278,298,299,304,309,320,339,348,362,363,399,408,412,415,417,421,424,426,429,432,881]), (247, [100,112,121,128,135,136,138,145,148,161,163,169,179,182,194,220,230,281,286,295,310,318,320,324,337,339,348,368,377,383,392,396,406,427,428,436,881])], [(295, [97,99,101,106,108,125,130,144,147,155,168,187,204,232,237,266,304,305,320,326,329,350,351,352,355,356,359,363,370,383,386,391,396,399,402,403,408,419,881])], [(174, [89,94,96,110,114,115,128,138,168,169,179,181,182,196,199,202,220,229,237,261,274,280,284,285,296,312,314,317,326,334,335,344,357,368,369,387,390,402,404,406,407,416,427,881]), (175, [98,100,122,127,130,136,142,145,148,168,171,173,181,187,214,225,242,259,266,277,285,298,302,305,318,323,338,358,364,377,382,389,393,406,408,418,419,424,425,881])], [(383, [101,121,123,125,133,139,144,147,161,166,171,199,216,267,270,275,294,295,304,308,337,338,345,350,355,386,388,389,410,425,436,881])], [(191, [98,117,125,132,138,165,169,173,182,199,212,215,229,234,240,248,267,275,295,305,306,307,320,329,346,356,357,365,368,385,417,418,424,434,881])], [(432, [88,89,92,95,96,98,114,120,135,136,138,143,144,165,171,179,193,202,203,208,228,229,236,240,241,254,284,292,296,331,349,363,377,382,384,392,405,407,408,427,429,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_12 : PLift (L10.hardsOK 89 3 (List.take 7 (List.drop 82 HL89)) HV89_12 = true) := ⟨by decide +kernel⟩
def HV89_13 : List (List (ℕ × List ℕ)) := [[(495, [113,117,128,133,143,179,182,184,202,203,205,210,220,259,276,279,298,310,315,322,339,358,382,390,392,397,407,408,415,433,881])], [(6, [91,97,108,114,119,121,125,128,130,132,135,142,169,173,182,187,189,202,208,232,236,237,253,254,259,264,265,284,286,292,301,319,346,359,363,373,402,403,405,406,412,424,425,432])], [(184, [91,94,95,96,100,107,113,125,126,145,155,182,185,196,205,209,212,217,220,227,230,232,240,246,247,252,265,281,291,331,334,356,358,359,365,366,393,396,408,412,423,428,436,881])], [(344, [88,104,106,109,116,117,119,135,139,144,156,157,195,199,201,210,236,249,252,260,264,267,276,280,285,293,304,311,313,319,326,335,337,340,342,345,346,347,349,377,383,385,408,419,881])], [(510, [97,109,116,125,140,141,145,171,204,221,223,256,265,271,274,275,276,282,287,289,290,300,305,314,326,329,330,335,347,352,362,371,373,375,386,389,393,415,425,436,881])], [(423, [97,104,113,124,130,131,132,138,142,153,165,168,173,177,195,202,203,208,228,237,247,251,253,261,264,289,300,308,320,362,363,388,397,404,408,418,422,425,881]), (439, [111,113,130,142,147,169,185,193,194,198,204,215,225,230,236,240,242,252,254,300,305,318,323,328,341,346,373,389,390,394,403,407,412,425,433,881])], [(471, [89,131,132,138,144,149,163,168,169,181,198,208,215,220,228,234,239,281,298,308,309,322,329,350,351,352,386,399,414,418,419,422,423,432,433,881])], [(244, [91,92,109,111,128,137,145,169,181,184,199,205,212,224,234,238,243,248,253,261,271,283,290,292,301,303,313,319,325,328,335,340,342,347,358,377,392,414,417,425,434,436,881])], [(380, [96,106,117,120,128,135,137,145,149,163,174,196,202,217,225,228,237,242,246,251,254,277,280,291,292,301,321,331,336,356,363,369,370,373,383,386,399,405,407,423,430,433,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_13 : PLift (L10.hardsOK 89 3 (List.take 9 (List.drop 89 HL89)) HV89_13 = true) := ⟨by decide +kernel⟩
def HV89_14 : List (List (ℕ × List ℕ)) := [[(191, [94,100,111,122,123,129,138,142,143,146,153,173,184,203,204,212,225,228,254,261,264,270,278,300,306,316,322,323,332,338,355,356,357,359,881])], [(123, [90,98,127,130,147,171,182,184,185,189,195,198,207,214,233,243,246,270,275,291,307,309,323,326,329,331,346,356,364,365,378,385,390,404,405,407,434,436,881]), (251, [90,99,106,129,145,182,195,201,210,224,228,232,243,246,247,277,291,326,331,332,333,359,373,385,389,390,392,393,405,408,416,422,428,434,881]), (465, [105,121,123,126,131,138,139,147,161,162,165,179,184,196,199,202,205,207,208,224,227,234,240,242,253,259,278,289,300,315,320,339,350,373,389,390,392,406,422,433,434,436,881])], [(433, [101,111,122,126,130,131,144,149,163,168,179,182,185,187,210,212,228,233,242,246,249,275,277,295,300,310,320,332,337,356,373,377,385,397,417,427,428,429,438,881])], [(59, [100,117,122,125,129,131,142,145,146,152,162,169,184,201,210,214,216,217,237,248,257,272,294,299,300,305,307,312,318,320,322,323,328,355,390,400,427,434,436,881]), (187, [99,101,121,130,138,145,146,162,165,168,169,177,182,187,202,210,221,228,229,247,253,267,269,277,288,304,305,308,326,331,333,351,369,373,392,404,408,418,423,433,881])], [(191, [90,100,101,111,112,117,123,131,133,136,143,146,203,217,224,232,259,270,286,288,305,306,322,329,332,350,355,356,365,391,402,408,417,419,432,881])], [(24, [104,106,113,114,119,128,136,145,153,166,171,179,184,193,214,216,225,230,234,242,246,247,248,268,273,274,296,298,330,333,335,358,362,383,392,396,397,399,403,404,417,419,421,423])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_14 : PLift (L10.hardsOK 89 3 (List.take 6 (List.drop 98 HL89)) HV89_14 = true) := ⟨by decide +kernel⟩
def HV89_15 : List (List (ℕ × List ℕ)) := [[(111, [99,111,127,130,142,147,152,162,177,184,185,187,220,224,228,232,236,240,241,242,270,278,288,302,348,350,358,363,373,377,391,392,404,405,410,421,434,881]), (255, [90,108,111,142,152,162,166,184,194,208,227,229,230,233,237,239,253,277,312,313,350,356,368,390,393,404,405,406,416,436,881]), (364, [88,89,92,94,98,105,106,115,116,139,170,179,181,198,199,216,225,228,247,248,279,280,301,311,313,326,337,346,356,358,359,377,390,407,412,415,417,429,434,436,881]), (366, [97,117,128,137,145,150,170,171,184,194,197,203,212,215,228,232,240,246,254,261,271,277,279,286,287,292,296,316,326,331,336,340,357,359,362,377,408,418,422,423,433,881]), (473, [90,105,121,123,126,130,159,163,166,181,195,197,198,202,214,217,224,225,227,236,237,246,273,300,309,322,331,348,350,377,382,390,397,405,406,407,416,421,433,436,881])], [(191, [98,121,126,129,133,136,142,145,153,173,177,198,215,216,227,229,232,233,255,264,268,277,289,299,309,312,322,331,333,352,356,358,373,392,881]), (342, [88,95,107,109,117,128,132,135,141,149,150,163,170,182,195,203,208,212,220,227,242,248,251,252,279,284,287,295,305,317,326,348,353,363,392,402,406,419,424,428,432,881])], [(427, [100,126,135,144,177,193,195,196,205,215,224,227,229,251,252,264,267,271,279,281,302,307,308,312,322,351,352,356,357,364,385,395,400,402,408,432,881])], [(508, [98,109,116,125,129,138,142,157,161,170,179,188,202,203,205,221,228,232,236,239,246,250,252,254,270,274,283,284,291,292,297,298,317,342,363,383,390,391,393,404,412,414,427,429,881])], [(223, [91,129,131,135,147,152,155,168,181,187,212,215,229,240,243,249,255,259,267,268,271,300,302,303,315,318,337,338,346,377,408,415,423,425,436,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_15 : PLift (L10.hardsOK 89 3 (List.take 5 (List.drop 104 HL89)) HV89_15 = true) := ⟨by decide +kernel⟩
def HV89_16 : List (List (ℕ × List ℕ)) := [[(193, [99,105,117,123,130,135,136,142,146,173,182,184,194,195,201,208,224,230,232,241,249,254,266,275,294,299,300,312,313,329,337,339,343,363,373,385,389,408,414,419,434,881])], [(258, [89,91,97,113,121,136,137,138,139,148,169,194,205,228,239,246,248,251,252,277,280,281,284,287,291,296,298,301,303,306,309,321,328,330,348,358,362,373,377,406,407,419,424,434,436])], [(507, [94,112,117,133,136,139,146,149,169,173,189,201,217,229,250,268,279,298,299,304,323,332,337,343,368,369,377,386,428,881])], [(507, [121,122,129,131,136,142,187,193,199,203,214,215,227,236,251,252,268,271,302,308,332,341,346,363,368,382,386,423,881])], [(510, [88,93,119,128,136,145,150,153,171,176,179,180,182,192,226,229,236,241,246,252,253,259,275,305,319,329,335,344,345,358,359,378,379,385,391,401,414,418,436,881])], [(507, [94,112,128,132,133,136,161,165,166,173,201,214,279,282,290,304,306,312,323,332,341,356,362,363,368,370,400,412,436,881])], [(507, [99,136,143,162,173,199,216,229,230,252,259,261,264,268,290,295,303,304,310,322,332,338,351,352,355,356,369,396,407,881])], [(507, [94,112,125,126,139,143,163,169,232,233,249,257,264,298,304,332,350,352,362,367,368,383,386,396,399,403,407,408,418,881])], [(495, [106,133,164,173,177,189,221,236,237,246,248,253,268,270,285,300,302,320,322,324,331,345,362,377,389,400,403,434,436,881])], [(495, [89,98,104,110,126,146,149,152,153,155,165,168,241,248,266,279,295,298,320,328,331,350,356,369,373,405,416,432,436,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_16 : PLift (L10.hardsOK 89 3 (List.take 10 (List.drop 109 HL89)) HV89_16 = true) := ⟨by decide +kernel⟩
def HV89_17 : List (List (ℕ × List ℕ)) := [[(495, [104,121,124,130,133,153,185,203,214,220,246,252,253,266,300,302,312,326,331,339,343,351,385,388,397,411,418,419,425,436,881])], [(495, [97,100,105,113,124,136,144,152,169,205,208,212,227,229,230,242,253,310,339,351,356,359,385,388,390,399,405,408,429,436,881])], [(495, [99,105,108,117,120,131,136,155,196,202,204,205,233,253,254,275,320,338,348,356,363,385,386,391,406,407,416,424,436,881])], [(447, [113,126,139,162,184,189,208,212,220,225,233,235,236,240,254,259,275,303,326,331,333,359,370,377,383,385,388,390,396,403,407,423,434,436,881])], [(447, [100,108,130,136,138,143,145,148,165,169,179,210,233,237,267,268,273,279,281,289,304,305,309,310,328,333,346,352,377,393,412,418,434,436,881])], [(447, [100,113,117,148,169,181,187,193,210,212,224,230,236,246,251,261,264,315,338,340,346,369,373,388,390,400,403,407,412,414,423,433,434,881])], [(447, [99,113,114,124,127,139,146,147,167,168,182,194,195,232,233,236,240,241,246,257,261,278,323,333,338,359,362,388,407,411,414,417,422,434,881])], [(447, [90,100,113,121,122,124,135,136,138,144,145,166,173,182,193,233,237,247,257,271,273,289,303,323,331,341,355,365,386,390,415,417,434,881])], [(255, [111,132,161,165,166,179,181,201,205,214,220,228,235,252,264,267,271,275,323,324,328,337,338,365,370,377,397,404,408,428,881])], [(255, [112,122,124,132,147,169,181,184,185,190,193,208,221,232,252,253,254,275,295,307,308,320,363,365,406,407,408,422,423,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_17 : PLift (L10.hardsOK 89 3 (List.take 10 (List.drop 119 HL89)) HV89_17 = true) := ⟨by decide +kernel⟩
def HV89_18 : List (List (ℕ × List ℕ)) := [[(255, [98,99,101,126,153,161,163,165,173,184,191,193,214,220,232,233,240,252,253,305,307,315,362,389,396,408,421,425,429,881])], [(255, [98,108,112,113,146,147,155,179,184,189,205,210,212,215,232,252,253,264,271,273,294,305,307,328,348,350,359,386,406,422,881])], [(255, [117,164,166,169,181,184,204,214,224,225,229,239,252,253,261,281,285,288,305,306,307,312,326,337,338,348,358,373,391,393,428,881])], [(503, [89,90,99,111,112,124,126,131,148,152,163,169,179,185,191,198,225,267,278,328,331,355,357,363,388,393,399,404,415,429,881])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm89_18 : PLift (L10.hardsOK 89 3 (List.take 4 (List.drop 129 HL89)) HV89_18 = true) := ⟨by decide +kernel⟩
theorem hardAll89 : L10.From 89 3 HL89 0 := by
  have hp : Nat.Prime 89 := by norm_num
  have h5 : 5 < 89 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 7) hp h5 hm89_0.down <|
    L10.From.cons (a := 7) (m := 4) hp h5 hm89_1.down <|
    L10.From.cons (a := 11) (m := 4) hp h5 hm89_2.down <|
    L10.From.cons (a := 15) (m := 6) hp h5 hm89_3.down <|
    L10.From.cons (a := 21) (m := 4) hp h5 hm89_4.down <|
    L10.From.cons (a := 25) (m := 7) hp h5 hm89_5.down <|
    L10.From.cons (a := 32) (m := 10) hp h5 hm89_6.down <|
    L10.From.cons (a := 42) (m := 10) hp h5 hm89_7.down <|
    L10.From.cons (a := 52) (m := 10) hp h5 hm89_8.down <|
    L10.From.cons (a := 62) (m := 10) hp h5 hm89_9.down <|
    L10.From.cons (a := 72) (m := 5) hp h5 hm89_10.down <|
    L10.From.cons (a := 77) (m := 5) hp h5 hm89_11.down <|
    L10.From.cons (a := 82) (m := 7) hp h5 hm89_12.down <|
    L10.From.cons (a := 89) (m := 9) hp h5 hm89_13.down <|
    L10.From.cons (a := 98) (m := 6) hp h5 hm89_14.down <|
    L10.From.cons (a := 104) (m := 5) hp h5 hm89_15.down <|
    L10.From.cons (a := 109) (m := 10) hp h5 hm89_16.down <|
    L10.From.cons (a := 119) (m := 10) hp h5 hm89_17.down <|
    L10.From.cons (a := 129) (m := 4) hp h5 hm89_18.down <|
    L10.From.nil (a := 133) (by decide +kernel)
def ds89 : List ℕ := [0, 2, 14, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 1, 11, 12, 13, 15, 22, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_0 : PLift (seg 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_1 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_2 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 4 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_3 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 7 19 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_4 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 19 20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_5 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 20 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_6 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 29 35 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_7 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 35 40 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_8 : PLift (slice 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 1 40 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch89_9 : PLift (seg 44 141801226259 ((L10.liftH 89 3 HL89)) ds89 2 21 = true) := ⟨by decide +kernel⟩
theorem case89 : PrimeCase 89 :=
  prime_case10 (g := 3) (lift := (L10.liftH 89 3 HL89)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll89) (logSearch_of_spec9 <| search_spec9 (BM := 141801226259) (ds := ds89) [(1, []), (1, [4, 7, 19, 20, 29, 35, 40, 44]), (21, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch89_0.down, ⟨⟨srch89_1.down, ⟨srch89_2.down, ⟨srch89_3.down, ⟨srch89_4.down, ⟨srch89_5.down, ⟨srch89_6.down, ⟨srch89_7.down, ⟨srch89_8.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩, ⟨srch89_9.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩)

/-! ### p = 97 -/

def HL97 : List (List ℕ) := [[0, 1, 2, 3, 17, 21, 23, 32, 39], [0, 1, 2, 5, 8, 11, 21, 23, 32], [0, 1, 2, 6, 8, 17, 20, 34, 35], [0, 1, 2, 8, 17, 21, 23, 32, 39], [0, 1, 2, 9, 29, 31, 34, 40, 44], [0, 1, 2, 10, 11, 28, 29, 32, 35], [0, 1, 2, 11, 12, 28, 29, 32, 35], [0, 1, 2, 11, 21, 28, 29, 32, 35], [0, 1, 2, 11, 24, 28, 29, 32, 35], [0, 1, 2, 11, 28, 29, 32, 34, 35], [0, 1, 2, 11, 28, 29, 32, 35, 38], [0, 1, 2, 11, 28, 29, 32, 35, 39], [0, 1, 2, 11, 28, 29, 32, 35, 44], [0, 1, 2, 11, 28, 29, 32, 35, 46], [0, 1, 2, 15, 21, 30, 32, 34, 45], [0, 1, 2, 16, 20, 22, 31, 38, 47], [0, 1, 2, 20, 25, 28, 31, 41, 44], [0, 1, 2, 22, 31, 34, 38, 42, 44], [0, 1, 3, 4, 11, 18, 19, 24, 40], [0, 1, 3, 6, 17, 20, 31, 39, 44], [0, 1, 3, 11, 12, 18, 19, 29, 30], [0, 1, 3, 16, 20, 21, 24, 40, 42], [0, 1, 3, 16, 20, 21, 40, 42, 45], [0, 1, 3, 17, 31, 32, 37, 39, 44], [0, 1, 3, 20, 22, 28, 31, 33, 44], [0, 1, 3, 20, 22, 28, 31, 34, 44], [0, 1, 3, 20, 22, 28, 31, 41, 44], [0, 1, 4, 6, 7, 20, 21, 22, 31], [0, 1, 4, 6, 13, 17, 33, 41, 44], [0, 1, 4, 7, 10, 20, 21, 22, 31], [0, 1, 4, 7, 10, 20, 22, 31, 33], [0, 1, 4, 7, 10, 20, 22, 31, 47], [0, 1, 4, 7, 11, 20, 21, 22, 31], [0, 1, 4, 7, 16, 20, 21, 22, 31], [0, 1, 4, 7, 17, 21, 22, 41, 43], [0, 1, 4, 7, 18, 20, 21, 22, 31], [0, 1, 4, 7, 20, 21, 22, 30, 31], [0, 1, 4, 7, 20, 21, 22, 31, 32], [0, 1, 4, 7, 20, 21, 22, 31, 41], [0, 1, 4, 7, 20, 21, 22, 31, 44], [0, 1, 4, 7, 20, 22, 31, 35, 44], [0, 1, 4, 7, 20, 22, 31, 43, 44], [0, 1, 4, 8, 18, 19, 24, 37, 40], [0, 1, 4, 8, 18, 19, 32, 38, 40], [0, 1, 4, 10, 14, 20, 22, 41, 45], [0, 1, 4, 20, 22, 28, 29, 31, 44], [0, 1, 5, 6, 9, 12, 25, 27, 36], [0, 1, 5, 7, 16, 19, 33, 34, 47], [0, 1, 5, 9, 32, 33, 38, 40, 41], [0, 1, 5, 11, 28, 29, 34, 36, 44], [0, 1, 6, 8, 9, 16, 17, 21, 25], [0, 1, 6, 8, 9, 16, 21, 25, 31], [0, 1, 6, 8, 13, 17, 18, 20, 34], [0, 1, 6, 8, 16, 20, 21, 25, 31], [0, 1, 6, 8, 16, 21, 23, 25, 31], [0, 1, 6, 8, 16, 21, 25, 31, 33], [0, 1, 6, 8, 19, 22, 23, 31, 44], [0, 1, 6, 8, 19, 22, 31, 37, 44], [0, 1, 6, 8, 20, 22, 31, 34, 44], [0, 1, 6, 8, 25, 29, 31, 38, 44], [0, 1, 6, 9, 10, 22, 27, 31, 34], [0, 1, 6, 9, 18, 22, 31, 41, 44], [0, 1, 6, 9, 20, 22, 27, 31, 34], [0, 1, 6, 14, 20, 22, 27, 31, 34], [0, 1, 6, 19, 22, 30, 31, 34, 38], [0, 1, 6, 22, 30, 31, 33, 34, 41], [0, 1, 7, 8, 18, 19, 37, 38, 40], [0, 1, 7, 8, 20, 25, 31, 38, 44], [0, 1, 7, 9, 20, 22, 31, 40, 44], [0, 1, 7, 16, 20, 22, 31, 38, 47], [0, 1, 7, 20, 22, 25, 28, 31, 44], [0, 1, 8, 9, 13, 17, 40, 41, 46], [0, 1, 8, 9, 19, 22, 26, 32, 44], [0, 1, 8, 13, 17, 23, 40, 41, 46], [0, 1, 8, 14, 16, 25, 33, 43, 46], [0, 1, 8, 15, 16, 21, 37, 45, 46], [0, 1, 8, 20, 22, 28, 31, 34, 44], [0, 1, 8, 20, 22, 31, 33, 37, 44], [0, 1, 8, 20, 22, 31, 34, 40, 44], [0, 1, 8, 28, 30, 33, 39, 43, 47], [0, 1, 9, 10, 20, 22, 29, 31, 40], [0, 1, 9, 10, 27, 28, 31, 34, 47], [0, 1, 9, 12, 16, 20, 22, 31, 38], [0, 1, 9, 14, 16, 20, 22, 31, 38], [0, 1, 9, 22, 26, 27, 32, 34, 45], [0, 1, 9, 22, 26, 32, 34, 41, 45], [0, 1, 10, 11, 27, 28, 31, 34, 47], [0, 1, 10, 20, 27, 28, 31, 34, 47], [0, 1, 10, 23, 27, 28, 31, 34, 47], [0, 1, 10, 27, 28, 31, 33, 34, 47], [0, 1, 10, 27, 28, 31, 34, 37, 47], [0, 1, 10, 27, 28, 31, 34, 38, 47], [0, 1, 10, 27, 28, 31, 34, 43, 47], [0, 1, 10, 27, 28, 31, 34, 45, 47], [0, 1, 11, 12, 30, 31, 33, 41, 42], [0, 1, 11, 13, 20, 22, 31, 39, 40], [0, 1, 11, 14, 18, 24, 36, 40, 41], [0, 1, 13, 18, 22, 25, 39, 40, 45], [0, 1, 13, 18, 24, 31, 37, 41, 42], [0, 1, 14, 15, 16, 20, 22, 31, 34], [0, 1, 14, 15, 16, 25, 42, 43, 46], [0, 1, 14, 16, 20, 22, 31, 34, 38], [0, 1, 14, 18, 20, 22, 27, 31, 34], [0, 1, 14, 18, 20, 22, 29, 31, 34], [0, 1, 14, 18, 20, 22, 31, 34, 38], [0, 1, 14, 18, 20, 29, 34, 36, 45], [0, 1, 14, 20, 22, 30, 31, 34, 38], [0, 1, 14, 20, 22, 31, 34, 38, 44], [0, 1, 14, 20, 29, 31, 33, 44, 47], [0, 1, 15, 19, 21, 30, 37, 46, 47], [0, 1, 15, 22, 31, 34, 37, 42, 44], [0, 1, 17, 18, 21, 24, 37, 38, 39], [0, 1, 18, 19, 22, 25, 38, 39, 40], [0, 1, 19, 20, 22, 30, 31, 37, 38], [0, 1, 19, 24, 27, 30, 40, 43, 47], [0, 1, 20, 22, 25, 28, 29, 31, 44], [0, 1, 20, 22, 25, 28, 31, 41, 44], [0, 1, 20, 22, 27, 28, 31, 34, 44], [0, 1, 20, 22, 28, 31, 37, 41, 44], [0, 1, 21, 30, 33, 37, 41, 43, 47], [0, 2, 4, 6, 13, 17, 33, 35, 44], [0, 2, 4, 11, 15, 31, 33, 42, 46], [0, 3, 5, 21, 24, 28, 30, 32, 45], [0, 3, 6, 8, 24, 27, 31, 33, 35], [0, 3, 6, 13, 19, 21, 30, 38, 43], [0, 3, 7, 9, 11, 13, 27, 38, 42], [0, 3, 7, 9, 11, 24, 27, 30, 32], [0, 3, 7, 11, 13, 20, 24, 40, 42], [0, 3, 7, 11, 13, 27, 29, 38, 42], [0, 3, 7, 12, 18, 31, 35, 37, 39], [0, 3, 10, 16, 18, 27, 35, 40, 45], [0, 4, 6, 8, 10, 17, 21, 37, 39], [0, 4, 6, 13, 17, 33, 35, 39, 44], [0, 4, 8, 10, 17, 21, 37, 39, 43], [0, 4, 9, 13, 17, 19, 26, 30, 46], [0, 4, 20, 22, 26, 31, 35, 39, 41], [0, 4, 20, 22, 31, 35, 37, 39, 41]]
def HV97_0 : List (List (ℕ × List ℕ)) := [[(166, [115,120,131,140,146,152,163,167,189,193,196,198,207,220,221,237,244,248,250,268,269,304,311,313,317,325,334,344,349,362,366,376,401,412,416,417,428,431,433,446,455,471,479,961])], [(41, [105,114,117,123,131,136,139,147,163,172,185,198,209,214,219,230,237,245,264,291,296,300,301,306,310,312,326,339,345,346,350,351,385,421,429,454,459,465,476,477,478,961]), (57, [97,106,109,112,116,132,135,151,162,172,195,204,208,217,232,238,251,267,268,270,279,291,293,317,340,350,353,364,371,380,385,404,408,412,414,432,435,438,458,459,464,479,961])], [(239, [100,126,137,155,158,165,182,186,189,192,194,204,206,209,217,221,233,244,250,293,302,309,317,336,347,351,369,374,399,401,403,408,409,414,426,456,961]), (495, [108,114,117,125,126,134,155,196,239,262,265,270,284,286,293,332,350,378,382,390,400,403,416,418,422,437,444,446,461,464,474,961])], [(26, [102,122,126,129,138,142,145,158,169,178,186,192,208,212,213,217,220,221,238,257,260,265,269,279,292,299,341,342,347,353,373,388,397,400,404,408,409,414,454,456,459,471,476])], [(474, [110,124,129,138,150,152,163,176,184,212,219,221,229,241,244,252,257,263,277,280,284,303,304,316,318,334,340,348,358,362,365,370,374,382,383,400,408,412,417,420,426,961])], [(386, [97,118,122,129,135,141,164,168,177,196,204,230,238,244,251,255,265,286,293,301,326,327,338,344,352,368,369,376,379,381,385,386,390,399,401,412,423,428,429,435,445,451,459])], [(402, [107,122,130,136,138,140,145,158,159,164,193,195,207,208,221,239,260,262,267,269,270,279,282,286,288,292,293,296,317,322,326,362,371,376,386,407,421,423,454,462,472,477,478,961])], [(402, [107,110,123,129,142,158,161,164,174,182,184,189,194,214,217,219,225,230,239,252,253,259,262,265,267,277,293,311,313,318,332,337,341,353,362,368,383,409,433,437,449,450,466,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_0 : PLift (L10.hardsOK 97 5 (List.take 8 (List.drop 0 HL97)) HV97_0 = true) := ⟨by decide +kernel⟩
def HV97_1 : List (List (ℕ × List ℕ)) := [[(258, [97,102,108,109,119,123,142,158,160,161,178,183,193,200,220,224,225,237,248,263,269,278,282,286,293,299,303,310,325,332,347,348,362,363,365,392,409,417,421,428,432,435,453,462,464]), (386, [107,110,126,140,142,147,157,160,177,196,205,217,221,228,229,245,253,257,262,280,292,296,299,303,304,311,313,318,327,334,336,338,350,358,364,376,381,386,399,412,417,424,429,461])], [(450, [104,108,109,115,119,123,126,128,146,152,160,184,193,196,200,204,214,237,251,265,270,274,278,300,301,310,341,346,363,368,369,371,375,388,399,403,410,412,433,454,455,465,474,961])], [(450, [97,102,107,123,138,139,143,160,168,169,172,182,184,240,252,277,304,313,317,318,321,337,344,346,353,358,374,385,392,403,404,410,412,423,428,431,433,443,445,455,459,465,476,961])], [(450, [97,98,101,102,107,122,140,141,167,172,176,178,186,188,193,200,208,211,217,226,240,248,255,257,261,262,265,279,280,284,288,334,338,346,352,369,387,400,403,422,435,459,479,961])], [(194, [98,105,107,122,129,143,159,181,191,193,194,196,207,212,229,251,263,265,269,270,280,282,288,292,293,296,301,304,310,341,344,386,408,409,417,426,437,445,454,459,464,466,478])], [(194, [129,130,138,143,148,154,176,196,200,207,214,229,230,239,245,251,255,263,269,279,296,298,312,316,318,330,337,338,342,357,358,361,369,373,397,401,414,429,438,446,464,476,478])], [(486, [98,101,102,118,120,142,143,145,147,154,157,206,211,224,225,253,255,256,264,265,269,304,313,332,337,341,342,346,351,373,374,381,382,390,401,404,408,421,427,438,445,454,961]), (487, [105,125,149,191,192,197,221,235,244,251,270,277,286,294,296,301,315,335,341,345,353,355,369,372,374,379,385,401,407,431,434,444,471,961])], [(83, [116,121,122,136,139,140,151,193,195,196,197,207,217,218,238,240,245,250,256,260,269,270,294,300,310,321,332,346,353,356,372,376,383,387,412,416,431,434,445,454,465,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_1 : PLift (L10.hardsOK 97 5 (List.take 8 (List.drop 8 HL97)) HV97_1 = true) := ⟨by decide +kernel⟩
def HV97_2 : List (List (ℕ × List ℕ)) := [[(397, [103,118,127,151,155,161,190,191,208,214,244,245,253,260,263,274,286,304,307,309,310,319,334,345,351,352,369,372,398,407,418,421,423,434,435,444,455,458,468,961]), (461, [98,100,103,105,117,132,133,159,171,175,180,197,198,212,218,229,237,244,268,274,277,291,303,321,328,340,380,382,388,401,408,409,421,424,437,465,476,478,479,961])], [(283, [111,113,118,134,153,171,180,194,195,210,218,220,221,244,250,262,279,286,288,299,304,336,342,346,351,356,382,386,387,388,392,396,399,421,429,433,446,454,465,476,961]), (347, [108,111,131,136,162,165,175,179,180,190,195,202,204,214,250,256,277,283,284,288,309,310,327,339,340,349,352,369,372,374,388,394,412,414,424,428,434,446,961])], [(374, [96,109,113,115,120,126,129,135,143,146,174,181,196,200,214,217,219,250,255,263,264,268,269,270,277,280,282,293,300,338,352,397,398,410,414,418,428,446,451,453,471,472,474,961])], [(52, [99,108,118,122,130,135,138,141,163,164,169,172,181,184,196,209,219,224,262,267,269,278,282,292,298,301,303,316,327,340,348,356,373,383,386,387,418,420,446,455,459,464,476])], [(477, [134,137,156,166,171,175,191,197,203,206,207,214,224,245,253,286,289,301,335,345,350,371,387,398,404,407,410,412,417,434,446,454,456,458,465,478,961])], [(190, [98,110,120,126,129,141,143,157,159,163,178,181,186,195,197,200,208,209,220,240,244,253,277,280,288,301,305,310,316,332,337,338,340,344,346,355,356,358,365,409,417,429,441,461])], [(444, [97,110,135,145,150,158,192,203,206,212,217,230,237,252,257,260,279,286,288,299,307,310,328,330,337,344,345,365,376,380,386,392,403,404,414,431,433,440,451,454,464,465,479,961]), (446, [96,97,102,107,121,138,142,146,150,154,167,183,184,199,200,204,211,224,229,250,255,277,279,284,291,292,296,299,303,322,326,335,342,347,350,361,363,387,424,426,433,454,460,464,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_2 : PLift (L10.hardsOK 97 5 (List.take 7 (List.drop 16 HL97)) HV97_2 = true) := ⟨by decide +kernel⟩
def HV97_3 : List (List (ℕ × List ℕ)) := [[(127, [116,117,140,153,155,162,191,192,194,195,211,214,245,253,268,296,299,300,301,309,312,315,321,326,342,350,353,356,373,374,387,388,433,437,446,466,961]), (381, [106,112,124,131,153,162,164,172,175,191,195,220,248,267,269,274,291,301,325,334,336,341,350,351,362,366,377,379,397,416,422,435,437,445,451,458,465,961]), (383, [108,113,139,150,158,175,214,217,220,248,280,286,302,329,334,343,351,374,387,398,399,400,408,417,422,427,446,456,466,478,479,961])], [(467, [106,123,133,134,149,154,162,163,164,165,186,187,191,202,218,219,221,232,245,250,256,257,264,265,301,305,319,345,346,356,388,390,397,408,409,416,421,422,423,455,476,478,961]), (471, [100,103,105,109,112,118,123,124,132,162,169,189,198,202,209,211,220,224,244,251,252,264,270,280,286,291,341,353,364,403,426,429,444,454,455,961])], [(184, [98,120,129,130,140,141,153,154,158,172,181,192,208,221,224,240,257,260,263,264,277,279,293,300,312,326,328,344,351,355,358,381,386,397,403,404,418,421,422,445,455,459,471]), (343, [100,105,116,118,124,139,144,147,149,178,180,191,195,196,204,211,212,218,250,269,280,293,294,304,306,335,342,345,356,376,382,383,385,403,414,428,437,462,961])], [(471, [103,112,113,116,132,136,137,149,150,158,166,172,192,214,218,220,224,225,238,251,257,260,270,274,291,306,333,340,343,383,400,429,434,446,456,961])], [(92, [98,103,107,108,116,122,146,150,159,161,167,182,194,203,208,211,230,232,240,255,257,265,270,279,299,300,303,317,318,332,338,340,358,369,382,383,387,398,408,426,432,451,461,465,961])], [(251, [100,112,125,144,148,151,154,158,172,173,179,193,196,202,207,212,221,321,336,340,342,351,366,383,388,391,400,407,416,434,438,455,456,461,476,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_3 : PLift (L10.hardsOK 97 5 (List.take 6 (List.drop 23 HL97)) HV97_3 = true) := ⟨by decide +kernel⟩
def HV97_4 : List (List (ℕ × List ℕ)) := [[(92, [99,102,120,128,141,154,163,203,206,207,208,211,221,232,233,237,256,257,262,265,270,288,292,303,336,337,352,358,368,369,390,394,397,403,404,410,416,421,458,461,462,465,961])], [(28, [109,122,129,130,146,152,154,159,163,167,178,183,194,207,216,218,223,253,262,277,279,299,304,309,340,341,342,347,348,358,363,394,401,402,412,417,429,437,443,445,456,457,461,462,476])], [(276, [97,101,108,115,129,135,147,160,169,170,192,194,197,203,204,209,248,250,252,260,263,265,269,279,281,284,288,292,299,330,373,386,394,397,401,409,416,417,426,434,443,459,479]), (284, [98,118,123,125,126,129,141,147,151,152,158,167,176,183,195,196,219,221,229,232,240,244,251,269,278,286,301,303,312,314,328,337,352,386,397,400,408,411,417,426,435,461,471,476,961])], [(92, [96,103,116,125,130,141,146,154,183,192,198,200,204,218,220,229,232,244,250,269,274,277,280,304,311,316,332,335,336,342,355,358,369,383,385,397,399,414,424,433,446,456,465,471,961])], [(76, [102,109,120,123,128,129,138,140,141,170,174,192,193,211,212,214,220,258,260,264,277,278,288,293,311,313,315,317,327,348,351,355,387,390,392,407,416,455,458,461,471,478,479])], [(373, [112,113,132,133,137,147,151,170,175,185,191,193,195,208,219,230,239,291,294,319,334,339,346,373,377,383,385,388,394,404,414,417,423,454,456,459,462,466,476,961])], [(76, [108,110,120,127,130,141,143,146,158,169,176,182,183,198,200,206,211,212,220,229,253,280,286,293,298,303,308,315,317,332,334,338,348,358,365,392,397,407,408,416,421,433,438,443,961])], [(44, [99,109,125,129,130,135,141,142,146,157,163,174,181,195,208,214,217,232,270,292,299,301,303,312,322,325,334,352,362,363,369,388,397,407,408,417,422,426,456,461,475,479])], [(300, [100,104,123,130,146,147,152,160,174,184,195,203,204,211,225,237,264,270,277,288,310,311,324,325,326,336,343,352,358,363,368,375,376,410,417,432,433,446,454,464,465,478,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_4 : PLift (L10.hardsOK 97 5 (List.take 9 (List.drop 29 HL97)) HV97_4 = true) := ⟨by decide +kernel⟩
def HV97_5 : List (List (ℕ × List ℕ)) := [[(300, [102,109,123,126,141,147,158,182,192,195,203,207,237,251,256,260,265,280,289,292,310,312,324,325,339,350,353,355,374,381,386,394,410,417,428,434,443,444,458,459,465,479,961])], [(40, [110,125,146,168,172,176,182,188,210,217,224,225,239,244,252,264,267,298,303,313,328,337,348,352,356,388,394,398,400,401,404,405,407,414,417,434,443,451,454,456,459,466,469,479]), (44, [99,115,117,120,130,142,152,156,163,172,176,177,181,200,204,207,211,235,237,270,278,298,299,301,303,312,313,325,327,328,334,337,351,369,376,387,398,412,418,422,423,428,431,434,446,479])], [(479, [108,112,113,133,149,151,166,168,171,172,198,200,202,208,209,221,244,248,269,293,299,300,306,318,361,385,456,459,474,961])], [(136, [99,102,109,115,129,132,146,152,154,163,164,167,172,177,184,194,206,217,225,253,269,292,300,304,311,325,327,336,339,347,365,376,388,397,408,421,429,456,462,464,474,477])], [(306, [120,129,135,142,147,168,181,184,193,196,198,217,225,264,267,270,274,278,286,299,300,305,316,328,330,334,352,353,362,368,372,382,383,401,417,422,424,438,444,454,459,476])], [(222, [101,110,120,125,142,143,145,147,148,150,161,169,172,182,186,191,200,209,214,220,221,251,264,268,310,318,328,330,347,355,368,376,381,383,407,414,418,426,431,453,461,465])], [(280, [99,118,131,135,150,168,170,172,183,203,221,224,225,252,253,255,256,257,264,268,269,278,298,299,318,329,337,342,351,353,355,362,363,364,373,399,407,414,418,431,437,446,454,472])], [(459, [100,105,117,124,148,155,178,180,196,204,217,221,252,256,263,274,277,279,280,300,303,306,309,339,352,366,374,376,397,412,414,416,426,429,434,443,464,466,474,961])], [(33, [105,118,127,131,132,149,158,163,165,168,177,180,200,211,218,230,238,244,251,255,260,264,277,296,300,328,332,340,342,346,369,371,379,383,387,431,442,456,462,464,465,471,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_5 : PLift (L10.hardsOK 97 5 (List.take 9 (List.drop 38 HL97)) HV97_5 = true) := ⟨by decide +kernel⟩
def HV97_6 : List (List (ℕ × List ℕ)) := [[(375, [104,118,127,134,140,149,169,207,208,217,238,244,250,279,283,284,296,306,318,347,351,353,366,369,379,387,410,424,428,433,458,474,961]), (503, [111,118,131,133,153,162,172,196,200,202,204,207,215,235,237,255,267,286,296,309,328,399,422,424,429,444,451,474,477,478,961])], [(221, [109,116,123,125,127,133,134,137,173,190,192,197,198,220,248,250,261,263,265,268,269,307,317,325,334,340,341,346,353,361,366,369,387,401,410,418,422,429,433,435,438,443,462])], [(215, [104,108,111,112,117,121,123,124,132,136,138,194,203,207,209,219,220,225,245,253,255,267,284,300,307,318,351,352,355,372,382,398,401,424,428,435,437,462,474,961])], [(429, [103,105,112,124,125,140,148,156,161,173,187,194,213,240,248,256,277,294,299,300,303,306,307,310,325,341,346,349,350,352,364,400,412,417,429,431,435,961])], [(205, [108,126,139,154,155,157,193,195,217,251,261,270,277,279,284,291,301,339,340,342,349,374,392,397,398,408,417,423,428,429,431,434,443,444,459,474,476,478,479,961])], [(439, [103,117,126,140,151,161,177,180,219,220,244,245,248,251,252,264,278,280,296,302,328,340,344,352,356,377,386,397,400,428,438,444,471,475,476,961]), (487, [100,117,130,132,140,153,158,161,165,192,194,204,208,218,237,244,256,257,279,280,291,325,339,373,374,388,398,399,404,417,424,435,437,438,458,961]), (503, [100,141,144,148,153,164,172,175,187,192,194,206,217,218,224,232,256,257,265,277,296,302,307,325,345,351,377,392,437,454,478,961])], [(237, [101,103,104,105,106,118,127,139,148,175,180,190,199,206,208,220,221,224,232,262,286,301,304,309,315,317,319,339,349,350,356,372,382,407,421,423,428,434,461,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_6 : PLift (L10.hardsOK 97 5 (List.take 7 (List.drop 47 HL97)) HV97_6 = true) := ⟨by decide +kernel⟩
def HV97_7 : List (List (ℕ × List ℕ)) := [[(237, [104,105,109,118,148,156,173,189,190,193,195,220,230,238,284,296,301,306,310,321,332,343,345,347,349,351,352,377,382,411,414,417,434,451,455,458,461,961]), (253, [103,105,118,123,125,136,163,165,172,190,194,195,201,219,225,291,307,325,332,334,343,345,356,364,366,380,382,387,403,410,412,444,454,465,477,478,961])], [(109, [105,109,114,116,118,149,163,170,173,190,193,196,208,211,220,221,238,251,263,268,279,282,294,299,302,318,331,332,339,343,349,364,366,374,400,414,415,421,443,446,471,479,961])], [(345, [100,103,104,105,114,127,154,158,162,164,173,175,192,194,211,214,217,238,240,281,288,291,356,390,397,398,403,404,409,416,421,423,426,429,432,459,464,476,477,961]), (465, [103,133,149,150,154,162,171,185,189,192,203,206,208,212,214,219,221,239,269,282,288,294,300,302,307,328,346,353,369,379,380,387,398,412,414,416,422,434,454,476,961])], [(122, [129,141,146,160,176,182,186,189,191,192,193,196,206,208,209,214,229,230,232,250,251,253,267,282,284,292,304,317,324,355,361,363,381,397,418,421,424,433,434,435,444,451,478,961]), (126, [107,119,122,126,128,145,176,181,186,204,207,211,230,244,248,257,259,277,299,300,305,309,318,320,322,325,332,335,337,340,365,373,381,385,392,398,401,410,413,421,443,462,471,961])], [(355, [105,106,113,114,118,132,136,137,140,150,154,163,164,166,176,180,195,206,218,221,232,238,244,268,279,281,286,287,293,303,317,353,355,369,383,400,401,403,407,421,429,435,462,465,961])], [(499, [100,113,117,136,140,153,158,164,165,166,180,194,211,219,248,251,279,280,282,328,345,350,352,353,376,377,397,398,410,423,461,474,475,961]), (507, [116,118,128,139,144,165,175,209,302,309,321,340,341,343,355,356,376,383,386,397,400,401,443,454,456,459,478,479,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_7 : PLift (L10.hardsOK 97 5 (List.take 6 (List.drop 54 HL97)) HV97_7 = true) := ⟨by decide +kernel⟩
def HV97_8 : List (List (ℕ × List ℕ)) := [[(508, [97,108,110,119,124,125,138,150,159,160,163,176,184,192,208,219,230,235,248,262,274,280,284,288,292,311,317,325,332,358,364,369,373,387,389,396,397,399,400,413,433,435,461,961])], [(114, [115,140,143,148,163,167,168,176,182,194,196,206,217,220,221,229,240,244,248,251,267,282,286,300,317,322,336,337,339,343,356,368,383,385,398,409,414,417,423,429,433,451,479])], [(343, [100,124,125,127,136,139,161,190,191,196,200,209,219,233,237,263,291,303,307,315,318,319,339,342,343,347,356,385,390,403,404,412,445,456,462,465,961])], [(279, [103,121,125,127,131,136,147,151,162,172,187,193,207,237,274,279,288,304,335,345,347,366,369,370,372,377,386,387,398,410,437,443,455,456,458,464,465,466,479,961]), (343, [114,121,124,127,136,147,150,190,191,193,195,207,230,252,267,268,269,271,278,291,303,307,315,319,325,342,344,356,361,383,386,397,404,410,414,438,459,961])], [(83, [105,106,111,113,121,125,136,140,147,150,162,164,177,191,194,203,208,219,238,256,294,299,307,317,325,326,343,346,355,356,366,377,392,398,429,434,445,446,455,456,475,478,961])], [(363, [111,113,116,117,139,140,153,165,166,179,180,196,206,221,232,238,268,284,286,296,301,303,307,309,342,377,378,390,398,399,414,432,433,451,454,458,462,476,479,961])], [(379, [108,126,140,147,162,165,173,187,193,194,197,204,209,225,237,250,267,268,279,280,282,291,315,325,326,327,349,352,364,366,372,380,390,424,433,434,445,458,461,464,471,478])], [(483, [100,108,118,140,147,162,171,195,198,201,204,209,211,212,265,279,282,291,301,341,342,345,346,350,355,356,373,377,380,383,386,388,416,421,423,426,443,471,476,961])], [(44, [97,108,140,141,143,152,161,163,169,177,191,194,202,214,221,224,269,280,292,296,299,303,311,316,343,344,348,362,373,374,382,386,394,412,417,422,426,428,429,435,437,451,455,464])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_8 : PLift (L10.hardsOK 97 5 (List.take 9 (List.drop 60 HL97)) HV97_8 = true) := ⟨by decide +kernel⟩
def HV97_9 : List (List (ℕ × List ℕ)) := [[(13, [100,111,113,118,134,136,147,158,161,164,166,177,187,190,214,220,240,247,294,299,301,302,303,306,310,321,328,336,355,376,386,397,400,422,424,426,434,435,444,478,961])], [(435, [106,108,109,117,118,121,139,140,153,162,163,164,192,194,196,209,214,225,232,245,253,279,346,347,349,371,378,387,400,409,410,423,434,437,438,445,471,478,961]), (439, [108,127,177,196,217,218,268,277,294,300,307,319,333,335,341,361,371,372,376,388,390,397,398,412,416,418,421,423,429,435,444,446,451,458,462,464,961])], [(373, [108,112,116,117,139,140,150,151,163,166,167,173,175,193,195,206,232,244,250,253,260,263,291,299,301,302,315,317,332,356,380,383,397,407,431,461,471,961])], [(277, [103,106,124,140,163,169,173,180,188,191,193,198,232,239,248,252,253,264,280,303,304,307,315,317,340,345,352,355,379,381,388,392,401,404,412,418,426,432,435,454,459,461])], [(345, [105,127,147,161,173,190,207,211,229,239,255,262,264,266,276,284,291,304,306,307,319,325,326,333,339,366,387,400,403,408,416,418,421,422,429,443,454,456,462,479,961])], [(3, [111,113,125,131,134,139,149,150,162,164,191,196,197,207,208,221,237,245,288,291,310,319,325,334,336,342,346,353,371,392,394,397,398,399,407,409,412,432,433,462,463,961])], [(349, [112,121,124,139,165,171,173,177,193,199,208,218,224,253,256,257,288,294,317,318,335,341,345,346,366,374,379,385,386,388,410,429,431,433,464,465,471,476,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_9 : PLift (L10.hardsOK 97 5 (List.take 7 (List.drop 69 HL97)) HV97_9 = true) := ⟨by decide +kernel⟩
def HV97_10 : List (List (ℕ × List ℕ)) := [[(301, [121,124,134,139,151,155,156,163,172,195,219,224,225,244,260,268,291,300,301,303,336,344,364,366,374,375,382,392,412,416,422,434,438,443,462,465,478,479,961]), (339, [103,106,112,116,121,140,147,158,162,166,169,185,194,195,198,232,239,255,262,263,264,266,285,294,302,325,327,341,351,355,376,377,386,387,398,400,407,412,434,435,437,454,455,459,471,476,961]), (397, [98,105,124,133,137,148,155,195,214,220,221,238,245,256,261,264,268,279,282,299,300,306,307,315,342,343,361,363,369,373,383,390,403,408,412,414,416,423,430,431,478,961])], [(30, [96,97,99,110,130,147,186,188,189,191,194,204,214,218,245,265,268,289,300,301,308,309,314,322,330,337,339,368,374,382,386,397,412,418,424,428,437,443,451,454,458,461,462,476,961])], [(200, [99,107,110,114,118,123,128,129,145,148,159,170,177,181,183,189,194,196,202,244,257,264,265,274,287,292,293,299,304,308,310,311,330,341,351,369,387,398,408,426,428,433,443,462,961]), (218, [97,159,169,180,185,188,194,200,203,207,215,250,252,255,263,267,278,300,305,311,313,328,341,350,353,355,368,381,383,386,390,394,401,409,412,414,416,422,428,443,445,446,458,462,477]), (222, [96,135,138,145,148,150,152,161,167,174,190,193,195,198,217,244,252,255,268,284,311,347,348,355,358,361,369,373,382,394,397,403,406,412,423,426,429,433,456,461,464,468,961]), (254, [119,125,126,128,143,158,167,193,200,206,214,219,230,248,262,274,277,284,301,304,305,311,317,334,338,339,344,346,350,351,358,359,381,386,387,394,406,412,414,425,432,460,465,961]), (307, [104,105,106,109,113,123,131,148,151,156,166,185,189,198,203,211,221,244,251,267,281,284,306,315,345,351,366,387,389,390,397,408,410,414,421,424,443,454,460,461,477,961])], [(237, [124,125,127,134,141,147,152,158,204,212,218,224,225,238,239,255,326,346,351,355,361,366,369,373,379,399,400,407,409,412,414,422,431,435,437,446,471,478,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_10 : PLift (L10.hardsOK 97 5 (List.take 4 (List.drop 76 HL97)) HV97_10 = true) := ⟨by decide +kernel⟩
def HV97_11 : List (List (ℕ × List ℕ)) := [[(431, [109,132,139,140,149,164,185,192,195,196,202,220,230,237,239,250,267,284,301,307,315,341,361,374,387,409,425,426,434,445,455,461,478,961])], [(193, [133,153,163,165,169,175,193,204,212,220,225,237,255,269,288,291,304,309,310,343,346,350,352,371,379,387,392,400,404,407,417,421,426,429,434,444,451,459,474,475,478,961])], [(191, [103,106,123,144,148,177,179,193,197,208,209,219,232,240,248,251,255,265,269,300,328,360,364,373,388,392,408,416,417,422,424,433,461,464,961])], [(21, [112,121,123,136,164,171,175,179,194,203,211,212,224,237,239,244,274,280,288,294,300,310,315,319,343,349,352,356,369,400,401,402,408,416,423,424,443,444,451,961])], [(286, [107,109,112,122,142,143,167,172,174,176,182,184,189,221,225,229,256,257,277,278,280,284,301,303,308,330,332,339,340,346,347,348,368,385,398,412,420,426,428,432,454,459,464,961]), (410, [96,109,120,128,135,159,169,170,181,188,194,208,212,218,225,238,239,256,257,262,264,265,277,296,327,332,340,346,348,355,365,376,400,401,403,404,407,409,410,422,435,450,462,961])], [(414, [101,109,110,118,125,142,148,150,162,167,170,191,194,202,203,206,221,245,277,298,310,316,327,328,330,341,346,350,352,355,369,374,382,385,386,421,422,438,445,455,465,479,961])], [(201, [108,125,132,154,177,185,192,204,209,250,256,260,264,268,288,299,325,328,332,342,349,351,352,361,369,379,382,399,403,416,424,427,429,438,443,459,465,476,961])], [(201, [98,106,113,124,134,144,148,151,161,191,197,206,207,220,224,232,238,250,252,256,264,265,277,332,342,345,346,356,366,386,407,417,422,429,433,445,455,456,458,459,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_11 : PLift (L10.hardsOK 97 5 (List.take 8 (List.drop 80 HL97)) HV97_11 = true) := ⟨by decide +kernel⟩
def HV97_12 : List (List (ℕ × List ℕ)) := [[(129, [105,113,114,123,125,133,145,158,165,173,177,193,206,209,211,218,220,229,237,252,265,293,325,328,332,340,341,342,345,349,361,382,387,394,401,403,418,455,456,465,961]), (193, [112,113,124,133,154,163,180,198,204,209,212,220,225,226,237,238,239,245,290,291,304,309,317,318,325,346,350,352,361,374,377,379,400,401,408,434,445,454,455,456,476,478,961])], [(225, [121,124,139,144,156,158,161,164,165,172,185,194,197,211,218,219,229,235,274,282,302,306,315,318,326,328,332,346,349,383,385,434,458,459,461,466,471,479,961])], [(225, [106,116,117,127,155,156,158,162,168,171,177,208,212,229,230,245,257,262,274,277,291,304,307,326,334,351,373,376,382,400,409,418,428,446,459,464,466,478,479,961])], [(225, [103,112,114,117,133,146,149,162,172,202,206,207,220,229,232,245,257,262,264,267,274,288,299,300,310,317,328,340,347,382,386,407,409,418,421,434,456,466,479,961])], [(97, [105,109,111,116,124,125,126,127,139,148,151,156,158,165,168,169,180,187,193,211,217,224,229,237,238,253,260,264,277,280,284,293,307,318,319,327,351,377,404,409,455,471,961])], [(97, [103,105,109,126,133,134,151,154,175,187,192,193,198,217,220,230,238,257,263,270,279,286,299,301,306,307,349,359,369,373,385,401,403,407,410,418,421,429,437,465,474,961])], [(478, [98,102,107,110,115,120,122,128,143,156,157,177,191,192,211,239,250,257,280,286,298,308,311,330,337,352,353,354,365,381,392,400,403,409,428,444,457,458,464,474,479,961])], [(491, [104,109,113,132,134,136,137,150,161,171,180,183,193,195,198,202,214,225,230,237,262,291,341,342,347,352,364,376,392,409,418,435,437,464,466,961])], [(197, [120,149,153,156,162,203,207,208,209,221,248,250,252,262,269,274,277,291,301,302,304,319,326,334,352,355,372,373,379,388,390,392,394,399,403,408,412,458,466,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_12 : PLift (L10.hardsOK 97 5 (List.take 9 (List.drop 88 HL97)) HV97_12 = true) := ⟨by decide +kernel⟩
def HV97_13 : List (List (ℕ × List ℕ)) := [[(319, [103,106,116,118,124,126,147,172,180,185,191,192,202,212,224,238,240,245,276,277,286,294,301,340,341,349,355,369,373,392,403,421,464,478,961])], [(504, [97,98,101,120,146,149,170,176,192,194,199,201,208,218,219,222,238,240,245,246,262,267,288,326,330,352,355,356,362,363,369,374,376,386,388,390,403,410,416,421,426,428,454,462,961])], [(445, [112,123,124,148,158,166,173,194,197,200,202,208,218,224,264,267,303,317,325,349,351,361,364,369,375,376,379,387,388,395,401,410,418,465,471,476,961]), (447, [104,109,113,139,150,164,166,175,193,208,211,218,244,262,279,304,326,328,339,351,364,368,369,379,387,388,392,397,398,414,423,459,466,474,477,961])], [(267, [104,121,132,134,149,153,166,173,177,196,217,224,265,271,278,279,284,291,303,306,315,317,326,340,353,361,369,382,386,390,408,410,412,422,426,443,444,445,458,461,462,465,961])], [(469, [132,134,144,148,153,192,195,202,204,229,230,232,245,250,251,256,263,265,269,270,277,288,319,325,333,335,336,346,353,374,383,387,394,397,409,412,422,478,961])], [(477, [103,123,127,136,140,153,165,185,190,193,195,208,214,219,220,230,245,255,257,264,300,302,314,325,326,343,346,376,387,390,399,408,412,455,464,465,961])], [(413, [100,103,112,123,127,132,139,140,153,155,164,169,171,194,214,239,245,262,264,277,296,335,336,340,351,372,383,408,409,414,418,443,454,455,456,462,463,478,961])], [(477, [106,140,147,172,173,187,194,196,197,211,237,244,265,268,270,294,314,319,334,340,346,349,352,361,371,388,394,399,409,410,412,423,457,462,464,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_13 : PLift (L10.hardsOK 97 5 (List.take 8 (List.drop 97 HL97)) HV97_13 = true) := ⟨by decide +kernel⟩
def HV97_14 : List (List (ℕ × List ℕ)) := [[(327, [104,105,116,125,132,154,163,166,171,185,193,203,208,220,221,267,268,274,282,286,296,303,307,318,340,344,345,360,369,379,385,387,394,399,410,416,423,434,435,961]), (343, [106,118,123,140,144,153,154,165,166,176,185,190,191,202,207,250,256,264,268,269,283,292,294,299,304,306,325,347,356,380,383,385,387,399,412,418,433,444,478,961]), (375, [103,125,127,132,164,166,175,185,197,203,224,260,264,269,276,294,299,303,317,334,350,352,364,398,404,408,410,418,444,445,446,454,459,961])], [(461, [103,111,124,144,151,156,171,172,195,197,202,203,217,232,238,240,244,251,280,284,291,304,314,317,335,347,353,364,380,382,386,394,401,407,432,444,462,476,961])], [(493, [117,128,133,137,144,151,155,166,171,172,192,198,203,218,220,234,238,245,250,251,264,267,317,319,343,346,351,382,386,433,437,446,458,459,961])], [(243, [109,113,121,123,144,175,191,197,218,225,237,238,260,270,280,321,339,342,343,346,349,360,366,385,399,407,409,416,417,423,433,434,437,456,458,464,465,961]), (499, [104,109,116,126,132,153,175,195,200,203,218,225,230,271,278,284,301,306,318,345,346,361,364,374,390,397,404,407,412,426,429,458,461,464,961])], [(297, [124,131,132,169,171,180,193,200,208,219,225,230,250,263,269,277,282,296,301,303,306,334,340,347,350,361,364,392,394,407,412,417,431,433,434,435,437,454,459,461,473,961])], [(283, [105,106,108,123,127,130,134,147,153,166,172,179,192,196,218,219,225,250,262,265,267,296,304,310,317,340,345,371,380,401,408,409,423,432,433,459,462,465,478,961]), (423, [121,135,136,162,173,175,177,187,193,195,197,200,217,219,224,225,245,251,253,256,267,268,279,296,310,315,318,319,325,345,350,351,353,373,374,392,394,397,400,414,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_14 : PLift (L10.hardsOK 97 5 (List.take 6 (List.drop 105 HL97)) HV97_14 = true) := ⟨by decide +kernel⟩
def HV97_15 : List (List (ℕ × List ℕ)) := [[(178, [109,128,145,152,154,163,170,178,186,194,204,206,207,217,218,230,235,248,268,269,278,293,313,315,327,328,334,336,347,368,369,373,381,382,386,387,390,392,422,465,477,961])], [(176, [96,101,110,123,125,138,158,161,172,181,184,194,211,220,230,238,240,248,267,268,279,282,292,313,322,337,339,340,350,358,373,386,391,398,412,414,421,424,426,454,455,458,477])], [(375, [106,124,126,127,151,153,163,165,166,171,172,232,274,278,291,301,304,321,345,364,366,372,376,377,379,383,387,417,423,427,432,445,477,961])], [(454, [96,109,119,124,125,129,140,167,178,211,232,251,258,265,268,269,286,296,298,311,316,318,325,327,328,330,341,350,363,374,381,383,394,397,408,414,417,422,435,446,459,961]), (486, [97,101,108,123,126,130,135,142,146,150,154,157,159,167,170,178,180,181,192,196,209,219,225,234,242,251,253,267,273,284,288,308,311,334,344,351,353,356,387,396,404,414,426,462,478,961])], [(411, [106,116,121,150,153,155,156,163,165,175,179,180,191,193,194,197,200,204,217,237,239,248,251,270,282,286,300,301,345,355,364,371,373,392,397,403,412,421,432,434,456,464,468]), (475, [148,149,162,166,194,209,211,219,220,237,265,276,280,282,307,328,345,352,364,367,385,390,394,403,414,416,423,432,437,444,451,461,464,465,479,961])], [(347, [105,116,118,121,122,125,127,132,148,162,163,165,175,190,194,195,202,211,221,225,229,232,245,250,269,280,306,307,310,315,318,319,355,372,386,400,403,465,471,961]), (475, [118,131,138,139,149,153,156,191,211,229,234,250,257,277,293,294,306,307,319,335,341,345,350,398,401,410,412,414,431,434,437,456,461,464,465,479,961])], [(347, [100,105,110,114,124,130,139,148,164,195,202,206,208,224,265,284,299,302,307,310,318,321,326,335,350,352,372,380,386,394,397,400,401,403,418,435,454,461,476,478,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_15 : PLift (L10.hardsOK 97 5 (List.take 7 (List.drop 111 HL97)) HV97_15 = true) := ⟨by decide +kernel⟩
def HV97_16 : List (List (ℕ × List ℕ)) := [[(427, [103,106,126,131,139,175,179,187,197,218,220,224,232,237,264,268,270,280,284,291,293,302,310,341,355,362,383,399,403,407,412,417,428,432,451,459,466,961])], [(397, [100,113,114,118,123,126,133,153,166,172,173,191,203,214,217,218,220,229,230,239,245,252,278,309,315,318,347,349,351,362,369,379,385,394,403,410,421,437,440,450,462,961]), (429, [108,114,125,126,132,140,145,148,155,171,172,196,197,203,221,232,239,248,256,257,263,280,284,293,299,303,310,315,325,383,385,386,403,422,433,437,458,464,961])], [(337, [106,109,114,116,117,118,121,134,164,169,194,197,200,217,218,221,225,229,232,238,251,253,257,267,286,290,302,328,334,345,347,351,353,369,371,372,398,407,418,431,478,961]), (341, [112,119,127,134,140,154,166,193,194,203,204,208,209,217,219,245,252,269,286,306,309,325,342,346,376,379,380,382,386,387,392,398,400,412,423,426,443,451,456,961])], [(424, [108,109,138,145,147,153,157,158,165,172,174,177,181,184,188,203,211,219,224,237,244,248,252,261,262,265,277,293,294,300,311,341,346,350,352,362,369,381,394,400,407,410,477,479,961]), (426, [96,101,119,123,126,138,148,152,159,161,168,169,178,182,184,191,192,198,208,212,220,244,253,265,279,293,298,305,311,312,335,337,339,356,397,410,418,423,429,434,443,450,476,961])], [(505, [140,155,156,171,185,206,214,239,257,262,263,277,279,282,302,306,315,322,347,372,379,382,400,401,403,407,421,424,426,428,437,456,466,961])], [(499, [148,153,154,158,185,198,211,214,218,257,261,280,309,310,318,341,343,344,349,353,355,356,361,390,400,410,423,429,434,458,464,466,474,476,961])], [(260, [99,107,115,117,123,126,135,136,148,154,163,169,170,172,189,191,207,219,230,257,262,267,270,277,278,296,300,316,336,340,350,353,382,386,387,392,393,398,400,416,423,424,445,455,458])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_16 : PLift (L10.hardsOK 97 5 (List.take 7 (List.drop 118 HL97)) HV97_16 = true) := ⟨by decide +kernel⟩
def HV97_17 : List (List (ℕ × List ℕ)) := [[(37, [104,111,117,118,119,127,131,175,204,208,229,244,253,274,278,291,300,306,307,309,315,318,321,339,346,369,383,392,394,401,407,409,416,417,429,431,443,444,455,461,961])], [(127, [104,116,117,125,126,153,175,179,220,240,257,262,269,294,303,307,310,312,332,342,345,346,377,390,394,403,407,409,428,429,432,434,443,451,461,462,479,961])], [(245, [107,117,124,125,132,136,140,147,153,158,177,194,195,250,264,274,275,288,300,303,317,335,336,344,346,349,351,375,377,380,392,394,397,403,423,432,443,446,458,470,961])], [(438, [98,102,122,123,135,138,152,192,195,196,200,202,206,211,212,214,217,229,237,244,261,267,270,274,296,313,316,326,334,339,351,363,373,374,398,399,403,409,417,423,433,437,477,961])], [(12, [97,118,120,122,129,140,142,154,168,174,176,195,211,217,220,239,248,255,265,270,305,315,326,334,336,338,347,348,350,352,382,383,390,391,400,404,424,429,443,445,454,461,466])], [(130, [102,109,115,125,129,135,146,154,159,170,188,191,196,198,203,209,230,247,248,257,270,288,292,299,303,311,317,325,338,346,348,351,358,368,381,388,404,410,414,432,438,458,465,477])], [(163, [105,117,121,123,137,139,144,148,154,158,187,191,197,203,221,229,230,247,252,255,257,267,277,280,282,299,302,343,371,376,377,386,388,421,426,443,444,445,446,458,961]), (171, [103,104,112,124,137,144,155,193,212,220,245,248,252,256,263,268,279,280,300,302,311,339,349,350,353,374,397,400,403,404,408,414,423,458,471,474,476,478,961])], [(313, [103,108,109,118,122,124,132,134,149,154,155,161,177,179,198,207,225,230,237,256,268,280,282,302,344,352,361,371,373,377,382,383,390,400,403,431,438,439,464,479,961])], [(115, [105,125,137,155,156,165,169,196,202,203,208,214,238,239,252,265,278,284,302,307,310,339,344,346,353,355,365,366,372,374,390,400,404,412,423,441,451,458,464,476,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_17 : PLift (L10.hardsOK 97 5 (List.take 9 (List.drop 125 HL97)) HV97_17 = true) := ⟨by decide +kernel⟩
def HV97_18 : List (List (ℕ × List ℕ)) := [[(460, [98,101,108,109,115,143,189,191,192,196,200,207,218,219,220,224,227,237,252,255,257,260,277,284,308,310,332,337,351,364,374,385,399,412,416,423,429,431,435,446,462,464,478,961])], [(103, [105,108,109,112,121,123,139,144,155,171,195,207,209,214,218,220,248,251,257,262,264,278,296,299,310,318,325,335,374,399,410,420,428,435,443,458,459,461,476,477,479,961])], [(53, [106,114,127,132,136,149,150,154,173,196,203,206,214,217,229,263,269,278,288,291,293,299,301,310,318,335,349,366,382,397,407,409,412,418,428,429,433,445,454,456,461,468,961]), (181, [108,114,116,123,125,126,127,132,147,156,164,171,177,203,209,218,220,248,250,267,291,304,307,319,336,345,360,361,373,377,392,394,397,400,414,438,451,454,474,961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm97_18 : PLift (L10.hardsOK 97 5 (List.take 3 (List.drop 134 HL97)) HV97_18 = true) := ⟨by decide +kernel⟩
theorem hardAll97 : L10.From 97 5 HL97 0 := by
  have hp : Nat.Prime 97 := by norm_num
  have h5 : 5 < 97 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 8) hp h5 hm97_0.down <|
    L10.From.cons (a := 8) (m := 8) hp h5 hm97_1.down <|
    L10.From.cons (a := 16) (m := 7) hp h5 hm97_2.down <|
    L10.From.cons (a := 23) (m := 6) hp h5 hm97_3.down <|
    L10.From.cons (a := 29) (m := 9) hp h5 hm97_4.down <|
    L10.From.cons (a := 38) (m := 9) hp h5 hm97_5.down <|
    L10.From.cons (a := 47) (m := 7) hp h5 hm97_6.down <|
    L10.From.cons (a := 54) (m := 6) hp h5 hm97_7.down <|
    L10.From.cons (a := 60) (m := 9) hp h5 hm97_8.down <|
    L10.From.cons (a := 69) (m := 7) hp h5 hm97_9.down <|
    L10.From.cons (a := 76) (m := 4) hp h5 hm97_10.down <|
    L10.From.cons (a := 80) (m := 8) hp h5 hm97_11.down <|
    L10.From.cons (a := 88) (m := 9) hp h5 hm97_12.down <|
    L10.From.cons (a := 97) (m := 8) hp h5 hm97_13.down <|
    L10.From.cons (a := 105) (m := 6) hp h5 hm97_14.down <|
    L10.From.cons (a := 111) (m := 7) hp h5 hm97_15.down <|
    L10.From.cons (a := 118) (m := 7) hp h5 hm97_16.down <|
    L10.From.cons (a := 125) (m := 9) hp h5 hm97_17.down <|
    L10.From.cons (a := 134) (m := 3) hp h5 hm97_18.down <|
    L10.From.nil (a := 137) (by decide +kernel)
def ds97 : List ℕ := [0, 1, 3, 4, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 21, 2, 5, 10, 20, 23, 24, 12, 22, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_0 : PLift (seg 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_1 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 0 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_2 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 3 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_3 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 8 10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_4 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 10 22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_5 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 22 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_6 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 24 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_7 : PLift (slice 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 1 36 48 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_8 : PLift (seg 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch97_9 : PLift (seg 48 17611518640451 ((L10.liftH 97 5 HL97)) ds97 3 22 = true) := ⟨by decide +kernel⟩
theorem case97 : PrimeCase 97 :=
  prime_case10 (g := 5) (lift := (L10.liftH 97 5 HL97)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll97) (logSearch_of_spec9 <| search_spec9 (BM := 17611518640451) (ds := ds97) [(1, []), (1, [3, 8, 10, 22, 24, 36, 48]), (1, []), (22, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch97_0.down, ⟨⟨srch97_1.down, ⟨srch97_2.down, ⟨srch97_3.down, ⟨srch97_4.down, ⟨srch97_5.down, ⟨srch97_6.down, ⟨srch97_7.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨srch97_8.down, ⟨srch97_9.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 109 -/

def HL109 : List (List ℕ) := [[0, 1, 2, 4, 7, 13, 26, 44, 46], [0, 1, 2, 10, 12, 14, 22, 23, 41], [0, 1, 3, 6, 9, 22, 40, 50, 52], [0, 1, 3, 6, 12, 25, 43, 45, 53], [0, 1, 3, 6, 19, 37, 47, 49, 51], [0, 1, 3, 9, 16, 22, 40, 50, 52], [0, 1, 5, 11, 12, 23, 24, 31, 45], [0, 1, 6, 7, 13, 22, 32, 43, 50], [0, 1, 6, 12, 22, 23, 29, 40, 50], [0, 1, 6, 13, 19, 37, 47, 49, 51], [0, 1, 6, 15, 19, 37, 47, 49, 51], [0, 1, 6, 17, 19, 37, 47, 49, 51], [0, 1, 6, 18, 19, 37, 47, 49, 51], [0, 1, 6, 19, 20, 37, 47, 49, 51], [0, 1, 6, 19, 23, 37, 47, 49, 51], [0, 1, 6, 19, 26, 37, 47, 49, 51], [0, 1, 6, 19, 37, 39, 47, 49, 51], [0, 1, 6, 19, 37, 42, 47, 49, 51], [0, 1, 7, 16, 26, 33, 34, 44, 48], [0, 1, 7, 16, 26, 33, 37, 44, 48], [0, 1, 7, 16, 26, 37, 44, 48, 49], [0, 1, 7, 18, 28, 30, 32, 38, 44], [0, 1, 7, 18, 28, 32, 33, 38, 44], [0, 1, 7, 19, 23, 37, 44, 46, 48], [0, 1, 8, 9, 22, 31, 36, 42, 43], [0, 1, 8, 14, 23, 34, 44, 46, 48], [0, 1, 8, 22, 29, 31, 36, 42, 43], [0, 1, 8, 22, 31, 32, 36, 42, 43], [0, 1, 9, 11, 13, 21, 22, 40, 53], [0, 1, 11, 15, 21, 22, 28, 37, 47], [0, 1, 12, 13, 20, 21, 34, 43, 48], [0, 1, 12, 13, 20, 34, 41, 43, 48], [0, 1, 12, 13, 20, 34, 43, 44, 48], [0, 1, 13, 16, 34, 44, 46, 48, 51], [0, 1, 13, 20, 31, 41, 43, 45, 48], [0, 1, 14, 23, 28, 34, 35, 46, 47], [0, 1, 16, 20, 23, 34, 44, 46, 48], [0, 1, 18, 28, 30, 32, 35, 36, 41], [0, 1, 19, 29, 31, 33, 36, 37, 42], [0, 1, 19, 32, 33, 34, 42, 44, 46], [0, 2, 4, 8, 10, 13, 17, 26, 44], [0, 4, 6, 9, 13, 22, 40, 50, 52], [0, 4, 13, 31, 41, 43, 45, 49, 51]]
def HV109_0 : List (List (ℕ × List ℕ)) := [[(345, [135,140,147,157,161,166,172,176,231,251,252,254,265,278,288,303,305,314,325,341,347,353,374,378,405,407,417,433,436,449,469,475,486,497,505,525,527,532,538,1081])], [(17, [138,142,154,157,164,183,194,223,224,232,243,245,252,254,282,300,302,303,314,333,340,345,349,370,389,402,404,414,415,427,428,431,440,449,482,485,491,518,523,524,534,1081])], [(481, [131,135,144,146,148,160,177,183,189,192,194,198,210,221,229,231,234,237,245,246,268,269,284,288,297,307,312,345,361,370,389,406,408,410,415,417,446,447,469,500,519,535,539,1081])], [(428, [117,126,137,153,161,164,167,172,176,201,204,210,219,222,228,234,236,256,272,279,286,292,309,311,330,337,351,367,369,386,402,426,441,456,461,471,485,489,490,507,518,527,532,1081])], [(347, [127,138,164,199,203,223,224,228,230,245,249,256,268,270,290,307,313,319,327,328,333,338,348,371,412,413,437,446,448,452,461,464,466,504,513,534,539,1081]), (351, [120,132,137,144,148,154,177,179,192,203,221,222,269,277,280,283,328,333,345,362,377,399,411,413,419,425,432,437,440,467,501,508,513,519,535,1081]), (383, [113,140,148,157,162,166,179,187,218,233,235,251,252,259,270,297,307,325,326,329,333,348,353,377,399,418,419,453,475,480,493,500,1081])], [(481, [119,125,132,135,150,160,166,179,192,198,199,214,218,233,236,245,252,260,267,268,269,303,309,321,322,329,345,355,361,389,431,432,448,449,469,475,486,504,519,525,1081])], [(460, [108,109,111,113,125,130,146,156,160,163,176,194,197,199,203,205,213,218,221,234,247,249,251,259,269,332,344,367,390,395,427,436,442,446,447,449,452,470,496,516,519,525,538,1081])], [(246, [115,135,137,156,164,175,182,205,216,219,224,238,245,252,267,270,282,284,292,306,311,313,315,334,336,360,363,366,368,372,384,402,414,424,446,473,493,499,500,509,513,532,535,1081])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_0 : PLift (L10.hardsOK 109 6 (List.take 8 (List.drop 0 HL109)) HV109_0 = true) := ⟨by decide +kernel⟩
def HV109_1 : List (List (ℕ × List ℕ)) := [[(335, [142,144,154,155,157,160,176,177,179,213,222,228,246,254,262,282,288,322,339,348,399,410,412,424,444,446,451,452,469,471,476,493,500,503,505,531,1081])], [(167, [127,140,156,157,166,178,192,221,223,224,232,233,238,240,249,256,280,290,321,326,333,337,345,346,349,353,364,369,410,415,425,442,461,475,483,489,496,500,504,515,526,1081]), (343, [110,138,142,143,154,155,161,165,175,179,189,203,223,235,236,297,307,326,328,348,349,419,427,435,440,448,456,461,464,472,491,493,503,523,526,535,539,1081]), (351, [112,128,147,155,174,176,178,179,203,207,218,223,252,258,280,288,311,328,335,338,343,377,378,387,404,415,423,431,440,464,467,476,477,485,503,515,532,1081])], [(167, [110,113,119,127,135,162,167,179,189,199,203,207,223,235,238,256,265,268,277,279,283,297,307,315,325,329,334,339,340,347,350,364,370,391,407,408,416,431,465,467,477,493,533,1081]), (343, [123,125,128,131,132,137,138,142,164,165,175,179,181,189,193,203,221,279,282,305,315,333,352,361,403,404,432,440,452,461,477,485,515,525,527,538,539,1081]), (351, [110,111,119,135,162,212,214,232,235,258,265,267,270,277,278,279,284,300,305,307,314,358,374,378,402,419,427,436,447,456,461,471,473,505,507,534,1081])], [(343, [120,123,131,137,154,155,164,167,183,184,189,202,216,218,234,243,245,251,272,277,278,286,292,326,335,339,345,358,364,400,402,403,424,434,452,461,464,467,493,525,1081]), (351, [131,135,179,203,222,228,234,235,245,264,269,278,288,315,319,327,333,336,345,350,378,403,409,415,428,431,449,453,470,489,496,504,505,513,538,1081])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_1 : PLift (L10.hardsOK 109 6 (List.take 4 (List.drop 8 HL109)) HV109_1 = true) := ⟨by decide +kernel⟩
def HV109_2 : List (List (ℕ × List ℕ)) := [[(167, [120,125,135,144,148,161,181,184,187,201,228,233,249,251,254,259,267,272,278,280,284,297,325,326,328,352,369,388,389,403,419,446,448,489,500,505,513,531,1081]), (343, [110,112,128,132,140,142,154,156,177,189,192,199,212,231,238,300,312,333,336,339,345,347,353,358,374,401,417,419,432,440,467,476,478,503,505,527,539,1081]), (351, [110,112,113,155,183,184,212,218,223,228,234,262,269,278,286,353,355,361,369,377,412,415,430,434,437,440,444,475,478,480,485,486,504,505,539,1081])], [(335, [127,141,155,195,202,220,232,233,235,268,277,284,288,305,319,328,347,349,357,364,371,378,387,396,402,414,430,437,440,445,452,467,478,491,495,501,503,504,535,1081]), (351, [123,138,147,167,174,177,189,206,214,224,233,245,259,272,278,283,302,305,319,325,333,339,341,348,371,402,410,444,445,452,456,467,473,490,508,523,1081])], [(335, [123,134,143,154,156,175,177,179,192,199,203,212,224,231,234,251,265,277,279,282,309,341,343,349,387,392,403,408,424,431,435,440,449,505,515,526,535,538,1081]), (351, [109,113,140,141,142,144,174,233,245,262,272,276,278,282,283,302,307,314,317,319,358,361,374,424,432,433,435,452,461,464,470,475,481,492,504,1081])], [(335, [120,149,154,155,161,164,175,181,189,222,229,232,271,278,288,302,305,318,328,336,339,347,355,358,361,370,389,414,415,419,422,448,461,489,493,504,508,534,1081]), (351, [136,155,157,183,193,210,219,220,224,231,243,259,272,277,284,297,329,338,350,358,361,371,377,405,413,414,415,419,432,446,450,452,455,461,464,483,500,508,1081])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_2 : PLift (L10.hardsOK 109 6 (List.take 4 (List.drop 12 HL109)) HV109_2 = true) := ⟨by decide +kernel⟩
def HV109_3 : List (List (ℕ × List ℕ)) := [[(335, [109,111,155,171,175,189,224,229,245,259,262,276,279,282,288,305,313,326,335,339,341,344,349,355,358,402,415,433,451,489,503,504,505,508,523,539,1081]), (367, [110,124,142,147,156,199,201,202,211,234,243,245,251,254,259,278,291,327,334,341,343,347,358,361,371,392,412,414,440,446,467,493,495,501,515,1081])], [(335, [113,127,135,142,155,156,179,189,232,233,234,235,238,270,277,297,315,327,353,370,403,422,432,434,436,440,461,477,483,493,503,504,513,515,538,539,1081]), (367, [111,112,119,124,132,141,155,165,179,211,222,236,243,262,278,300,302,305,324,329,334,341,364,387,410,425,434,440,449,461,476,497,503,505,508,1081])], [(492, [118,135,141,148,167,171,200,206,210,223,232,252,260,267,268,269,284,285,311,322,324,354,356,357,368,380,390,391,412,414,424,426,429,430,437,447,461,470,480,489,508,513,526,1081])], [(428, [111,114,117,122,127,141,175,178,191,199,203,218,223,234,235,238,254,256,260,270,276,299,300,305,314,319,324,332,381,388,405,413,420,447,473,475,476,486,500,503,505,509,537,1081])], [(317, [109,131,138,147,155,156,163,171,175,178,193,207,212,220,222,223,229,234,258,264,312,315,322,328,334,361,415,416,430,433,437,443,449,471,478,485,491,508,522,1081])], [(95, [123,154,157,175,177,187,192,193,231,236,256,290,292,324,338,364,378,389,392,402,404,409,431,434,445,469,472,473,478,485,495,496,501,512,528,532,539,1081])], [(500, [108,116,118,122,125,137,140,142,150,154,160,168,175,181,193,205,224,235,251,257,267,300,312,326,342,359,361,363,366,378,395,424,444,446,447,451,467,491,504,510,523,525,527,531,1081])], [(324, [113,118,135,138,141,144,161,176,178,181,185,205,208,222,232,254,256,258,270,283,288,292,311,319,330,380,382,390,397,408,413,414,431,437,440,445,449,464,469,477,490,504,515,532])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_3 : PLift (L10.hardsOK 109 6 (List.take 8 (List.drop 16 HL109)) HV109_3 = true) := ⟨by decide +kernel⟩
def HV109_4 : List (List (ℕ × List ℕ)) := [[(222, [115,117,123,141,164,165,194,200,219,223,232,233,236,246,252,276,282,283,284,292,302,312,314,315,325,359,398,402,406,427,434,435,436,437,471,478,483,486,510,513,515,516,539])], [(361, [110,141,149,152,176,177,187,194,198,207,220,256,272,276,279,284,292,314,315,324,333,339,341,349,361,362,399,419,424,434,445,446,470,480,483,489,503,522,532,1081])], [(222, [111,112,114,125,127,139,154,156,176,194,217,222,229,233,246,259,283,286,292,303,305,314,322,324,342,352,359,363,366,411,416,436,437,441,451,461,464,491,492,493,500,504,518,522,535])], [(206, [111,112,114,117,125,126,141,160,165,166,199,219,221,229,259,264,283,291,307,312,324,330,331,337,357,366,375,379,382,391,402,405,413,418,427,444,446,478,495,508,513,516,529,1081])], [(264, [112,117,130,132,147,153,155,163,176,178,181,191,199,200,219,228,231,245,252,265,278,314,361,376,384,385,386,394,398,405,411,424,431,437,452,456,496,518,519,522,523,526])], [(207, [110,127,131,132,135,138,154,157,181,189,199,201,210,214,234,235,240,259,265,272,280,297,336,337,346,369,399,423,427,432,433,471,495,503,519,523,525,526,1081])], [(377, [136,138,146,155,162,163,164,202,214,221,236,243,258,260,302,307,309,315,319,322,329,334,337,355,374,384,423,425,451,452,461,473,476,480,483,501,503,524,1081])], [(377, [141,144,165,167,174,179,202,218,229,231,233,235,236,242,243,264,267,271,272,277,278,279,302,321,326,345,348,369,378,405,433,441,447,483,501,505,508,522,1081])], [(313, [110,119,120,125,136,164,174,194,195,228,249,250,256,267,268,270,288,302,312,337,339,349,352,369,377,403,417,424,437,440,441,446,447,452,476,483,500,504,523,532,533,1081])], [(443, [113,135,142,149,154,162,187,193,211,233,262,272,283,286,329,347,362,372,377,389,393,400,405,423,434,441,451,454,455,470,489,492,493,501,508,510,531,1081])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_4 : PLift (L10.hardsOK 109 6 (List.take 10 (List.drop 24 HL109)) HV109_4 = true) := ⟨by decide +kernel⟩
def HV109_5 : List (List (ℕ × List ℕ)) := [[(445, [125,154,164,178,188,212,218,228,231,251,258,284,309,321,324,326,327,335,350,362,364,369,388,404,417,427,431,434,469,483,486,495,516,532,534,536,1081])], [(311, [110,119,140,143,149,166,167,171,179,181,183,187,222,223,229,234,245,249,254,277,280,283,286,311,314,315,319,337,392,403,406,419,431,447,449,469,475,523,538,1081])], [(382, [109,125,128,130,132,137,140,165,177,182,220,231,248,251,259,261,284,303,319,322,343,365,367,371,390,421,431,432,437,440,441,447,461,465,483,495,522,524,526,527,534,1081])], [(489, [125,144,157,176,183,188,198,203,207,210,218,234,235,236,278,283,297,300,312,340,343,352,355,361,368,387,389,392,417,424,434,440,445,458,470,495,515,524,525,1081]), (491, [141,142,146,174,175,189,202,214,234,235,243,249,260,284,333,338,342,352,355,361,387,417,433,435,448,464,478,486,495,496,522,524,525,532,534,1081])], [(468, [111,114,132,144,163,176,181,182,206,213,240,243,269,270,286,288,297,303,305,306,316,338,346,361,368,385,395,418,432,434,444,447,463,489,501,505,512,515,522,525,526,534,538,1081]), (490, [126,135,138,140,141,149,150,182,201,206,225,231,232,242,245,246,252,262,264,289,292,303,306,324,330,347,360,363,369,376,383,387,396,405,434,449,452,461,475,481,485,493,538,1081]), (491, [113,119,137,155,163,167,176,188,198,207,224,238,283,288,296,303,306,309,325,326,338,345,350,370,372,387,389,399,419,445,446,449,496,501,503,504,524,1081])], [(136, [134,138,149,153,172,203,231,232,236,246,277,284,292,313,319,325,326,333,340,342,354,356,357,359,382,383,385,396,400,407,418,421,424,434,467,471,483,491,500,503,515,528,538,539])], [(362, [114,138,140,147,163,172,174,186,194,200,206,210,225,228,258,266,270,271,284,292,302,312,313,326,337,344,354,363,367,375,396,420,422,429,433,436,447,450,451,486,505,526,527,1081])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_5 : PLift (L10.hardsOK 109 6 (List.take 7 (List.drop 34 HL109)) HV109_5 = true) := ⟨by decide +kernel⟩
def HV109_6 : List (List (ℕ × List ℕ)) := [[(346, [122,144,149,150,161,175,176,178,200,213,235,262,265,269,282,283,292,302,315,319,324,333,336,344,368,373,381,384,390,397,411,414,426,427,432,437,445,447,461,510,531,533,1081])], [(171, [109,111,124,154,161,166,171,187,189,207,211,217,220,231,235,238,243,251,254,283,295,325,355,361,404,405,419,427,430,435,470,472,473,483,489,519,526,527,1081])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm109_6 : PLift (L10.hardsOK 109 6 (List.take 2 (List.drop 41 HL109)) HV109_6 = true) := ⟨by decide +kernel⟩
theorem hardAll109 : L10.From 109 6 HL109 0 := by
  have hp : Nat.Prime 109 := by norm_num
  have h5 : 5 < 109 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 8) hp h5 hm109_0.down <|
    L10.From.cons (a := 8) (m := 4) hp h5 hm109_1.down <|
    L10.From.cons (a := 12) (m := 4) hp h5 hm109_2.down <|
    L10.From.cons (a := 16) (m := 8) hp h5 hm109_3.down <|
    L10.From.cons (a := 24) (m := 10) hp h5 hm109_4.down <|
    L10.From.cons (a := 34) (m := 7) hp h5 hm109_5.down <|
    L10.From.cons (a := 41) (m := 2) hp h5 hm109_6.down <|
    L10.From.nil (a := 43) (by decide +kernel)
def ds109 : List ℕ := [0, 1, 4, 7, 9, 11, 12, 14, 17, 18, 20, 21, 23, 26, 6, 8, 10, 13, 15, 16, 19, 22, 24, 25, 27, 2, 5, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_0 : PLift (seg 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_1 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 0 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_2 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 7 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_3 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 9 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_4 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 12 15 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_5 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 15 28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_6 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 28 46 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_7 : PLift (slice 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 1 46 54 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch109_8 : PLift (seg 54 5630599083590219 ((L10.liftH 109 6 HL109)) ds109 2 26 = true) := ⟨by decide +kernel⟩
theorem case109 : PrimeCase 109 :=
  prime_case10 (g := 6) (lift := (L10.liftH 109 6 HL109)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll109) (logSearch_of_spec9 <| search_spec9 (BM := 5630599083590219) (ds := ds109) [(1, []), (1, [7, 9, 12, 15, 28, 46, 54]), (26, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch109_0.down, ⟨⟨srch109_1.down, ⟨srch109_2.down, ⟨srch109_3.down, ⟨srch109_4.down, ⟨srch109_5.down, ⟨srch109_6.down, ⟨srch109_7.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨srch109_8.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩)

/-! ### p = 113 -/

def HL113 : List (List ℕ) := [[0, 0, 2, 4, 19, 28, 32, 36, 49], [0, 0, 2, 8, 13, 16, 36, 39, 49], [0, 0, 2, 13, 18, 32, 36, 39, 43], [0, 0, 3, 12, 32, 34, 45, 52, 54], [0, 0, 4, 7, 11, 24, 26, 37, 42], [0, 0, 4, 8, 12, 17, 31, 40, 53], [0, 0, 4, 8, 12, 28, 32, 36, 40], [0, 1, 2, 3, 8, 13, 27, 28, 36], [0, 1, 2, 4, 8, 13, 18, 24, 27], [0, 1, 2, 5, 8, 24, 25, 27, 37], [0, 1, 2, 5, 8, 28, 48, 49, 50], [0, 1, 2, 6, 8, 13, 24, 27, 37], [0, 1, 2, 6, 8, 13, 24, 27, 49], [0, 1, 2, 6, 10, 15, 24, 37, 52], [0, 1, 2, 7, 9, 28, 37, 39, 50], [0, 1, 2, 7, 12, 26, 27, 35, 55], [0, 1, 2, 8, 9, 10, 13, 16, 36], [0, 1, 2, 8, 9, 15, 24, 28, 44], [0, 1, 2, 8, 12, 13, 24, 27, 36], [0, 1, 2, 8, 12, 13, 24, 27, 37], [0, 1, 2, 8, 12, 13, 27, 34, 36], [0, 1, 2, 8, 12, 13, 27, 36, 40], [0, 1, 2, 8, 12, 17, 25, 27, 36], [0, 1, 2, 8, 12, 25, 27, 29, 36], [0, 1, 2, 8, 13, 16, 18, 24, 27], [0, 1, 2, 8, 13, 16, 24, 27, 37], [0, 1, 2, 8, 13, 22, 24, 27, 37], [0, 1, 2, 8, 13, 24, 27, 28, 37], [0, 1, 2, 8, 13, 24, 27, 28, 48], [0, 1, 2, 8, 13, 27, 28, 36, 41], [0, 1, 2, 8, 17, 24, 27, 37, 50], [0, 1, 2, 8, 17, 36, 39, 49, 50], [0, 1, 2, 9, 22, 25, 29, 37, 42], [0, 1, 2, 13, 18, 32, 36, 39, 43], [0, 1, 2, 15, 24, 28, 44, 45, 52], [0, 1, 4, 7, 17, 20, 36, 49, 50], [0, 1, 4, 8, 14, 21, 28, 32, 35], [0, 1, 4, 8, 17, 27, 36, 49, 50], [0, 2, 3, 5, 14, 34, 36, 47, 54], [0, 2, 3, 17, 19, 26, 39, 46, 54], [0, 2, 4, 5, 7, 16, 36, 38, 49], [0, 2, 4, 5, 19, 21, 28, 41, 48], [0, 2, 4, 7, 16, 22, 36, 38, 49], [0, 2, 4, 7, 17, 21, 22, 36, 38], [0, 2, 4, 7, 18, 21, 36, 38, 51], [0, 2, 4, 7, 21, 28, 36, 38, 51], [0, 2, 4, 7, 21, 34, 36, 38, 51], [0, 2, 4, 8, 12, 27, 32, 36, 40], [0, 2, 4, 8, 12, 32, 36, 39, 40], [0, 2, 4, 8, 18, 21, 38, 50, 51], [0, 2, 4, 9, 18, 25, 29, 38, 51], [0, 2, 4, 11, 31, 32, 33, 39, 43], [0, 2, 4, 13, 16, 19, 27, 36, 49], [0, 2, 4, 17, 22, 24, 26, 29, 43], [0, 2, 4, 19, 27, 36, 43, 44, 49], [0, 2, 4, 20, 24, 28, 41, 48, 52], [0, 2, 5, 8, 13, 22, 24, 27, 36], [0, 2, 5, 14, 20, 34, 36, 47, 54], [0, 2, 5, 14, 34, 35, 41, 42, 48], [0, 2, 5, 14, 34, 36, 39, 42, 47], [0, 2, 5, 15, 19, 20, 34, 36, 54], [0, 2, 5, 15, 34, 35, 36, 42, 47], [0, 2, 5, 16, 19, 34, 36, 49, 54], [0, 2, 5, 19, 25, 28, 32, 41, 48], [0, 2, 5, 19, 26, 34, 36, 49, 54], [0, 2, 5, 19, 32, 34, 36, 49, 54], [0, 2, 6, 10, 25, 30, 34, 38, 54], [0, 2, 6, 10, 30, 34, 37, 38, 54], [0, 2, 6, 11, 16, 22, 25, 54, 55], [0, 2, 6, 16, 19, 36, 48, 49, 54], [0, 2, 6, 20, 22, 35, 42, 49, 55], [0, 2, 6, 22, 25, 35, 42, 44, 55], [0, 2, 6, 22, 25, 35, 42, 49, 55], [0, 2, 7, 10, 16, 23, 27, 36, 49], [0, 2, 7, 13, 16, 23, 27, 36, 49], [0, 2, 7, 15, 20, 28, 33, 42, 47], [0, 2, 7, 16, 23, 27, 36, 42, 49], [0, 2, 7, 16, 23, 27, 36, 43, 49], [0, 2, 7, 16, 23, 27, 36, 49, 54], [0, 2, 7, 18, 21, 31, 50, 51, 52], [0, 2, 7, 18, 21, 43, 50, 51, 52], [0, 2, 8, 9, 13, 22, 27, 29, 36], [0, 2, 8, 11, 40, 41, 42, 48, 53], [0, 2, 8, 13, 28, 36, 39, 49, 50], [0, 2, 9, 13, 30, 33, 37, 40, 50], [0, 2, 9, 22, 29, 37, 39, 41, 42], [0, 2, 9, 22, 29, 37, 41, 42, 48], [0, 2, 9, 29, 30, 31, 37, 41, 54], [0, 2, 9, 29, 31, 37, 38, 42, 51], [0, 2, 11, 14, 17, 25, 34, 47, 54], [0, 2, 11, 31, 32, 33, 39, 43, 48], [0, 2, 11, 31, 33, 44, 51, 53, 55], [0, 2, 12, 31, 32, 33, 36, 39, 55], [0, 2, 13, 14, 16, 20, 36, 39, 49], [0, 2, 13, 16, 19, 23, 27, 36, 49], [0, 2, 13, 19, 20, 21, 26, 28, 47], [0, 2, 13, 20, 22, 24, 25, 27, 36], [0, 2, 13, 20, 22, 24, 27, 36, 42], [0, 2, 13, 20, 24, 27, 28, 37, 39], [0, 2, 13, 20, 24, 27, 28, 39, 48], [0, 2, 13, 20, 24, 27, 28, 48, 51], [0, 2, 15, 19, 28, 35, 44, 48, 49], [0, 2, 15, 20, 22, 24, 27, 38, 41], [0, 2, 15, 20, 22, 24, 27, 41, 48], [0, 2, 15, 20, 22, 24, 27, 41, 54], [0, 2, 15, 22, 29, 35, 36, 38, 42], [0, 2, 17, 25, 34, 41, 42, 47, 54], [0, 2, 18, 22, 26, 39, 46, 50, 54], [0, 2, 19, 21, 32, 39, 43, 46, 47], [0, 2, 20, 22, 24, 27, 37, 41, 42], [0, 2, 21, 30, 32, 43, 49, 50, 51], [0, 2, 22, 23, 24, 30, 34, 35, 49], [0, 4, 5, 21, 24, 28, 31, 41, 47], [0, 4, 7, 17, 23, 32, 36, 37, 53], [0, 4, 7, 23, 28, 32, 36, 48, 49], [0, 4, 7, 28, 29, 32, 36, 42, 49], [0, 4, 8, 12, 19, 28, 32, 36, 49], [0, 4, 8, 13, 18, 22, 27, 36, 49], [0, 4, 8, 13, 18, 27, 36, 40, 49], [0, 4, 8, 13, 36, 39, 49, 50, 55], [0, 4, 8, 15, 24, 28, 32, 45, 52], [0, 4, 8, 17, 18, 24, 31, 40, 53], [0, 4, 8, 17, 18, 24, 32, 40, 53], [0, 4, 8, 17, 18, 24, 40, 43, 53], [0, 4, 8, 18, 21, 24, 28, 32, 47], [0, 4, 8, 20, 21, 28, 32, 35, 51], [0, 4, 8, 20, 21, 28, 32, 46, 47], [0, 4, 8, 21, 28, 32, 36, 40, 47], [0, 4, 8, 23, 32, 36, 40, 50, 53], [0, 4, 9, 14, 18, 23, 32, 45, 52], [0, 4, 9, 14, 23, 32, 36, 45, 52], [0, 4, 9, 18, 31, 38, 42, 46, 51], [0, 4, 9, 32, 35, 45, 46, 51, 52], [0, 4, 10, 17, 24, 28, 31, 52, 53], [0, 4, 11, 20, 24, 28, 41, 48, 52], [0, 4, 12, 19, 27, 32, 40, 47, 55], [0, 4, 13, 14, 20, 27, 36, 49, 52], [0, 4, 13, 14, 20, 28, 36, 49, 52], [0, 4, 13, 14, 20, 36, 39, 49, 52], [0, 4, 13, 20, 24, 28, 33, 38, 47], [0, 4, 13, 23, 32, 45, 46, 52, 53], [0, 4, 14, 17, 20, 24, 28, 43, 52], [0, 4, 16, 17, 24, 28, 31, 47, 52], [0, 4, 16, 17, 24, 28, 42, 43, 52], [0, 4, 17, 24, 28, 32, 36, 43, 52], [0, 4, 18, 19, 28, 32, 36, 48, 49], [0, 4, 19, 28, 32, 36, 46, 49, 52]]
def HV113_0 : List (List (ℕ × List ℕ)) := [[(5, [113,114,125,133,135,146,151,156,167,173,176,177,207,208,209,216,218,229,240,273,306,313,324,344,354,359,366,393,426,429,436,440,444,471,486,490,501,521,534,537,1121]), (6, [115,116,126,129,130,140,142,143,147,148,161,186,191,194,223,229,247,273,298,304,308,323,349,353,357,367,370,391,393,409,418,419,420,422,425,428,459,469,477,480,482,494,496,516])], [(13, [120,134,146,151,153,175,177,178,181,188,205,208,209,221,227,241,245,247,248,254,258,260,267,297,306,317,339,340,366,369,385,392,432,438,440,452,496,497,498,532,534,535,550,1121]), (14, [117,132,142,152,157,166,170,191,196,204,206,210,213,214,221,230,233,235,237,258,272,273,292,298,303,306,318,323,339,362,379,380,420,421,425,429,452,483,503,504,508,516,518,532])], [(257, [113,123,125,131,138,143,156,160,163,169,172,173,194,219,220,221,224,229,233,237,272,326,334,350,361,369,378,386,408,412,429,433,438,462,498,503,509,518,529,534,537,1121]), (258, [126,139,145,147,149,161,186,197,198,200,214,221,222,237,261,282,292,300,303,311,314,322,326,339,349,357,395,400,406,419,422,440,444,476,480,492,493,507,525,532,535,540,549,554])], [(9, [114,119,124,138,152,165,169,173,185,187,209,211,217,220,228,251,267,293,297,298,314,318,324,326,336,340,359,360,404,407,420,424,429,432,438,483,504,512,522,531,537,539,547,549,553,554,1121]), (10, [112,127,130,137,140,141,142,143,150,156,190,195,198,203,216,223,248,256,266,273,295,305,324,325,341,348,354,356,373,384,408,417,422,423,427,454,464,477,493,502,507,509,513,516,531])], [(369, [135,137,164,174,175,185,199,205,216,223,244,292,305,341,361,369,373,379,405,413,417,422,438,443,444,450,452,460,469,478,480,494,496,507,508,525,532,534,549,558,1121]), (370, [120,121,126,129,133,142,162,172,174,188,189,190,213,216,217,232,237,247,254,259,268,283,295,296,318,322,344,356,370,378,379,381,390,391,392,394,400,401,405,406,459,510,540,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_0 : PLift (L10.hardsOK 113 3 (List.take 5 (List.drop 0 HL113)) HV113_0 = true) := ⟨by decide +kernel⟩
def HV113_1 : List (List (ℕ × List ℕ)) := [[(17, [114,131,137,151,159,160,164,169,176,188,198,215,216,224,237,244,252,257,267,283,292,322,326,340,343,344,351,355,360,361,363,369,403,409,417,422,430,448,455,486,532,547,559,1121]), (18, [118,120,124,127,140,141,142,148,168,172,195,196,200,203,206,210,222,232,251,254,255,258,293,295,338,348,356,380,384,387,416,425,441,459,464,466,482,494,497,508,535,542,547,558])], [(17, [115,120,125,134,143,151,159,163,171,183,185,192,202,208,209,252,257,267,306,311,317,322,339,342,343,356,360,374,390,394,412,413,431,450,452,469,486,498,510,516,521,544,549,1121]), (18, [112,120,121,127,132,133,140,145,149,150,152,167,196,203,204,206,222,235,237,240,251,266,285,288,293,296,305,317,322,323,333,335,351,381,390,394,407,409,442,445,450,492,498,532])], [(122, [141,148,181,184,195,214,224,227,235,238,239,240,244,254,259,266,291,292,297,329,333,335,338,352,353,362,382,390,415,422,428,429,435,450,464,483,494,502,512,541,545,554,1121])], [(434, [132,135,137,152,162,184,193,194,200,216,217,236,252,254,269,288,298,303,304,306,311,361,364,369,392,395,400,416,420,436,442,466,474,478,480,496,507,513,525,529,531,536,539,549,1121]), (442, [112,115,118,124,147,191,194,197,205,213,229,252,259,266,282,291,295,316,318,324,338,339,341,347,349,378,384,394,398,405,408,416,442,455,464,477,482,494,498,512,516,528,534,539,1121])], [(223, [133,152,156,168,172,177,198,202,205,207,215,218,243,259,273,288,293,298,301,306,311,334,357,382,417,426,430,435,448,501,513,534,536,549,1121])], [(130, [115,118,124,148,181,204,222,228,229,233,244,252,291,296,302,314,328,333,335,339,344,361,367,369,398,406,415,427,435,448,460,471,476,478,482,493,494,504,513,533,540,549,553]), (138, [140,142,145,162,210,212,221,226,227,228,237,250,260,261,274,285,301,306,311,317,390,391,395,397,402,408,419,425,427,429,440,459,460,461,464,474,516,518,536,539,547,559])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_1 : PLift (L10.hardsOK 113 3 (List.take 6 (List.drop 5 HL113)) HV113_1 = true) := ⟨by decide +kernel⟩
def HV113_2 : List (List (ℕ × List ℕ)) := [[(242, [112,121,129,141,146,157,166,181,198,222,223,238,250,252,255,257,259,268,283,292,295,359,361,362,378,379,397,398,412,420,426,441,476,477,478,484,492,498,502,526,536,537,1121]), (506, [112,120,133,147,184,189,191,194,196,206,222,224,227,235,238,247,251,266,267,277,283,291,304,306,343,368,370,391,394,407,420,429,434,442,445,448,476,493,494,507,513,534,535,539,1121])], [(242, [129,147,168,177,179,186,191,195,202,217,222,234,238,244,252,258,268,278,282,283,285,291,314,323,338,392,398,403,407,416,421,423,448,452,465,474,476,513,532,533,535,550,1121])], [(85, [114,120,159,165,174,198,201,202,224,227,235,247,283,291,296,297,305,314,317,340,353,354,382,393,409,416,434,435,457,459,461,462,469,470,474,502,513,529,535,537,542,558,559])], [(393, [120,123,124,172,175,188,192,198,204,205,218,226,230,238,240,251,252,272,291,301,304,313,317,342,392,393,408,429,448,482,490,501,513,518,534,535,537,541,547,1121])], [(61, [143,150,153,163,169,175,176,187,206,209,212,218,221,227,253,256,268,285,317,324,327,328,338,355,373,379,396,402,405,410,418,429,431,439,460,466,497,503,531,541,558,1121])], [(18, [122,124,129,137,148,155,177,184,186,203,223,224,227,238,250,253,255,266,283,293,297,303,305,314,348,349,362,378,379,381,391,403,408,409,427,435,452,462,469,475,486,513,522,531]), (82, [115,141,150,172,180,181,184,186,196,198,221,238,243,247,254,273,282,288,291,295,317,333,353,361,362,370,380,381,395,409,419,421,426,432,450,457,471,474,524,529,532,536,539])], [(20, [112,116,124,130,133,136,143,166,174,180,182,194,224,235,239,291,292,295,297,303,304,326,357,362,389,400,409,421,434,450,459,478,480,482,486,489,507,518,524,529,532,549,553])], [(143, [131,138,158,160,164,171,175,185,205,216,219,223,226,227,250,257,268,272,273,274,283,284,301,311,325,345,351,359,379,414,415,430,432,445,478,494,501,503,518,541,549,550,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_2 : PLift (L10.hardsOK 113 3 (List.take 8 (List.drop 11 HL113)) HV113_2 = true) := ⟨by decide +kernel⟩
def HV113_3 : List (List (ℕ × List ℕ)) := [[(250, [116,121,140,168,170,185,186,191,196,198,226,227,230,235,244,251,288,295,298,303,335,338,348,369,370,381,398,400,401,425,436,447,448,461,464,466,475,496,501,502,551,553,557,559,1121]), (490, [126,141,143,162,197,223,228,233,237,282,288,291,295,324,325,331,335,347,348,349,354,357,363,390,394,397,406,421,429,436,452,461,467,471,482,496,507,510,513,520,552,558,1121])], [(79, [114,137,143,150,151,153,156,160,164,176,185,190,192,194,207,224,238,241,246,247,257,274,301,306,311,325,335,339,351,374,416,438,443,445,457,464,484,490,494,521,534,558,1121])], [(79, [114,117,125,137,154,163,164,178,185,190,215,230,251,255,257,269,272,273,277,291,295,298,311,325,327,351,358,364,379,404,415,448,462,469,476,479,490,496,501,518,521,523,525,533,550,1121])], [(378, [132,141,145,168,180,217,218,235,236,247,258,268,271,291,295,296,315,318,325,326,348,352,370,391,403,425,427,428,435,445,454,461,469,476,480,521,522,531,535,540,547,549,550,552,1121])], [(501, [124,131,134,171,178,181,190,194,228,241,254,288,293,304,324,334,343,351,352,378,396,407,429,444,445,471,482,490,501,504,505,521,534,1121])], [(402, [127,137,150,157,165,189,194,203,212,213,224,226,251,317,328,347,361,378,382,389,394,407,415,416,420,432,434,435,442,445,448,452,459,464,469,473,475,483,492,496,502,513,534,541,547,1121]), (410, [115,121,136,141,148,158,170,186,196,202,221,226,229,240,241,243,244,248,250,251,256,257,259,262,272,291,298,333,339,341,378,390,391,423,424,452,459,461,466,498,503,513,532,539,1121]), (442, [117,126,127,147,149,192,198,206,221,227,240,245,255,256,257,266,283,285,305,325,326,332,339,347,354,359,406,417,421,428,460,462,468,478,497,498,502,504,508,510,534,536,539,550,1121]), (506, [112,120,141,143,168,170,193,198,223,253,258,283,291,301,306,311,313,330,334,359,391,392,398,399,412,421,426,435,453,454,462,473,477,492,493,502,510,512,513,518,525,539,542,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_3 : PLift (L10.hardsOK 113 3 (List.take 6 (List.drop 19 HL113)) HV113_3 = true) := ⟨by decide +kernel⟩
def HV113_4 : List (List (ℕ × List ℕ)) := [[(210, [112,118,133,140,142,148,161,168,172,174,196,197,230,248,251,260,277,288,291,301,306,313,333,349,351,354,367,374,380,406,422,428,429,441,442,460,478,486,498,523,533,553]), (250, [121,143,144,150,156,161,172,195,214,221,227,235,240,243,245,251,253,255,256,272,288,293,296,301,314,317,324,349,352,369,400,406,423,442,450,461,475,509,510,533,535,549,554,1121]), (506, [118,126,133,148,162,172,195,197,200,212,222,232,247,252,255,261,283,293,295,299,304,314,317,341,354,379,390,397,398,418,424,435,459,466,477,486,497,525,531,532,534,539,548,549,1121])], [(250, [112,136,143,155,157,167,174,182,188,191,193,202,218,222,228,233,235,241,251,277,283,291,300,304,314,316,334,354,381,395,403,419,436,457,461,466,482,486,490,529,539,551,553,558,1121]), (474, [119,133,136,139,145,147,170,177,182,206,213,227,241,250,251,256,259,285,295,305,328,347,351,361,367,394,400,409,410,415,427,429,456,457,465,466,482,494,503,519,525,532,533,540,547,1121])], [(378, [123,141,147,152,167,186,193,196,198,216,221,226,237,254,257,258,273,274,288,313,314,322,330,348,362,369,373,385,389,394,406,407,417,420,421,464,466,474,484,502,508,524,529,530,536,1121])], [(370, [112,161,164,173,191,224,227,228,230,251,256,257,261,282,292,306,317,339,345,354,367,395,405,420,421,442,452,459,462,464,466,471,474,476,490,496,510,512,529,530,536,541,1121])], [(85, [141,165,168,169,173,205,232,233,237,238,241,251,258,260,270,282,296,301,311,328,333,335,343,344,356,359,369,378,402,407,412,413,436,438,454,469,480,482,522,525,533,536,541,1121])], [(272, [120,127,137,140,142,144,147,168,184,191,193,194,196,206,212,213,216,227,253,258,295,297,326,332,344,356,361,362,367,370,379,384,425,436,442,450,466,469,486,513,541,549,559])], [(77, [124,130,154,156,164,167,169,171,177,185,205,207,209,212,215,218,235,247,256,258,274,277,292,306,322,324,341,352,367,392,404,414,416,425,444,454,457,474,476,483,519,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_4 : PLift (L10.hardsOK 113 3 (List.take 7 (List.drop 25 HL113)) HV113_4 = true) := ⟨by decide +kernel⟩
def HV113_5 : List (List (ℕ × List ℕ)) := [[(242, [121,140,149,155,158,164,174,182,184,198,202,203,214,216,221,241,244,251,300,311,328,336,339,360,362,379,396,398,403,418,420,441,457,473,477,484,497,512,521,528,540,554,1121])], [(266, [126,132,141,142,167,194,221,232,233,239,244,247,248,285,301,304,305,311,318,321,334,349,374,381,391,396,408,424,425,426,428,429,448,459,462,466,473,476,482,503,508,532,558])], [(456, [116,121,129,133,143,158,168,170,180,191,196,197,198,204,210,228,252,254,258,274,296,301,312,344,347,357,371,373,384,397,428,478,482,484,489,493,507,512,513,524,530,533,534,553,555,1121])], [(290, [117,131,162,167,193,198,206,214,216,218,223,224,228,233,238,248,260,268,277,282,283,288,296,301,304,305,318,325,334,347,354,391,405,408,415,426,442,473,502,510,521,522,528])], [(18, [112,116,117,147,148,155,170,172,193,197,203,210,212,240,247,252,255,257,266,300,311,333,335,357,370,382,408,426,428,429,436,442,445,448,458,461,478,482,484,497,513,531])], [(276, [115,129,139,140,145,182,196,206,224,237,244,252,257,259,261,274,288,291,295,296,297,300,301,306,313,324,326,332,348,359,379,397,403,407,419,426,429,441,461,466,494,498,501,512])], [(20, [116,126,132,133,141,145,147,148,168,179,194,196,202,212,213,222,224,277,293,300,311,333,335,341,354,360,374,380,389,391,396,398,401,418,470,471,475,496,512,518,519,528,529,536,549])], [(19, [123,131,133,134,154,158,165,167,183,198,211,237,238,240,251,255,266,272,274,295,296,313,343,345,354,356,361,392,402,429,435,450,469,471,480,497,504,510,532,554,559,1121])], [(40, [112,115,116,130,140,162,179,204,247,251,253,257,260,266,282,287,288,322,333,339,352,359,362,375,389,395,398,401,424,441,442,445,453,457,461,471,473,474,483,503,516,521,547,559])], [(38, [117,118,121,132,133,172,174,189,197,198,200,208,214,239,291,295,300,304,314,325,333,352,389,391,398,400,401,405,406,407,416,426,427,428,445,462,483,498,501,508,512,518,528,554])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_5 : PLift (L10.hardsOK 113 3 (List.take 10 (List.drop 32 HL113)) HV113_5 = true) := ⟨by decide +kernel⟩
def HV113_6 : List (List (ℕ × List ℕ)) := [[(15, [134,152,153,160,164,174,208,215,221,232,238,239,250,252,254,258,261,275,292,295,305,318,338,341,344,352,380,392,398,402,404,432,452,460,464,510,516,531,533,537,553,1121])], [(47, [124,158,159,164,174,178,199,205,218,231,233,238,250,255,274,291,304,313,333,335,340,353,359,373,392,398,404,407,416,425,430,440,443,452,460,512,525,542,1121])], [(63, [119,152,158,165,188,212,219,223,229,233,235,240,260,266,268,283,300,323,325,326,339,345,366,373,386,410,414,415,418,426,432,438,460,480,498,513,521,522,533,535,547,1121])], [(47, [146,151,154,156,163,201,247,252,253,267,292,303,314,321,326,333,392,401,403,426,430,433,471,474,482,496,498,501,510,513,525,529,532,536,541,542,547,553,1121])], [(31, [117,135,151,169,188,199,205,218,248,255,256,260,282,291,300,301,303,304,306,311,317,333,335,352,382,386,394,412,434,435,470,498,512,518,524,525,533,536,542,1121])], [(367, [119,128,133,135,146,152,154,158,163,169,174,176,201,202,205,215,227,230,259,295,300,353,372,373,386,401,417,426,429,430,433,474,496,503,513,528,550,1121])], [(303, [137,146,154,156,160,163,169,218,232,240,246,255,292,296,305,317,323,333,335,357,415,426,427,442,450,454,457,460,473,474,477,518,532,533,537,550,553,559,1121])], [(5, [123,124,146,152,154,158,168,172,173,176,202,211,232,234,239,240,260,267,268,283,288,314,323,328,344,345,357,382,410,433,434,450,457,464,469,490,509,512,525,531,547,1121])], [(96, [118,136,157,200,202,203,224,229,235,244,247,257,266,273,282,291,298,325,341,356,360,361,365,387,416,422,426,427,435,442,454,457,462,474,476,486,493,508,518,529,533,541,558])], [(351, [153,178,218,221,228,238,241,259,268,272,273,292,311,324,342,353,359,361,366,373,403,408,410,414,418,426,432,438,443,471,477,492,521,555,559,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_6 : PLift (L10.hardsOK 113 3 (List.take 10 (List.drop 42 HL113)) HV113_6 = true) := ⟨by decide +kernel⟩
def HV113_7 : List (List (ℕ × List ℕ)) := [[(116, [139,147,155,212,218,239,244,250,253,260,264,266,274,283,293,306,311,317,323,334,339,354,356,359,378,389,401,407,416,450,452,457,466,473,477,492,504,508,524,535,541,553])], [(496, [143,144,145,158,184,219,238,255,256,257,267,304,311,314,339,357,382,389,390,396,406,407,412,421,427,442,462,466,482,486,490,506,507,518,521,522,525,533,536,554,558,559,1121])], [(85, [114,124,159,176,181,194,209,211,218,221,227,228,247,252,259,265,282,293,296,311,326,348,361,373,374,398,408,410,422,429,430,448,469,473,475,492,494,522,536,539,541,542,559])], [(66, [120,124,147,157,193,197,209,217,227,229,237,248,256,260,267,295,317,325,333,353,367,369,374,378,400,409,415,417,422,459,462,476,480,482,493,507,509,510,518,534,535,542,547])], [(175, [120,122,154,158,201,218,241,247,264,268,296,301,311,317,325,326,328,338,345,351,357,402,411,412,418,422,430,438,440,452,457,471,483,486,496,513,524,525,549,550,1121])], [(263, [115,119,135,151,154,163,179,190,201,212,224,230,248,255,257,288,300,335,345,369,394,410,422,443,457,462,477,480,482,493,497,501,503,504,525,528,529,540,544,554,1121])], [(181, [124,164,165,175,179,183,192,194,197,199,216,224,228,238,240,253,267,277,293,342,354,356,396,402,414,417,426,443,444,469,475,486,493,503,509,510,518,525,532,535,542,553,1121])], [(245, [113,115,137,150,151,176,183,185,188,203,226,230,233,238,256,261,277,283,304,311,340,343,352,366,398,401,416,431,469,475,477,490,496,501,507,525,529,532,535,1121])], [(279, [125,138,150,159,176,199,207,208,222,237,252,257,283,296,298,303,304,318,322,325,326,344,356,359,379,404,410,426,431,438,440,442,461,464,473,501,512,518,521,554,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_7 : PLift (L10.hardsOK 113 3 (List.take 9 (List.drop 52 HL113)) HV113_7 = true) := ⟨by decide +kernel⟩
def HV113_8 : List (List (ℕ × List ℕ)) := [[(423, [113,114,123,134,153,158,190,194,201,215,233,240,255,292,298,323,324,325,334,338,367,410,414,416,422,425,438,474,475,489,503,505,507,521,535,558,559,1121]), (430, [124,158,180,196,197,200,204,217,240,250,251,257,259,267,272,281,283,293,296,297,317,318,323,330,345,352,353,359,361,368,407,408,418,428,448,466,508,518,521,539,540,542,547,559,1121])], [(287, [143,165,168,177,181,202,209,212,218,233,237,255,267,282,291,303,304,318,322,323,338,344,354,355,356,382,396,416,435,442,459,469,476,508,537,539,542,544,1121])], [(18, [129,141,142,147,148,153,162,167,186,203,206,213,222,224,230,233,244,255,259,267,273,282,283,292,311,314,333,379,382,400,445,459,469,474,478,480,501,524,531,542,549,558,559])], [(279, [113,120,125,160,178,201,208,221,228,241,248,255,259,260,267,277,291,295,304,345,348,355,367,401,402,405,417,418,427,430,438,496,503,522,532,537,539,553,1121])], [(271, [124,128,153,160,163,173,179,185,188,198,221,233,235,247,258,259,277,296,333,334,359,369,381,386,392,394,402,412,418,430,438,450,475,480,504,521,525,529,537,550,554,559,1121])], [(439, [124,125,137,188,207,216,219,251,260,306,314,323,332,335,343,357,382,393,417,429,430,431,432,464,475,484,492,503,504,507,512,518,529,532,554,1121])], [(407, [123,124,150,159,177,181,194,202,232,241,258,259,276,291,293,296,305,306,328,335,345,354,359,373,393,408,430,442,452,459,466,493,498,502,531,540,559,1121])], [(364, [115,116,132,137,149,174,184,195,217,226,227,228,230,237,238,239,241,245,260,261,262,277,285,288,296,322,361,384,390,409,419,426,429,436,441,454,477,482,487,490,508,511,518,1121]), (366, [127,137,140,145,150,161,170,172,174,192,195,210,223,232,240,242,253,255,258,260,273,274,285,325,326,333,341,344,347,374,378,387,391,392,395,406,482,484,494,496,518,522,525,535,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_8 : PLift (L10.hardsOK 113 3 (List.take 8 (List.drop 61 HL113)) HV113_8 = true) := ⟨by decide +kernel⟩
def HV113_9 : List (List (ℕ × List ℕ)) := [[(258, [121,162,172,174,197,212,213,216,217,221,226,230,232,237,238,239,240,254,257,260,274,277,283,290,322,335,341,349,360,362,381,382,415,424,435,436,457,525,529,532,541,547,550])], [(9, [115,123,125,143,146,171,187,190,195,198,208,227,232,233,251,261,277,301,339,348,352,356,360,366,386,392,403,408,416,430,444,452,457,473,475,482,494,528,529,534,1121])], [(145, [114,126,130,133,138,158,165,168,172,174,227,235,238,240,250,268,305,324,328,335,352,366,374,404,416,425,426,429,431,433,438,442,444,450,475,476,498,507,532,559,1121])], [(17, [114,158,181,194,220,231,232,268,285,292,298,313,322,324,333,336,343,345,393,396,398,407,410,413,415,418,422,431,443,448,459,462,469,498,508,513,521,525,533,535,554,558])], [(96, [130,132,137,158,223,233,235,244,247,250,252,268,274,303,314,322,324,339,344,360,362,389,397,400,407,423,428,429,450,454,459,476,482,496,502,507,508,521,523,525,534,541,542])], [(96, [124,132,144,148,157,167,168,179,181,182,214,223,233,238,248,254,260,274,291,303,314,323,354,357,359,369,374,384,395,400,405,416,420,425,427,454,478,502,508,518,524,525,526,541])], [(10, [120,127,140,144,148,169,174,181,189,196,197,200,202,203,226,227,240,253,257,261,266,301,353,362,379,392,403,409,423,427,428,441,462,478,484,486,518,521,531,535,541,553,559])], [(48, [112,124,137,141,147,158,161,170,172,174,206,210,229,230,237,266,272,277,283,298,351,355,359,361,374,380,381,384,390,396,412,422,423,461,462,472,477,497,525,532,537,540,559])], [(48, [129,140,141,145,149,155,157,161,172,184,204,210,233,241,277,297,303,318,324,338,351,354,357,381,390,398,405,408,418,420,422,426,428,442,450,454,460,497,505,525,528,534,550])], [(48, [127,132,144,162,166,168,170,174,179,189,191,212,218,219,223,256,260,277,291,298,311,313,314,333,341,344,361,382,390,394,395,407,416,420,441,476,485,494,525,531,532,539,541,553])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_9 : PLift (L10.hardsOK 113 3 (List.take 10 (List.drop 69 HL113)) HV113_9 = true) := ⟨by decide +kernel⟩
def HV113_10 : List (List (ℕ × List ℕ)) := [[(158, [121,137,141,151,155,170,182,186,218,227,232,233,252,253,254,258,260,267,305,318,326,359,360,366,367,369,394,395,396,420,424,459,460,469,474,483,497,507,509,510,522,524,537,553,1121]), (191, [113,115,122,130,158,172,174,185,188,239,244,247,255,258,295,297,313,351,360,366,378,382,403,404,414,418,431,432,457,462,497,521,531,535,541,545,1121])], [(158, [112,115,120,143,151,167,168,179,181,189,193,200,202,227,237,241,297,298,301,305,318,325,334,338,340,351,356,359,380,390,395,405,412,423,427,428,438,462,466,477,482,510,516,521,1121])], [(136, [115,140,150,168,191,196,214,224,230,232,233,244,256,267,272,285,291,297,303,304,318,323,327,328,339,348,378,380,382,394,395,396,421,426,429,452,501,503,504,518,524,529,550,558])], [(300, [127,150,155,162,186,188,196,197,204,224,238,250,267,272,273,283,305,322,326,329,356,360,362,369,394,403,405,420,427,428,442,448,461,469,502,508,512,523,524,528,532,541,547,1121]), (428, [120,133,137,141,143,181,191,193,194,217,232,239,240,248,254,258,259,277,283,285,288,291,313,328,389,391,394,418,424,426,427,429,435,441,442,466,467,473,480,483,492,547,554,1121]), (429, [122,125,146,158,169,198,201,202,218,227,238,244,251,253,264,283,292,305,314,323,334,338,344,362,374,396,401,403,415,416,426,431,435,440,450,452,462,466,467,477,480,507,529,1121]), (431, [115,120,134,152,160,172,174,188,217,220,238,256,282,283,288,325,326,338,344,356,392,394,426,436,438,452,469,493,507,509,524,532,554,1121])], [(366, [116,118,119,125,139,144,147,161,167,171,193,194,195,198,213,214,218,228,232,251,258,266,267,301,313,314,334,359,379,381,396,401,413,419,421,480,501,512,521,528,533,541,549,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_10 : PLift (L10.hardsOK 113 3 (List.take 5 (List.drop 79 HL113)) HV113_10 = true) := ⟨by decide +kernel⟩
def HV113_11 : List (List (ℕ × List ℕ)) := [[(369, [115,122,123,128,131,137,138,163,164,168,171,172,174,177,178,183,187,189,220,238,273,291,333,340,354,355,365,367,396,403,407,412,429,436,438,452,459,469,477,490,536,541,1121]), (371, [115,117,130,146,152,153,154,158,172,209,224,273,288,292,300,311,345,352,361,372,382,402,408,416,432,436,443,444,478,480,496,503,512,519,537,558,559,1121])], [(194, [132,136,148,174,179,181,189,193,195,196,197,206,222,226,227,237,241,248,266,296,304,305,311,317,328,338,344,359,370,381,391,399,400,418,421,445,466,483,490,496,519,522,533,541])], [(264, [124,137,163,197,203,206,214,223,227,239,241,253,259,261,274,282,288,292,296,314,339,351,367,379,382,400,415,416,423,425,428,435,466,469,473,484,502,510,529,533,534,539,547,553])], [(431, [128,169,177,192,205,208,211,230,232,237,240,274,282,298,304,311,366,382,393,426,431,434,440,443,454,461,462,464,471,498,509,522,532,554,556,1121])], [(66, [115,129,137,141,142,147,149,151,157,189,193,213,217,224,250,252,256,260,272,274,277,334,341,344,369,378,379,380,384,394,419,422,429,460,461,483,494,501,503,508,519,525,532,542,550])], [(58, [137,139,144,157,174,177,232,239,255,266,273,291,300,305,323,327,328,334,348,349,365,369,378,381,382,385,406,407,421,422,424,430,450,508,512,519,528,533,535,537,550,554,1121])], [(469, [114,117,130,146,158,163,169,199,201,216,224,227,240,251,253,255,256,268,295,333,338,361,364,382,396,403,440,464,480,482,484,486,490,507,516,519,529,533,1121])], [(5, [117,119,141,146,150,160,165,172,181,183,188,192,198,219,228,254,259,267,283,285,296,311,328,351,353,366,378,398,401,402,407,408,417,440,445,482,507,508,510,524,528,532,537,554,1121])], [(251, [134,138,156,158,171,177,198,227,250,256,277,305,306,308,323,324,342,352,360,365,372,382,404,413,422,457,464,473,475,507,508,518,525,531,540,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_11 : PLift (L10.hardsOK 113 3 (List.take 9 (List.drop 84 HL113)) HV113_11 = true) := ⟨by decide +kernel⟩
def HV113_12 : List (List (ℕ × List ℕ)) := [[(138, [129,136,145,167,169,174,184,193,203,210,217,222,223,232,233,250,252,259,261,274,293,295,314,339,341,351,360,369,373,374,379,391,405,448,466,493,494,509,530,536,553,558])], [(96, [124,132,133,140,166,168,172,177,181,182,184,191,223,226,230,233,238,247,250,254,282,285,298,318,351,352,359,379,395,400,405,407,424,426,450,454,460,508,523,536,540,541,549,553])], [(78, [117,144,147,150,168,174,194,196,207,217,226,235,237,238,252,257,260,266,268,279,283,295,297,304,306,310,338,347,361,367,401,406,409,421,424,426,454,459,521,522,536,538,542,1121])], [(320, [112,129,133,136,137,147,157,177,189,193,196,202,203,227,230,235,241,244,253,255,256,257,258,272,288,318,322,349,351,360,370,379,392,396,400,415,440,452,462,471,495,507,510,542])], [(120, [112,117,130,136,149,159,174,184,198,204,214,222,224,227,251,256,274,292,304,326,328,333,334,339,373,379,434,436,442,473,476,480,482,483,502,507,534,536,539,541,549,554,559])], [(438, [120,127,129,136,144,148,150,177,203,213,217,224,233,244,255,272,273,279,288,300,303,304,306,317,322,347,360,375,378,381,382,418,428,469,502,518,521,522,525,533,537,1121])], [(166, [126,144,177,180,184,186,194,197,204,206,214,216,217,234,260,266,291,298,311,318,322,324,347,380,382,400,401,403,420,427,429,447,473,476,477,492,493,498,509,521,550,553,559,1121])], [(38, [127,129,145,172,179,186,197,213,232,237,244,280,293,323,324,326,334,344,347,348,357,382,384,391,397,415,422,423,426,454,464,489,492,496,498,501,508,509,533,540,541,556,558])], [(67, [113,119,124,128,130,135,143,146,152,156,160,163,176,188,209,224,226,229,230,239,247,253,257,273,277,290,295,298,304,336,418,436,444,459,484,498,502,518,531,536,1121])], [(504, [117,147,149,154,157,158,172,196,200,203,212,217,218,224,240,248,258,259,280,313,328,338,344,347,349,351,356,378,390,422,424,425,427,432,441,452,466,471,482,496,509,513,534,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_12 : PLift (L10.hardsOK 113 3 (List.take 10 (List.drop 93 HL113)) HV113_12 = true) := ⟨by decide +kernel⟩
def HV113_13 : List (List (ℕ × List ℕ)) := [[(376, [127,133,137,142,145,149,167,174,191,195,200,203,217,222,235,238,244,247,253,255,264,272,283,322,328,347,378,379,394,397,409,421,422,448,462,466,507,509,536,540,542,1121])], [(248, [136,137,145,149,168,170,180,191,198,224,228,232,235,240,244,245,247,253,256,260,272,274,282,286,301,303,328,357,367,369,370,376,381,389,448,462,478,482,483,516,522,535,541,553,1121])], [(65, [115,159,164,177,178,183,188,207,211,230,237,247,256,283,297,311,322,342,343,356,357,359,366,369,379,382,393,402,408,418,431,434,440,454,471,478,494,495,521,528,533,537,1121])], [(298, [127,129,136,142,143,149,155,157,162,184,216,226,232,240,241,256,266,272,285,288,297,304,326,334,348,351,356,379,401,405,406,412,462,466,477,484,496,499,507,516,518,534,1121])], [(33, [114,128,143,152,154,164,172,173,178,179,204,215,219,220,230,244,257,272,273,296,297,300,306,322,325,342,369,379,392,394,400,402,409,433,434,445,473,486,519,525,531,534,536,539])], [(219, [138,153,163,183,194,212,219,237,241,297,305,306,311,317,320,335,382,403,407,408,414,434,443,444,454,459,464,466,471,474,483,501,528,531,547,558,1121])], [(188, [124,143,144,149,155,161,162,167,170,173,174,181,186,191,227,240,247,259,272,285,311,325,349,382,390,392,416,420,426,434,450,473,478,490,505,507,508,510,516,525,531,533,542,559,1121])], [(113, [115,137,173,187,194,202,218,219,259,260,266,285,292,293,328,342,343,351,357,361,366,373,377,379,398,401,404,406,409,429,432,452,457,461,474,507,513,525,535,547,550,1121])], [(316, [116,128,140,143,161,162,189,194,197,198,200,212,223,224,225,233,238,248,255,257,259,268,272,273,279,334,348,390,398,400,418,421,422,435,436,441,478,483,484,516,517,518,531,532,534,541,545,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_13 : PLift (L10.hardsOK 113 3 (List.take 9 (List.drop 103 HL113)) HV113_13 = true) := ⟨by decide +kernel⟩
def HV113_14 : List (List (ℕ × List ℕ)) := [[(440, [118,126,132,133,142,145,172,174,184,194,198,200,203,213,223,227,252,254,257,297,300,317,326,333,335,338,339,352,390,391,408,414,440,441,462,478,486,498,503,504,532,542,553,1121]), (444, [129,136,140,181,193,197,198,213,223,224,235,240,247,256,258,283,285,293,304,313,351,352,362,367,388,394,395,403,408,420,424,448,450,504,507,509,518,522,529,537,540,549,1121])], [(283, [151,152,181,185,205,207,215,218,220,244,252,256,304,313,324,326,333,335,341,342,352,357,392,408,410,412,429,438,442,443,462,471,484,499,516,540,553,1121]), (411, [122,131,137,141,151,153,158,172,177,181,208,221,226,230,248,267,292,293,301,306,313,335,336,348,351,359,379,386,393,413,440,450,454,460,469,475,507,516,533,535,542,550])], [(131, [120,137,152,163,173,174,188,192,194,221,224,227,229,248,300,303,304,333,334,336,340,341,342,343,353,354,412,415,432,433,440,470,493,504,509,516,518,521,529,553,559,1121])], [(144, [112,116,127,133,148,158,181,191,212,219,226,247,248,256,258,259,260,274,282,297,303,311,317,323,333,339,347,352,374,391,407,429,445,448,450,475,503,518,528,529,559])], [(272, [116,141,144,168,170,172,177,184,191,196,204,210,216,221,250,251,255,259,267,273,297,300,304,313,325,347,349,354,361,362,377,391,397,408,412,415,429,459,471,477,502,513,532,535])], [(18, [118,121,144,147,191,203,210,212,216,222,226,232,272,285,311,317,323,334,338,347,354,356,382,389,407,408,412,425,426,429,441,464,474,475,478,486,496,501,514,516,524,525,533])], [(18, [129,130,145,157,162,168,182,203,204,210,222,223,253,254,268,274,292,293,296,298,317,324,326,334,347,379,400,415,425,429,441,452,476,486,508,519,525,532,540,542,545,550])], [(386, [115,121,136,145,147,181,202,217,222,224,232,240,277,283,288,300,306,334,349,352,359,360,373,390,394,401,408,418,422,427,436,441,442,462,464,471,494,523,535,547,549,554,559])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_14 : PLift (L10.hardsOK 113 3 (List.take 8 (List.drop 112 HL113)) HV113_14 = true) := ⟨by decide +kernel⟩
def HV113_15 : List (List (ℕ × List ℕ)) := [[(136, [117,118,120,142,145,155,181,184,209,218,226,232,239,247,248,273,277,288,292,305,311,318,338,339,349,356,357,380,382,391,398,454,459,460,475,482,502,508,521,522,525,539,549])], [(21, [151,156,158,188,226,230,248,266,292,322,324,325,333,344,352,354,379,382,407,409,415,417,422,432,443,467,476,483,493,498,501,504,508,510,512,518,521,536,542,549,1121])], [(21, [123,134,135,137,138,143,157,163,174,178,224,227,240,252,255,256,298,306,311,313,325,326,335,342,344,351,361,394,398,403,405,414,418,436,448,452,464,469,480,484,501,502,534,1121])], [(21, [125,131,138,150,153,156,160,163,183,215,216,220,224,226,229,230,252,253,256,259,272,303,306,321,323,324,338,351,401,405,408,417,431,432,434,443,469,475,498,512,522,1121])], [(40, [115,130,133,136,139,155,168,172,186,193,194,196,200,206,210,239,253,256,283,293,298,303,304,306,321,322,338,339,344,353,356,373,391,420,423,426,427,436,441,469,492,501,513])], [(104, [121,132,144,149,155,157,172,174,197,216,232,237,240,244,247,261,275,293,296,313,333,341,353,359,360,367,391,392,401,407,416,419,424,435,441,466,471,473,480,494,502,522,524])], [(232, [116,118,136,141,150,172,189,197,198,214,241,248,254,273,314,318,320,323,328,330,334,335,348,351,367,369,373,397,416,421,429,434,441,457,460,461,464,482,518,519,534,540,1121])], [(264, [124,127,148,157,161,168,190,195,196,198,204,213,218,232,268,282,304,314,318,324,328,341,367,400,403,415,418,419,420,421,426,428,436,441,457,469,483,486,501,512,531,550,554,558])], [(129, [130,153,164,165,175,192,209,212,215,221,224,229,235,282,305,311,317,336,352,353,356,357,360,396,404,410,413,414,442,454,462,474,475,480,496,508,512,529,537,555,1121])], [(9, [137,143,153,154,158,159,165,169,179,185,192,212,215,216,224,238,244,252,293,301,324,338,351,374,394,410,413,416,439,444,464,475,478,489,498,508,509,518,539,542,549,1121])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_15 : PLift (L10.hardsOK 113 3 (List.take 10 (List.drop 120 HL113)) HV113_15 = true) := ⟨by decide +kernel⟩
def HV113_16 : List (List (ℕ × List ℕ)) := [[(9, [135,150,151,165,190,192,199,207,209,215,226,235,238,255,282,291,295,301,303,305,334,345,355,360,392,405,415,425,459,471,480,482,484,495,498,502,507,510,532,533,545,1121])], [(65, [115,128,134,146,152,163,168,174,190,201,202,209,220,226,235,254,257,261,273,295,296,298,303,322,334,339,341,360,407,408,410,412,418,469,509,511,525,542,547,549,559,1121])], [(193, [115,135,146,150,171,175,176,179,181,183,190,215,220,237,253,258,272,273,283,285,297,318,325,348,355,379,394,409,414,421,442,444,448,469,475,484,503,508,528,529,536,1121])], [(260, [118,126,144,170,172,180,196,212,218,221,223,226,240,248,254,274,277,285,291,301,311,322,333,338,351,367,379,396,398,403,424,434,449,480,493,497,502,516,519,532,539,554])], [(68, [129,132,137,144,152,155,161,179,186,189,200,203,224,226,232,241,251,254,272,283,296,297,317,348,349,381,384,390,400,401,403,406,418,420,426,473,474,475,486,496,501,509,512,550])], [(5, [113,119,120,152,174,175,181,185,192,218,219,220,221,238,240,257,261,266,288,296,313,342,343,357,360,382,390,403,407,439,445,476,477,493,503,508,516,518,531,535,1121])], [(266, [129,144,149,162,167,180,184,189,194,203,213,216,226,229,238,282,295,297,300,313,314,337,361,378,379,392,400,418,441,448,454,459,471,476,480,498,503,513,516,518,529,539,542])], [(266, [118,127,130,136,137,142,179,191,200,213,218,223,241,250,254,293,300,322,325,339,343,360,362,369,380,389,391,397,406,419,423,435,452,457,461,498,504,509,521,536,537,541,558])], [(266, [118,137,139,141,161,180,184,189,191,198,203,232,235,239,248,253,265,274,311,318,324,344,357,359,361,390,397,401,423,427,428,429,441,452,459,481,492,496,498,501,504,519,550])], [(144, [112,118,133,147,148,150,162,181,203,224,252,253,285,293,296,305,324,325,339,348,370,382,384,390,394,397,400,406,409,412,418,424,435,436,445,469,489,493,521,536,549,553])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_16 : PLift (L10.hardsOK 113 3 (List.take 10 (List.drop 130 HL113)) HV113_16 = true) := ⟨by decide +kernel⟩
def HV113_17 : List (List (ℕ × List ℕ)) := [[(69, [117,133,134,139,143,173,208,212,215,221,229,235,251,254,256,260,273,285,304,317,328,338,339,356,402,429,434,466,469,471,475,476,494,516,518,524,532,533,558,1121])], [(20, [132,139,158,179,180,189,197,210,216,226,239,241,245,293,298,301,322,338,356,369,397,400,405,408,420,429,448,452,464,480,483,484,486,493,504,512,514,533,539,547,553])], [(52, [121,124,133,136,144,170,184,212,228,238,244,247,251,254,295,304,313,318,323,325,338,353,354,356,389,391,394,420,423,441,442,449,466,473,483,498,502,519,522,547])], [(116, [129,140,141,162,181,202,216,221,222,228,256,281,285,291,324,334,335,347,350,357,359,367,373,396,397,398,426,428,435,450,454,483,492,498,504,525,534,535,536,537,542,554])], [(132, [129,145,179,198,210,212,232,253,257,283,297,300,301,306,318,344,354,381,384,389,394,395,398,400,407,427,435,436,448,450,454,460,464,482,486,489,498,516,529,539,542,553])], [(135, [115,122,128,130,150,152,159,176,187,199,201,205,208,227,232,234,240,259,274,285,297,303,338,343,351,407,410,418,429,432,443,454,469,473,476,493,498,508,522,524,535,537,541])], [(320, [112,124,132,141,166,177,221,232,258,273,274,296,300,304,311,321,333,338,348,349,357,367,373,378,379,380,392,403,405,406,419,425,428,441,450,464,474,475,490,494,540,549,559])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm113_17 : PLift (L10.hardsOK 113 3 (List.take 7 (List.drop 140 HL113)) HV113_17 = true) := ⟨by decide +kernel⟩
theorem hardAll113 : L10.From 113 3 HL113 0 := by
  have hp : Nat.Prime 113 := by norm_num
  have h5 : 5 < 113 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 5) hp h5 hm113_0.down <|
    L10.From.cons (a := 5) (m := 6) hp h5 hm113_1.down <|
    L10.From.cons (a := 11) (m := 8) hp h5 hm113_2.down <|
    L10.From.cons (a := 19) (m := 6) hp h5 hm113_3.down <|
    L10.From.cons (a := 25) (m := 7) hp h5 hm113_4.down <|
    L10.From.cons (a := 32) (m := 10) hp h5 hm113_5.down <|
    L10.From.cons (a := 42) (m := 10) hp h5 hm113_6.down <|
    L10.From.cons (a := 52) (m := 9) hp h5 hm113_7.down <|
    L10.From.cons (a := 61) (m := 8) hp h5 hm113_8.down <|
    L10.From.cons (a := 69) (m := 10) hp h5 hm113_9.down <|
    L10.From.cons (a := 79) (m := 5) hp h5 hm113_10.down <|
    L10.From.cons (a := 84) (m := 9) hp h5 hm113_11.down <|
    L10.From.cons (a := 93) (m := 10) hp h5 hm113_12.down <|
    L10.From.cons (a := 103) (m := 9) hp h5 hm113_13.down <|
    L10.From.cons (a := 112) (m := 8) hp h5 hm113_14.down <|
    L10.From.cons (a := 120) (m := 10) hp h5 hm113_15.down <|
    L10.From.cons (a := 130) (m := 10) hp h5 hm113_16.down <|
    L10.From.cons (a := 140) (m := 7) hp h5 hm113_17.down <|
    L10.From.nil (a := 147) (by decide +kernel)
def ds113 : List ℕ := [0, 2, 4, 7, 8, 13, 14, 20, 3, 5, 9, 10, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 1, 6, 11, 18, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_0 : PLift (seg 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_1 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_2 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 4 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_3 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 5 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_4 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 11 15 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_5 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 15 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_6 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 16 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_7 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 21 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_8 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 27 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_9 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 30 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_10 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 39 42 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_11 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 1 42 56 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_12 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 2 0 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_13 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 2 8 14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_14 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 2 14 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_15 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 2 17 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_16 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 2 29 47 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_17 : PLift (slice 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 2 47 56 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch113_18 : PLift (seg 56 618626560263 ((L10.liftH 113 3 HL113)) ds113 3 26 = true) := ⟨by decide +kernel⟩
theorem case113 : PrimeCase 113 :=
  prime_case10 (g := 3) (lift := (L10.liftH 113 3 HL113)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll113) (logSearch_of_spec9 <| search_spec9 (BM := 618626560263) (ds := ds113) [(1, []), (1, [4, 5, 11, 15, 16, 21, 27, 30, 39, 42, 56]), (1, [8, 14, 17, 29, 47, 56]), (26, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch113_0.down, ⟨⟨srch113_1.down, ⟨srch113_2.down, ⟨srch113_3.down, ⟨srch113_4.down, ⟨srch113_5.down, ⟨srch113_6.down, ⟨srch113_7.down, ⟨srch113_8.down, ⟨srch113_9.down, ⟨srch113_10.down, ⟨srch113_11.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch113_12.down, ⟨srch113_13.down, ⟨srch113_14.down, ⟨srch113_15.down, ⟨srch113_16.down, ⟨srch113_17.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩, ⟨srch113_18.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 127 -/

def HL127 : List (List ℕ) := [[0, 1, 2, 9, 10, 18, 24, 27, 52], [0, 1, 2, 9, 10, 18, 24, 36, 52], [0, 1, 2, 9, 10, 24, 27, 34, 52], [0, 1, 2, 26, 27, 33, 37, 38, 52], [0, 2, 4, 22, 25, 28, 36, 38, 60], [0, 2, 13, 14, 25, 34, 37, 40, 44], [0, 2, 13, 18, 24, 29, 31, 42, 52], [0, 2, 13, 23, 34, 36, 47, 52, 58], [0, 2, 20, 23, 26, 34, 36, 58, 61], [0, 2, 24, 27, 29, 31, 49, 52, 55], [0, 3, 7, 22, 28, 34, 40, 50, 60], [0, 8, 11, 14, 17, 39, 50, 51, 62], [0, 11, 12, 20, 23, 26, 29, 51, 62], [0, 11, 12, 23, 24, 32, 35, 38, 41]]
def HV127_0 : List (List (ℕ × List ℕ)) := [[(327, [127,129,132,137,144,148,149,161,169,183,193,210,226,230,235,239,243,252,257,272,273,275,282,283,307,321,328,354,399,415,416,421,427,453,497,515,571,574,588,613,615,1261]), (500, [132,136,150,165,172,175,176,182,213,214,221,256,265,306,307,308,319,325,332,338,339,341,343,354,367,388,390,394,458,462,470,487,511,521,532,540,545,553,571,573,588,593,615,1261]), (501, [129,144,173,184,192,230,235,253,258,261,269,291,292,299,305,318,330,341,368,378,381,409,436,445,471,480,505,506,518,521,532,549,557,573,578,597,1261])], [(327, [143,145,177,184,190,197,207,210,239,243,245,253,259,296,307,308,310,311,315,327,334,341,354,377,394,396,431,458,461,462,469,481,494,497,515,517,533,573,606,613,617,625,629,1261])], [(295, [140,154,157,160,162,168,180,186,196,210,217,224,230,231,240,243,249,256,258,262,269,292,297,299,316,326,331,334,343,346,359,386,406,438,439,457,467,504,518,519,531,532,596,1261])], [(308, [134,139,170,176,200,209,237,258,264,267,288,298,310,341,383,388,394,403,405,425,431,432,448,463,464,471,479,480,499,516,523,525,530,557,563,567,569,583,591,594,597,599,604,615])], [(42, [139,151,156,158,181,182,202,217,229,240,256,267,269,302,305,311,316,329,341,351,361,377,379,380,384,386,391,398,405,432,447,453,462,469,494,517,518,533,540,552,554,560,569,611])], [(383, [141,144,146,168,173,193,199,221,233,245,249,253,262,275,293,306,313,369,388,441,451,457,471,487,500,511,533,538,563,567,597,626,1261])], [(132, [132,153,155,157,174,181,182,188,204,210,236,267,280,291,302,305,311,315,323,328,354,369,383,392,414,430,439,442,445,461,462,470,506,509,529,534,559,577,599,622,628])], [(68, [132,137,163,165,171,174,188,191,214,252,262,267,268,273,280,294,301,305,307,333,355,383,393,398,403,436,446,453,473,477,505,521,524,527,536,552,563,567,583,585,592,613,617,622])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm127_0 : PLift (L10.hardsOK 127 3 (List.take 8 (List.drop 0 HL127)) HV127_0 = true) := ⟨by decide +kernel⟩
def HV127_1 : List (List (ℕ × List ℕ)) := [[(21, [137,162,180,186,203,212,220,233,248,272,298,306,307,315,321,331,340,342,355,382,383,405,415,420,424,437,438,441,445,456,469,473,475,497,516,531,554,557,559,577,592,616,629,1261])], [(336, [128,132,136,167,171,174,176,194,196,212,217,234,242,262,267,280,297,305,325,328,331,336,376,380,383,398,401,402,403,404,430,432,441,457,458,470,491,496,505,515,540,553,574,577,622,626,628])], [(125, [127,137,141,160,169,177,187,212,219,233,249,250,257,260,273,289,305,316,320,335,347,354,373,382,415,420,451,473,491,531,534,551,554,557,566,585,601,612,617,1261]), (381, [137,169,186,190,192,197,221,226,233,302,306,328,358,373,422,428,436,438,448,462,469,471,482,487,505,509,532,541,549,554,560,566,588,608,617,1261])], [(502, [136,152,171,181,194,202,209,210,213,217,219,251,291,297,299,302,305,323,327,341,346,362,370,380,384,389,417,423,436,455,458,459,471,472,489,494,516,530,564,569,571,580,622,1261])], [(475, [132,159,195,219,232,239,247,252,253,257,270,293,296,301,308,362,373,376,393,442,452,453,468,474,478,480,491,525,536,546,566,585,608,616,626,1261])], [(367, [156,187,210,212,219,226,243,249,264,270,273,284,326,359,378,386,418,448,464,491,500,503,519,525,531,534,554,557,559,574,575,598,606,611,613,622,1261])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm127_1 : PLift (L10.hardsOK 127 3 (List.take 6 (List.drop 8 HL127)) HV127_1 = true) := ⟨by decide +kernel⟩
theorem hardAll127 : L10.From 127 3 HL127 0 := by
  have hp : Nat.Prime 127 := by norm_num
  have h5 : 5 < 127 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 8) hp h5 hm127_0.down <|
    L10.From.cons (a := 8) (m := 6) hp h5 hm127_1.down <|
    L10.From.nil (a := 14) (by decide +kernel)
def ds127 : List ℕ := [0, 2, 7, 11, 12, 20, 21, 26, 27, 29, 3, 4, 6, 10, 13, 15, 16, 22, 23, 24, 25, 28, 30, 31, 5, 14, 17, 18, 19, 1, 8, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_0 : PLift (seg 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_1 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_2 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 4 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_3 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 5 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_4 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 8 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_5 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 12 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_6 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 13 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_7 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 21 22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_8 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 22 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_9 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 27 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_10 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 30 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_11 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 36 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_12 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 1 55 63 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_13 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 2 0 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_14 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 2 11 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_15 : PLift (slice 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 2 53 63 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch127_16 : PLift (seg 63 4503608369088039 ((L10.liftH 127 3 HL127)) ds127 3 29 = true) := ⟨by decide +kernel⟩
theorem case127 : PrimeCase 127 :=
  prime_case10 (g := 3) (lift := (L10.liftH 127 3 HL127)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll127) (logSearch_of_spec9 <| search_spec9 (BM := 4503608369088039) (ds := ds127) [(1, []), (1, [4, 5, 8, 12, 13, 21, 22, 27, 30, 36, 55, 63]), (1, [11, 53, 63]), (29, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch127_0.down, ⟨⟨srch127_1.down, ⟨srch127_2.down, ⟨srch127_3.down, ⟨srch127_4.down, ⟨srch127_5.down, ⟨srch127_6.down, ⟨srch127_7.down, ⟨srch127_8.down, ⟨srch127_9.down, ⟨srch127_10.down, ⟨srch127_11.down, ⟨srch127_12.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch127_13.down, ⟨srch127_14.down, ⟨srch127_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch127_16.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 131 -/

def HL131 : List (List ℕ) := [[0, 1, 2, 3, 7, 8, 14, 31, 46], [0, 1, 2, 6, 7, 8, 14, 31, 46], [0, 1, 2, 7, 8, 14, 21, 31, 46], [0, 1, 2, 7, 8, 14, 31, 46, 50], [0, 1, 3, 6, 7, 13, 30, 45, 64], [0, 1, 3, 7, 9, 14, 31, 44, 46], [0, 1, 3, 7, 24, 39, 58, 59, 60], [0, 1, 3, 8, 14, 33, 35, 47, 50], [0, 1, 3, 8, 15, 25, 35, 38, 48], [0, 1, 3, 8, 25, 31, 47, 50, 61], [0, 1, 7, 14, 24, 39, 58, 59, 60], [0, 2, 3, 7, 24, 36, 39, 58, 60], [0, 2, 3, 8, 14, 18, 31, 43, 46], [0, 2, 3, 8, 14, 18, 32, 43, 46], [0, 2, 3, 16, 26, 34, 37, 41, 51], [0, 3, 4, 10, 27, 42, 61, 62, 63], [0, 3, 4, 13, 22, 24, 27, 30, 53], [0, 3, 6, 13, 31, 34, 45, 53, 55], [0, 3, 6, 14, 17, 30, 34, 44, 46], [0, 3, 6, 15, 18, 37, 40, 51, 59], [0, 3, 6, 23, 25, 36, 39, 57, 60], [0, 3, 6, 29, 41, 44, 45, 54, 63], [0, 3, 7, 17, 31, 33, 34, 47, 57], [0, 3, 7, 18, 20, 37, 40, 45, 55], [0, 3, 7, 21, 24, 36, 39, 58, 60], [0, 3, 7, 22, 24, 36, 39, 58, 60], [0, 3, 7, 23, 24, 36, 39, 58, 60], [0, 3, 7, 24, 27, 37, 39, 58, 60], [0, 3, 7, 24, 28, 36, 39, 58, 60], [0, 3, 7, 24, 29, 36, 39, 58, 60], [0, 3, 8, 11, 14, 31, 33, 44, 47], [0, 3, 8, 16, 18, 31, 34, 45, 48], [0, 3, 8, 18, 22, 31, 35, 46, 56], [0, 3, 8, 18, 23, 31, 35, 46, 56], [0, 3, 8, 18, 28, 31, 35, 46, 48], [0, 3, 8, 19, 22, 30, 33, 45, 53], [0, 3, 8, 22, 24, 29, 32, 50, 53], [0, 3, 10, 14, 24, 34, 37, 47, 50], [0, 3, 10, 28, 31, 42, 50, 52, 62], [0, 3, 11, 14, 23, 25, 36, 40, 53], [0, 3, 11, 14, 23, 25, 36, 40, 54], [0, 3, 11, 14, 26, 30, 34, 43, 46], [0, 3, 11, 14, 26, 34, 46, 49, 54], [0, 3, 11, 14, 27, 31, 41, 43, 62], [0, 3, 12, 14, 25, 29, 42, 54, 57], [0, 3, 12, 14, 25, 29, 43, 54, 57], [0, 3, 12, 14, 26, 30, 34, 43, 46], [0, 3, 12, 15, 24, 29, 43, 53, 63], [0, 3, 12, 15, 29, 43, 53, 54, 63], [0, 3, 12, 15, 34, 36, 41, 48, 51], [0, 3, 12, 15, 34, 37, 48, 56, 62], [0, 3, 12, 17, 21, 29, 32, 51, 53], [0, 3, 12, 17, 31, 41, 51, 53, 56], [0, 3, 13, 14, 15, 21, 35, 43, 47], [0, 3, 13, 15, 24, 34, 36, 48, 52], [0, 3, 13, 15, 34, 36, 41, 44, 48], [0, 3, 13, 16, 31, 34, 41, 45, 55], [0, 3, 13, 21, 26, 30, 33, 44, 47], [0, 3, 13, 22, 26, 30, 36, 45, 53], [0, 3, 13, 22, 26, 30, 36, 45, 54], [0, 3, 13, 30, 31, 33, 38, 45, 55], [0, 3, 14, 17, 34, 37, 42, 50, 52], [0, 3, 14, 17, 35, 38, 48, 56, 61], [0, 3, 14, 18, 19, 21, 26, 43, 49], [0, 3, 14, 18, 26, 31, 38, 44, 46], [0, 3, 14, 18, 32, 34, 39, 46, 49], [0, 3, 14, 22, 24, 34, 37, 40, 47], [0, 3, 14, 22, 28, 31, 34, 43, 46], [0, 3, 15, 17, 19, 32, 51, 53, 58], [0, 3, 15, 18, 23, 37, 39, 44, 47], [0, 3, 15, 18, 32, 44, 46, 51, 58], [0, 3, 15, 18, 37, 39, 44, 47, 51], [0, 3, 15, 19, 23, 32, 35, 54, 57], [0, 3, 15, 23, 35, 38, 43, 54, 57], [0, 3, 16, 20, 30, 32, 51, 54, 57], [0, 3, 16, 31, 39, 41, 51, 53, 57], [0, 3, 17, 20, 29, 32, 51, 53, 58], [0, 3, 17, 27, 29, 32, 51, 53, 58], [0, 3, 17, 29, 31, 36, 43, 50, 53], [0, 3, 17, 31, 33, 41, 51, 53, 57], [0, 3, 17, 31, 41, 42, 51, 53, 56], [0, 3, 17, 32, 39, 51, 53, 58, 59], [0, 3, 17, 32, 46, 51, 53, 58, 59], [0, 3, 18, 19, 21, 26, 32, 51, 53], [0, 3, 18, 21, 28, 32, 42, 52, 55], [0, 3, 19, 20, 21, 26, 27, 33, 50], [0, 3, 19, 22, 33, 37, 51, 53, 58], [0, 3, 20, 22, 33, 36, 54, 57, 62], [0, 3, 20, 23, 28, 36, 38, 51, 54], [0, 3, 21, 24, 29, 32, 35, 52, 54], [0, 3, 21, 24, 34, 42, 47, 51, 54], [0, 3, 21, 24, 36, 39, 44, 58, 60], [0, 3, 22, 24, 25, 30, 36, 40, 53], [0, 3, 22, 24, 25, 30, 36, 40, 54], [0, 3, 22, 24, 29, 31, 32, 36, 53], [0, 3, 22, 24, 29, 32, 36, 50, 53], [0, 3, 22, 24, 29, 32, 36, 51, 53], [0, 3, 22, 24, 29, 32, 36, 52, 53], [0, 3, 22, 24, 29, 32, 36, 53, 57], [0, 3, 22, 24, 29, 32, 36, 53, 58], [0, 3, 22, 24, 29, 36, 39, 53, 56], [0, 3, 22, 24, 29, 36, 39, 53, 63], [0, 3, 22, 24, 36, 39, 48, 53, 57], [0, 3, 22, 25, 33, 36, 48, 52, 56], [0, 3, 22, 25, 34, 36, 48, 52, 56], [0, 3, 22, 25, 36, 44, 50, 53, 56], [0, 3, 26, 38, 41, 42, 51, 60, 62]]
def HV131_0 : List (List (ℕ × List ℕ)) := [[(465, [141,144,152,154,162,172,179,188,192,210,212,216,233,236,240,247,264,267,274,287,303,304,319,320,324,331,336,345,347,365,366,368,376,403,428,441,478,483,490,544,563,596,1301])], [(111, [191,198,205,215,223,240,250,266,267,276,316,320,323,336,337,344,345,356,382,399,439,442,445,475,483,490,510,527,531,547,550,559,590,591,616,644,645,1301])], [(55, [133,172,178,216,221,231,234,240,250,251,276,305,324,326,331,335,337,358,364,393,403,429,445,454,456,464,483,490,531,535,536,545,563,597,603,605,610,621,630,649,1301])], [(55, [132,140,145,181,191,202,217,221,234,235,253,272,275,296,335,337,347,348,349,383,389,391,395,438,442,483,490,512,515,516,540,545,553,583,590,610,618,631,637,1301])], [(488, [131,136,138,139,144,155,163,164,183,189,196,206,211,222,232,239,247,254,274,276,279,292,302,305,311,323,331,337,352,357,359,362,365,367,385,410,421,440,461,489,499,540,599,605,607,643,1301])], [(94, [131,165,169,190,198,199,228,234,246,252,263,282,292,318,319,323,331,339,341,352,355,356,378,385,406,411,412,416,441,459,464,486,492,506,515,534,545,553,563,582,591,598,618,624,1301]), (222, [131,132,135,164,166,188,193,198,213,215,257,263,266,267,292,302,305,322,355,370,378,386,391,412,415,422,433,453,454,456,462,467,482,498,500,517,534,535,540,544,545,547,592,596,621,625,630]), (439, [142,162,181,196,205,215,221,228,235,239,250,251,270,284,291,313,318,320,341,357,385,395,400,418,428,449,451,461,464,475,484,506,521,530,537,545,572,587,1301])], [(458, [132,139,155,156,165,196,202,211,227,229,230,236,256,266,282,294,302,306,329,362,385,389,392,430,454,462,480,523,534,535,542,553,560,565,577,590,592,597,608,619,625,643,647,1301])], [(83, [133,144,153,170,174,198,247,250,267,275,281,295,297,303,324,331,336,344,352,364,366,367,369,403,412,426,427,455,472,497,504,506,544,586,593,596,630,636,637,645,1301])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_0 : PLift (L10.hardsOK 131 2 (List.take 8 (List.drop 0 HL131)) HV131_0 = true) := ⟨by decide +kernel⟩
def HV131_1 : List (List (ℕ × List ℕ)) := [[(227, [165,179,191,200,205,210,231,262,263,272,303,330,349,385,393,410,422,445,446,450,456,457,480,486,488,510,516,527,536,537,552,557,593,605,608,616,627,636,645,1301])], [(33, [132,141,146,161,177,179,189,201,212,224,249,250,266,282,295,301,322,326,347,348,352,362,399,428,431,439,441,453,457,484,497,521,531,538,552,559,561,571,600,611,629,1301])], [(454, [142,151,155,204,210,213,221,230,234,238,246,247,248,264,268,287,302,338,341,362,382,392,417,461,465,497,501,518,538,543,545,553,554,556,559,561,563,571,587,588,597,615,642,647,1301])], [(251, [177,191,200,223,227,238,259,267,269,276,297,302,322,327,329,344,348,382,399,428,438,441,476,495,497,513,543,544,583,587,588,592,596,599,606,616,647,1301])], [(497, [139,145,151,165,173,182,188,193,207,213,220,238,249,267,269,270,281,282,287,297,300,311,320,324,342,352,358,365,403,476,484,505,506,531,542,557,559,565,583,588,624,625,630,1301])], [(433, [132,133,139,141,153,174,181,195,210,233,252,266,267,272,274,284,287,288,291,296,297,341,346,349,357,395,405,428,429,433,446,505,506,513,531,577,579,596,630,642,645,1301])], [(33, [144,189,240,263,272,302,315,320,351,352,366,367,379,391,395,429,440,442,447,461,469,472,475,485,495,503,511,513,525,535,545,546,550,552,553,557,571,586,590,594,605,621,643,647])], [(122, [132,139,142,159,164,165,166,175,189,193,202,205,209,219,227,234,252,254,264,270,281,291,295,305,319,324,352,355,357,358,362,365,367,416,423,424,427,448,450,486,537,563,602,610,1301])], [(280, [145,156,170,172,186,188,204,217,222,228,236,274,279,302,304,311,333,335,347,369,383,420,423,432,479,498,507,531,536,537,538,542,552,557,583,587,588,597,598,603,606,615,624])], [(328, [133,138,147,151,156,164,172,202,204,228,234,264,272,275,303,330,333,350,385,392,393,407,433,461,462,465,489,493,519,521,524,530,534,538,573,603,606,608,611,625,637,644,647,649])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_1 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 8 HL131)) HV131_1 = true) := ⟨by decide +kernel⟩
def HV131_2 : List (List (ℕ × List ℕ)) := [[(36, [135,141,155,160,172,187,206,219,220,246,247,268,275,287,304,305,326,329,350,357,369,395,406,424,430,432,464,479,486,514,515,527,543,556,557,565,579,588,591,603,636,639,648])], [(260, [136,137,142,151,160,163,170,172,174,182,187,189,199,202,206,214,215,220,281,292,319,320,329,343,364,366,369,383,391,396,400,422,457,464,474,504,544,546,550,572,583,611,624])], [(140, [141,147,169,174,176,206,217,221,238,267,272,274,281,357,362,366,367,398,410,415,432,439,464,467,482,487,492,495,499,523,524,525,527,540,572,579,588,590,605,608,616,637,649,1301])], [(392, [131,147,153,165,187,190,191,196,198,199,210,230,264,282,297,312,344,345,402,420,423,431,433,436,449,464,465,479,482,487,508,514,529,531,547,561,565,583,596,599,620,630,648])], [(17, [132,136,141,148,180,213,217,239,247,258,264,279,289,301,304,305,336,347,352,369,385,397,400,407,425,428,431,439,445,484,494,511,524,545,552,577,592,593,599,610,637,647,1301])], [(303, [132,156,161,166,177,179,189,196,197,237,247,251,297,302,312,348,359,365,397,405,442,444,469,472,475,502,563,571,582,594,596,597,603,608,611,619,624,635,1301])], [(253, [136,170,171,195,197,203,215,227,264,269,274,287,306,342,344,348,371,391,418,429,431,440,451,475,476,483,486,494,535,544,588,596,600,606,624,1301])], [(245, [161,170,192,199,201,202,225,240,258,272,279,281,297,303,336,349,355,356,385,405,410,422,428,445,452,466,476,494,499,506,521,538,556,557,571,587,605,618,631,1301])], [(245, [132,133,139,162,170,179,200,218,233,266,274,306,311,327,343,344,346,382,391,404,418,433,446,460,475,481,483,499,521,524,527,530,543,571,577,585,590,591,596,636,649,1301])], [(35, [163,175,188,224,240,247,262,281,284,296,302,312,313,320,323,326,329,331,352,356,364,405,415,433,438,447,455,466,484,485,501,505,535,546,565,577,597,600,615,624,629,637,1301])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_2 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 18 HL131)) HV131_2 = true) := ⟨by decide +kernel⟩
def HV131_3 : List (List (ℕ × List ℕ)) := [[(253, [144,171,179,188,201,203,226,234,270,301,311,320,327,336,337,345,346,348,357,359,418,420,429,439,455,468,478,517,534,535,547,556,600,606,621,1301])], [(237, [136,141,153,160,172,174,223,228,234,269,300,311,319,320,342,352,355,357,382,383,425,441,447,451,471,483,485,492,523,524,525,535,539,544,547,577,586,608,1301])], [(49, [140,152,170,173,178,197,202,212,215,224,235,239,252,281,282,294,320,322,329,333,344,352,389,391,399,412,415,422,438,444,449,457,486,512,519,524,545,550,556,616,620,625,629,1301])], [(279, [137,144,165,179,191,195,210,213,235,237,250,266,279,297,319,333,355,367,369,378,385,420,435,442,443,455,475,499,503,504,539,550,555,565,571,586,588,591,618,629,1301])], [(489, [145,162,179,180,212,233,269,275,291,310,312,319,345,349,356,385,407,410,451,457,468,469,472,475,478,484,499,505,509,536,539,540,556,557,593,618,637,645,1301])], [(489, [139,142,153,161,162,166,195,212,218,282,320,324,327,337,345,358,389,391,408,429,457,469,472,473,484,488,489,499,527,531,534,537,553,559,573,602,619,636,649,1301])], [(249, [144,152,153,165,170,173,193,200,237,255,262,274,294,311,331,347,357,358,365,399,405,407,431,464,480,504,531,534,543,544,547,563,579,590,594,637,645,647,1301])], [(132, [133,170,175,198,217,218,227,238,246,248,250,279,295,297,347,348,350,362,382,391,401,410,415,430,450,477,479,506,517,518,524,527,539,547,550,582,583,590,592,605,619,624,625,627,643])], [(431, [153,171,175,177,180,198,226,231,235,247,267,282,292,312,318,324,336,364,365,371,382,391,418,425,449,483,493,502,508,513,523,529,531,572,616,643,1301])], [(260, [131,144,163,176,189,190,192,204,210,214,219,232,234,257,291,300,326,344,347,350,358,364,367,368,416,420,427,454,458,471,499,517,524,527,561,563,569,577,588,591,636,642,649])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_3 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 28 HL131)) HV131_3 = true) := ⟨by decide +kernel⟩
def HV131_4 : List (List (ℕ × List ℕ)) := [[(164, [148,155,188,193,198,221,243,246,280,282,294,296,302,327,335,341,342,350,357,391,395,410,427,436,443,454,464,470,482,514,524,527,538,547,556,596,599,600,629,631,644,645])], [(451, [137,143,144,156,175,179,195,231,236,237,247,251,269,272,297,309,319,320,329,362,391,399,452,460,469,485,504,510,511,516,524,543,546,596,602,606,637,647,1301])], [(195, [137,139,152,216,223,225,239,241,252,267,274,276,301,302,306,312,319,323,324,342,345,352,362,368,390,393,400,405,415,435,445,446,451,485,499,511,526,631,647,648,1301])], [(48, [132,141,188,212,221,230,234,248,263,264,268,275,300,303,312,331,344,345,346,359,364,378,414,421,422,423,467,469,487,518,519,523,524,536,543,545,577,582,583,585,602,603,624,629])], [(272, [133,137,147,153,194,205,232,262,268,312,329,345,362,378,380,389,392,407,411,413,414,420,429,467,470,476,477,497,513,514,555,582,586,597,600,615,618,627,630,645,648])], [(18, [147,156,164,165,170,172,211,214,227,268,279,306,309,313,327,365,369,391,395,398,401,402,407,409,422,448,454,459,461,495,499,514,521,527,537,540,588,590,599,621,624,629,647])], [(496, [137,139,151,155,161,169,187,189,192,205,212,213,214,218,221,227,262,267,269,284,304,335,346,349,350,359,401,410,432,434,435,462,487,492,495,521,524,547,591,600,619,639,1301])], [(432, [136,142,145,147,155,181,192,194,202,220,225,234,238,248,257,263,266,268,294,319,322,326,331,341,352,355,356,382,392,414,459,491,518,519,524,531,537,540,559,606,624,633,1301])], [(48, [145,151,153,160,176,200,217,219,225,248,263,291,292,296,302,304,316,319,326,336,345,365,369,395,407,414,417,433,462,463,470,474,495,506,529,530,556,559,590,608,610,624,645,647])], [(18, [144,145,155,176,190,211,218,221,231,240,270,282,292,304,313,344,357,365,382,395,396,398,414,421,423,427,432,436,437,443,487,490,500,545,555,556,587,588,592,594,596,605,636,642])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_4 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 38 HL131)) HV131_4 = true) := ⟨by decide +kernel⟩
def HV131_5 : List (List (ℕ × List ℕ)) := [[(130, [137,142,151,155,165,175,182,198,204,205,215,221,222,224,248,263,266,270,282,318,320,335,337,352,358,362,366,367,392,401,407,420,422,434,447,448,496,508,531,553,555,563,627])], [(66, [138,145,163,204,213,214,220,221,227,246,266,274,284,301,313,318,329,330,331,337,346,348,352,355,356,389,391,406,414,447,459,464,470,502,513,543,553,556,561,563,582,602,605,619,642])], [(130, [131,139,142,155,172,202,212,220,266,267,269,275,291,302,311,324,330,339,349,350,352,357,364,368,369,386,391,408,414,421,467,501,515,536,553,559,563,565,573,588,596,615,618,625])], [(20, [142,144,163,169,192,193,210,222,248,258,262,282,284,291,294,324,348,364,367,385,391,392,394,415,424,447,458,471,492,501,508,517,538,557,559,571,592,605,610,640,642,643,649])], [(260, [138,147,150,172,182,210,217,240,246,258,281,291,301,306,319,341,343,348,350,351,354,355,366,369,371,402,411,412,416,421,430,432,447,459,463,487,491,495,497,592,600,624,647])], [(27, [191,195,196,200,206,210,239,240,249,262,275,287,314,319,324,336,343,364,389,418,438,444,456,475,478,510,523,524,530,531,550,565,577,593,605,616,624,625,642,648,1301])], [(18, [132,136,147,166,176,188,189,196,198,200,210,218,221,222,230,246,269,275,276,304,313,350,356,398,401,402,411,412,417,429,465,479,487,497,506,534,544,556,565,572,613,618])], [(196, [141,142,160,166,190,192,193,215,228,240,245,248,263,268,274,275,302,326,346,358,362,367,368,389,398,412,428,459,467,490,492,499,508,514,515,518,529,531,537,618,636,642,647,649])], [(72, [139,192,204,215,220,224,234,246,272,282,287,297,318,319,341,342,346,391,398,408,432,433,434,448,463,476,487,491,499,517,527,547,552,555,556,583,591,596,608,618,620,636,642,648])], [(51, [132,163,178,181,205,215,217,227,235,249,266,270,273,282,297,306,344,345,350,356,359,362,364,378,399,400,405,420,439,464,527,542,572,573,597,602,608,615,625,643,1301])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_5 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 48 HL131)) HV131_5 = true) := ⟨by decide +kernel⟩
def HV131_6 : List (List (ℕ × List ℕ)) := [[(463, [141,156,163,170,171,181,188,220,227,234,249,264,274,276,281,282,306,313,327,344,391,403,420,464,485,504,511,517,531,539,547,573,574,611,631,644,1301])], [(207, [139,141,161,162,192,221,233,236,249,250,251,268,297,303,319,330,336,346,368,371,378,379,393,451,455,478,493,495,509,523,525,534,557,573,605,625,631,636,1301])], [(283, [136,141,175,178,182,195,201,202,223,226,236,250,258,259,267,305,311,313,318,346,350,397,399,405,419,420,451,457,481,499,502,506,524,539,556,583,608,620,625,636,1301])], [(376, [131,142,148,190,192,243,258,268,296,327,333,342,356,357,383,392,395,396,397,404,411,415,432,464,467,469,476,479,495,507,513,521,547,557,586,593,600,610,618,621,629,637,648,649,1301])], [(305, [149,166,182,188,197,202,223,224,239,247,250,258,267,269,272,275,302,304,312,318,330,337,341,364,366,397,405,418,453,468,473,475,483,488,504,511,561,582,586,603,1301])], [(264, [137,144,153,182,192,204,209,231,232,240,257,264,274,296,303,311,314,333,335,337,342,364,383,406,439,447,454,457,461,463,492,499,507,527,531,536,544,547,550,596,598,600,647,648])], [(80, [193,217,219,222,268,269,276,292,295,313,318,326,327,330,344,345,347,398,400,401,403,406,410,448,457,462,486,496,535,545,556,557,559,565,579,582,586,590,618,619,625,630,644,647])], [(440, [140,144,155,163,165,189,199,206,211,213,218,220,225,248,267,272,281,291,318,322,335,336,348,352,400,403,413,415,417,420,431,450,463,464,469,513,537,561,582,587,597,603,608,1301])], [(276, [136,156,165,191,193,194,199,200,202,236,247,258,270,275,282,291,318,323,343,348,350,357,368,378,417,454,458,462,490,496,514,521,529,537,542,571,587,596,603,605,608,615,624,644,647])], [(72, [135,141,142,144,153,155,192,204,228,251,257,270,297,299,318,331,367,371,385,408,412,413,414,447,458,463,464,476,486,491,495,527,537,544,557,572,594,600,608,616,618,629,644])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_6 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 58 HL131)) HV131_6 = true) := ⟨by decide +kernel⟩
def HV131_7 : List (List (ℕ × List ℕ)) := [[(20, [142,158,169,196,198,199,209,215,227,263,274,300,323,337,378,391,414,416,429,470,477,479,489,498,501,513,515,525,527,530,538,542,565,573,592,594,605,610,615,616,619,631,647])], [(191, [133,136,151,163,171,183,189,193,221,247,279,300,312,344,357,366,378,393,415,420,428,433,438,440,451,464,466,495,503,550,571,587,608,642,645,1301])], [(201, [133,136,137,143,144,161,177,180,193,197,200,237,238,267,272,296,313,316,333,349,351,378,391,395,398,399,442,475,483,488,494,497,535,536,571,582,590,597,599,621,625,630,643,1301])], [(351, [137,193,195,210,212,218,231,236,253,276,279,296,311,313,318,329,331,344,359,365,368,369,382,395,435,461,464,483,485,508,512,527,557,571,579,590,627,636,1301])], [(12, [132,169,174,181,187,204,218,266,270,274,318,324,331,333,335,352,355,359,371,378,389,410,415,421,430,433,459,469,477,479,482,486,491,496,531,547,550,559,568,592,602,608,616,619])], [(68, [151,164,211,212,213,215,218,232,247,262,264,272,322,344,345,356,406,411,414,429,465,474,479,486,489,524,547,555,559,561,565,568,571,582,611,616,624,630,642,644,647])], [(260, [131,132,135,136,137,138,151,165,189,196,199,200,209,257,267,272,282,301,302,306,326,336,343,346,366,382,398,421,427,461,468,491,508,517,518,545,546,571,603,631,642,647,649])], [(302, [131,135,147,160,163,199,210,211,227,232,235,252,261,292,295,301,320,333,337,367,373,377,378,382,389,413,414,431,443,453,491,499,543,544,545,550,563,577,588,611,616,631,642,1301])], [(264, [131,150,155,156,206,218,230,267,300,301,302,309,331,337,342,346,355,367,371,380,392,395,401,406,408,427,447,454,465,487,509,513,514,553,577,582,592,594,606,615,619,629,631,637,642])], [(264, [131,132,138,142,169,190,193,202,213,217,246,258,270,294,296,302,311,337,346,364,367,371,392,406,410,418,420,427,457,464,479,530,536,547,594,608,610,629,630,631,637,642,643])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_7 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 68 HL131)) HV131_7 = true) := ⟨by decide +kernel⟩
def HV131_8 : List (List (ℕ × List ℕ)) := [[(178, [141,142,150,165,187,188,193,194,200,202,209,212,218,238,284,318,319,326,364,396,410,413,436,437,443,454,465,467,476,489,507,539,540,561,571,582,586,615,618,619,627])], [(470, [133,150,151,227,234,238,262,284,291,295,306,332,335,341,345,352,357,379,394,401,402,413,416,422,424,430,462,464,478,486,495,496,499,501,515,542,547,571,605,606,611,621,648,1301])], [(288, [135,145,161,181,189,212,222,230,232,238,252,257,267,297,320,324,345,347,354,357,365,385,396,407,416,434,443,457,471,477,482,490,492,498,527,536,539,540,550,552,615,620,644])], [(369, [188,197,198,213,220,227,236,253,260,268,269,274,279,318,319,331,349,390,395,405,431,440,446,460,466,468,495,497,503,505,511,530,535,556,557,587,594,609,615,1301]), (456, [138,147,163,165,174,219,220,263,272,281,282,292,306,318,348,355,359,366,385,391,395,396,410,416,424,433,440,454,457,461,463,476,482,545,546,550,572,577,582,593,597,608,648,1301])], [(448, [132,147,160,205,219,234,235,245,258,273,284,296,300,303,311,346,349,359,367,369,382,395,401,406,415,416,417,420,457,461,464,465,482,487,489,517,529,531,536,537,586,590,620,636,643])], [(332, [151,160,181,194,198,221,232,267,274,291,295,296,301,313,316,318,323,326,343,355,362,364,365,392,400,407,421,436,459,461,473,495,535,540,550,553,579,586,593,594,616,618,643,1301])], [(18, [153,160,163,165,166,176,187,190,192,193,212,254,266,269,279,282,291,322,326,342,394,408,421,436,464,476,487,490,491,500,525,534,540,545,559,561,571,572,610,630,641,642])], [(222, [133,144,147,151,176,189,193,198,204,213,215,225,262,264,274,294,296,300,314,322,333,364,368,389,394,401,436,447,470,513,514,534,543,546,571,572,587,600,603,629,636,644,649])], [(227, [143,148,174,200,258,267,282,311,331,333,336,344,346,352,355,374,383,412,425,431,438,439,441,442,449,456,469,481,531,536,539,540,543,555,557,586,587,591,625,1301])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_8 : PLift (L10.hardsOK 131 2 (List.take 9 (List.drop 78 HL131)) HV131_8 = true) := ⟨by decide +kernel⟩
def HV131_9 : List (List (ℕ × List ℕ)) := [[(70, [138,145,172,205,206,211,212,215,222,242,246,247,302,306,312,330,346,364,369,371,382,389,394,401,413,414,417,432,482,525,529,538,553,563,565,594,608,615,637,648,649])], [(94, [142,147,160,161,166,172,188,213,220,232,252,257,263,267,272,287,335,356,366,371,373,378,382,412,416,420,422,427,429,443,470,494,499,559,572,588,618,619,624,629,636,637,645,1301])], [(196, [165,187,196,217,222,257,263,266,270,281,292,297,302,320,329,331,335,343,345,346,363,365,402,409,421,422,457,461,462,482,498,499,525,527,543,544,555,572,593,618,624,625])], [(204, [160,166,175,192,196,200,204,217,234,257,263,272,320,327,335,341,346,366,367,368,369,371,414,422,427,433,434,454,470,471,474,509,524,527,534,542,546,552,565,582,591,615])], [(253, [139,153,198,201,216,236,275,287,291,302,324,341,348,352,362,367,382,391,394,425,426,446,475,480,486,544,545,547,561,586,591,597,600,608,648,1301])], [(455, [133,137,140,141,151,152,174,188,191,217,223,236,237,250,251,253,260,266,275,284,297,303,306,319,320,323,336,337,362,451,452,472,476,484,503,512,539,592,602,1301])], [(199, [139,145,151,161,162,173,177,178,182,188,193,198,216,218,223,234,240,275,276,279,306,310,320,327,330,366,389,419,426,428,449,456,476,493,517,525,530,542,552,619,645,1301])], [(439, [132,156,162,166,172,188,193,216,223,233,235,238,239,250,311,313,315,346,359,385,393,400,428,429,438,446,457,464,475,497,531,535,543,573,583,602,1301])], [(471, [133,140,149,151,174,177,179,197,200,218,233,249,267,281,282,300,311,318,331,389,418,426,444,446,456,464,469,473,476,502,522,540,555,605,625,627,633,649,1301])], [(343, [139,145,151,170,174,181,195,214,223,226,254,267,281,287,320,323,344,346,364,365,383,390,399,419,429,468,480,483,484,493,502,527,531,542,577,597,606,616,636,1301])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_9 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 87 HL131)) HV131_9 = true) := ⟨by decide +kernel⟩
def HV131_10 : List (List (ℕ × List ℕ)) := [[(343, [133,137,166,175,210,214,215,233,240,295,300,324,366,378,428,435,439,480,485,493,499,512,516,521,530,539,542,559,565,594,600,605,606,610,620,621,643,1301])], [(471, [137,173,179,188,216,228,231,233,239,247,250,254,272,279,296,300,302,308,311,322,382,393,399,404,445,455,466,473,488,502,509,510,511,621,643,645,648,1301])], [(215, [141,151,179,198,216,217,221,235,236,253,263,274,297,305,324,350,352,359,371,391,407,415,429,457,466,469,473,474,488,504,506,527,540,543,594,606,608,619,627,630,642,1301])], [(272, [132,136,153,166,179,192,202,205,220,231,236,247,265,269,281,287,294,311,323,345,347,383,408,424,434,467,469,492,495,497,529,531,535,540,542,550,559,563,582,586,591,600,615,616,637])], [(272, [139,175,188,198,206,217,220,221,228,233,258,266,281,300,303,304,323,327,336,343,344,357,365,371,394,409,414,427,429,432,447,529,543,555,579,586,592,616,621,624,631,642])], [(320, [133,175,182,209,212,213,220,227,238,267,272,279,294,300,304,318,326,333,337,347,357,371,383,406,409,417,420,421,430,450,464,470,476,477,506,518,529,558,599,606,608,627,642])], [(192, [132,150,160,165,170,176,187,198,221,230,238,240,262,269,282,284,300,301,303,311,319,348,383,422,431,432,434,462,515,527,535,536,547,559,586,602,610,611,630,639,648,649])], [(192, [153,172,210,211,230,231,250,257,272,295,296,326,329,331,343,347,358,368,371,389,395,407,413,422,434,448,458,487,492,517,519,524,545,559,577,579,588,593,594,599,606,637,642])], [(288, [131,147,150,155,174,193,194,196,206,227,232,318,337,349,351,356,365,366,369,398,416,436,454,461,469,476,477,482,525,539,540,547,555,593,596,615,616,619,624,637,639])], [(196, [131,144,147,156,189,192,202,205,206,221,223,254,263,267,268,272,319,323,326,327,329,342,344,349,368,427,432,465,476,492,501,525,539,544,590,597,610,615,618,627,637,643,649])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm131_10 : PLift (L10.hardsOK 131 2 (List.take 10 (List.drop 97 HL131)) HV131_10 = true) := ⟨by decide +kernel⟩
theorem hardAll131 : L10.From 131 2 HL131 0 := by
  have hp : Nat.Prime 131 := by norm_num
  have h5 : 5 < 131 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 8) hp h5 hm131_0.down <|
    L10.From.cons (a := 8) (m := 10) hp h5 hm131_1.down <|
    L10.From.cons (a := 18) (m := 10) hp h5 hm131_2.down <|
    L10.From.cons (a := 28) (m := 10) hp h5 hm131_3.down <|
    L10.From.cons (a := 38) (m := 10) hp h5 hm131_4.down <|
    L10.From.cons (a := 48) (m := 10) hp h5 hm131_5.down <|
    L10.From.cons (a := 58) (m := 10) hp h5 hm131_6.down <|
    L10.From.cons (a := 68) (m := 10) hp h5 hm131_7.down <|
    L10.From.cons (a := 78) (m := 9) hp h5 hm131_8.down <|
    L10.From.cons (a := 87) (m := 10) hp h5 hm131_9.down <|
    L10.From.cons (a := 97) (m := 10) hp h5 hm131_10.down <|
    L10.From.nil (a := 107) (by decide +kernel)
def ds131 : List ℕ := [0, 3, 14, 24, 30, 31, 4, 8, 12, 13, 15, 19, 20, 21, 22, 23, 25, 26, 29, 32, 2, 5, 10, 11, 16, 17, 18, 27, 28, 6, 7, 9, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_0 : PLift (seg 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_1 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 0 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_2 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 5 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_3 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 6 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_4 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 7 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_5 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 11 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_6 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 12 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_7 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 13 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_8 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 18 22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_9 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 22 35 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_10 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 35 50 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_11 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 50 51 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_12 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 51 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_13 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 1 60 65 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_14 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 2 0 10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_15 : PLift (slice 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 2 10 65 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch131_16 : PLift (seg 65 72268702418224015 ((L10.liftH 131 2 HL131)) ds131 3 30 = true) := ⟨by decide +kernel⟩
theorem case131 : PrimeCase 131 :=
  prime_case10 (g := 2) (lift := (L10.liftH 131 2 HL131)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll131) (logSearch_of_spec9 <| search_spec9 (BM := 72268702418224015) (ds := ds131) [(1, []), (1, [5, 6, 7, 11, 12, 13, 18, 22, 35, 50, 51, 60, 65]), (1, [10, 65]), (30, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch131_0.down, ⟨⟨srch131_1.down, ⟨srch131_2.down, ⟨srch131_3.down, ⟨srch131_4.down, ⟨srch131_5.down, ⟨srch131_6.down, ⟨srch131_7.down, ⟨srch131_8.down, ⟨srch131_9.down, ⟨srch131_10.down, ⟨srch131_11.down, ⟨srch131_12.down, ⟨srch131_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch131_14.down, ⟨srch131_15.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch131_16.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 137 -/

def HL137 : List (List ℕ) := [[0, 1, 2, 7, 10, 11, 20, 30, 42], [0, 2, 4, 9, 13, 20, 22, 42, 54], [0, 2, 4, 16, 19, 30, 32, 37, 41], [0, 2, 7, 11, 18, 20, 40, 52, 66], [0, 2, 7, 11, 38, 40, 42, 54, 57], [0, 2, 10, 30, 32, 48, 58, 59, 65], [0, 2, 14, 17, 28, 30, 35, 39, 66], [0, 2, 18, 28, 29, 35, 38, 40, 48], [0, 2, 22, 34, 48, 50, 52, 57, 61], [0, 10, 22, 38, 48, 49, 55, 58, 61]]
def HV137_0 : List (List (ℕ × List ℕ)) := [[(271, [139,142,147,154,155,169,195,222,223,242,243,259,267,271,272,275,276,278,287,294,326,329,330,339,354,380,384,388,389,393,403,446,465,481,556,557,575,576,585,590,625,636,648,661,1361])], [(473, [141,188,232,235,245,248,262,278,284,312,327,328,329,343,361,392,410,412,414,437,445,451,455,462,466,467,478,487,509,515,517,597,600,622,665,670,1361])], [(253, [158,200,216,232,238,251,259,267,284,301,314,328,333,339,342,345,350,379,383,384,392,400,414,419,464,471,474,481,488,498,543,549,579,597,606,616,662,1361])], [(492, [142,151,166,169,181,196,214,218,227,244,258,272,287,292,302,307,336,353,389,391,413,416,419,429,435,437,441,448,482,489,491,498,515,519,528,536,580,595,619,661,665,667,670,1361])], [(471, [145,165,174,190,224,261,269,277,316,326,344,365,371,372,388,393,410,426,445,450,480,509,517,530,567,595,597,605,627,642,648,651,665,669,674,675,1361])], [(93, [142,154,156,158,160,164,174,217,251,276,286,287,288,297,301,303,313,324,327,332,340,353,389,400,407,408,449,472,473,477,556,595,608,621,635,641,642,643,677,1361])], [(382, [138,146,147,148,161,165,167,175,181,205,215,220,224,225,253,258,265,267,273,276,288,309,341,347,386,391,397,409,433,439,460,473,498,520,528,590,611,638,642,643,658,1361])], [(331, [167,173,183,190,261,266,277,292,335,341,344,351,379,384,437,440,441,446,462,471,502,520,541,543,556,559,560,580,590,598,627,643,655,661,662,665,672,675,1361])], [(414, [143,145,152,156,172,186,219,227,273,277,278,288,308,316,320,335,350,358,389,392,397,403,405,419,428,437,465,468,475,478,491,506,515,520,566,570,574,580,589,622,625,642,668,1361])], [(211, [156,173,176,180,207,223,224,231,233,234,248,287,294,311,327,328,335,337,360,395,397,408,430,434,443,467,475,499,517,542,558,615,626,635,641,644,645,1361])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm137_0 : PLift (L10.hardsOK 137 3 (List.take 10 (List.drop 0 HL137)) HV137_0 = true) := ⟨by decide +kernel⟩
theorem hardAll137 : L10.From 137 3 HL137 0 := by
  have hp : Nat.Prime 137 := by norm_num
  have h5 : 5 < 137 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 10) hp h5 hm137_0.down <|
    L10.From.nil (a := 10) (by decide +kernel)
def ds137 : List ℕ := [0, 2, 22, 26, 27, 30, 32, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 23, 28, 29, 31, 33, 34, 4, 5, 14, 15, 19, 20, 21, 24, 25, 1, 9, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_0 : PLift (seg 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_1 : PLift (slice 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 1 0 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_2 : PLift (slice 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 1 5 14 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_3 : PLift (slice 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 1 14 20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_4 : PLift (slice 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 1 20 28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_5 : PLift (slice 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 1 28 57 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_6 : PLift (slice 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 1 57 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch137_7 : PLift (seg 68 18018797666569351 ((L10.liftH 137 3 HL137)) ds137 2 33 = true) := ⟨by decide +kernel⟩
theorem case137 : PrimeCase 137 :=
  prime_case10 (g := 3) (lift := (L10.liftH 137 3 HL137)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll137) (logSearch_of_spec9 <| search_spec9 (BM := 18018797666569351) (ds := ds137) [(1, []), (1, [5, 14, 20, 28, 57, 68]), (33, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch137_0.down, ⟨⟨srch137_1.down, ⟨srch137_2.down, ⟨srch137_3.down, ⟨srch137_4.down, ⟨srch137_5.down, ⟨srch137_6.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩, ⟨srch137_7.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩)

/-! ### p = 139 -/

def HL139 : List (List ℕ) := [[0, 1, 2, 3, 13, 17, 41, 42, 50], [0, 3, 7, 17, 42, 50, 55, 61, 64], [0, 3, 7, 17, 42, 50, 56, 61, 64], [0, 3, 8, 11, 15, 25, 50, 58, 63], [0, 3, 8, 11, 15, 25, 50, 58, 64]]
def HV139_0 : List (List (ℕ × List ℕ)) := [[(369, [161,167,197,198,200,206,208,211,222,232,235,239,244,247,256,280,283,285,297,326,338,339,357,359,372,374,398,412,476,493,498,505,532,537,539,544,585,596,606,666,682,1381])], [(429, [154,157,161,165,192,205,230,250,279,327,331,354,356,371,378,383,387,391,392,417,434,456,483,486,490,523,524,535,542,549,561,581,621,627,636,670,685,687,1381])], [(429, [157,165,191,195,207,221,222,230,260,261,271,282,298,377,401,408,409,412,414,450,451,459,467,470,482,486,494,503,508,530,557,586,614,629,641,661,671,675,1381])], [(183, [153,154,161,184,195,215,235,247,253,304,373,375,383,392,401,417,427,448,470,473,474,475,483,508,532,535,542,571,578,582,591,605,615,627,654,666,672,685,1381])], [(183, [139,153,154,176,187,190,206,208,220,222,223,240,247,249,250,298,318,320,323,338,346,371,378,389,391,411,483,517,559,564,578,585,597,598,627,658,664,679,1381])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm139_0 : PLift (L10.hardsOK 139 2 (List.take 5 (List.drop 0 HL139)) HV139_0 = true) := ⟨by decide +kernel⟩
theorem hardAll139 : L10.From 139 2 HL139 0 := by
  have hp : Nat.Prime 139 := by norm_num
  have h5 : 5 < 139 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 5) hp h5 hm139_0.down <|
    L10.From.nil (a := 5) (by decide +kernel)
def ds139 : List ℕ := [0, 3, 9, 13, 19, 20, 31, 4, 8, 10, 11, 12, 14, 15, 16, 17, 18, 21, 24, 25, 27, 32, 33, 34, 2, 5, 6, 7, 22, 23, 26, 30, 28, 29, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_0 : PLift (seg 69 18447885366779584655 ((L10.liftH 139 2 HL139)) ds139 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_1 : PLift (slice 69 18447885366779584655 ((L10.liftH 139 2 HL139)) ds139 1 0 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_2 : PLift (slice 69 18447885366779584655 ((L10.liftH 139 2 HL139)) ds139 1 11 47 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_3 : PLift (slice 69 18447885366779584655 ((L10.liftH 139 2 HL139)) ds139 1 47 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch139_4 : PLift (seg 69 18447885366779584655 ((L10.liftH 139 2 HL139)) ds139 2 33 = true) := ⟨by decide +kernel⟩
theorem case139 : PrimeCase 139 :=
  prime_case10 (g := 2) (lift := (L10.liftH 139 2 HL139)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll139) (logSearch_of_spec9 <| search_spec9 (BM := 18447885366779584655) (ds := ds139) [(1, []), (1, [11, 47, 69]), (33, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch139_0.down, ⟨⟨srch139_1.down, ⟨srch139_2.down, ⟨srch139_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch139_4.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩)

/-! ### p = 149 -/

def HL149 : List (List ℕ) := [[0, 1, 2, 3, 13, 14, 26, 30, 68], [0, 1, 2, 3, 13, 15, 26, 30, 68], [0, 1, 3, 12, 13, 25, 29, 67, 73], [0, 1, 3, 13, 14, 26, 30, 44, 68], [0, 1, 3, 13, 15, 26, 30, 44, 68], [0, 3, 10, 14, 30, 35, 40, 53, 68], [0, 3, 11, 12, 24, 28, 33, 66, 72], [0, 3, 18, 26, 28, 37, 45, 55, 69]]
def HV149_0 : List (List (ℕ × List ℕ)) := [[(465, [166,169,181,198,202,203,207,220,233,250,263,267,284,293,294,304,308,309,318,323,330,347,350,352,354,356,368,376,382,391,397,440,480,490,536,543,557,568,589,613,632,733,738,1481])], [(235, [167,219,227,232,233,274,290,315,323,331,350,358,361,367,379,381,410,434,441,444,448,455,470,485,489,490,503,521,579,600,611,633,634,642,664,708,729,736,1481]), (239, [155,160,169,181,182,190,216,230,232,269,276,278,308,323,345,368,375,392,448,451,455,467,469,477,485,489,573,603,639,659,660,688,705,707,713,721,1481])], [(488, [148,151,154,159,190,215,216,222,227,237,246,264,271,280,282,287,302,303,320,331,336,339,345,349,350,368,369,375,379,383,408,413,423,441,451,478,482,530,541,565,583,617,634,639,662,673,705,713,1481])], [(361, [151,155,161,163,187,201,203,205,241,258,260,264,271,276,304,305,317,323,331,333,349,350,356,369,381,386,388,419,420,422,435,441,455,491,503,528,555,608,619,632,671,688,733,1481])], [(119, [162,220,269,271,281,310,365,367,368,369,382,400,440,447,448,459,469,488,496,502,510,521,529,553,563,564,581,601,620,633,657,700,701,702,713,730,1481]), (247, [175,181,190,206,226,232,243,245,258,267,281,289,326,345,372,376,411,422,423,434,452,470,471,489,498,516,600,621,644,652,657,660,680,702,709,723,724,1481])], [(437, [156,170,177,182,187,219,230,267,314,331,349,352,353,365,374,412,418,425,430,438,471,478,502,506,556,557,565,579,627,641,642,644,669,680,693,701,708,716,1481])], [(345, [152,155,187,197,207,216,234,264,289,300,302,331,352,355,375,379,381,391,425,435,476,478,498,501,507,530,535,550,568,601,607,622,644,667,673,678,689,710,722,736,1481])], [(158, [148,150,159,163,166,194,215,218,227,243,249,251,261,265,280,282,291,294,324,352,374,375,407,418,424,446,455,472,509,527,554,571,573,576,607,635,655,713,716,721,724,725,733,739,1481])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm149_0 : PLift (L10.hardsOK 149 2 (List.take 8 (List.drop 0 HL149)) HV149_0 = true) := ⟨by decide +kernel⟩
theorem hardAll149 : L10.From 149 2 HL149 0 := by
  have hp : Nat.Prime 149 := by norm_num
  have h5 : 5 < 149 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 8) hp h5 hm149_0.down <|
    L10.From.nil (a := 8) (by decide +kernel)
def ds149 : List ℕ := [0, 3, 10, 25, 26, 4, 6, 7, 8, 9, 14, 17, 19, 24, 27, 28, 29, 30, 31, 32, 33, 37, 2, 5, 11, 15, 16, 18, 20, 21, 22, 23, 34, 35, 36, 12, 13, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_0 : PLift (seg 74 885452722774961348623 ((L10.liftH 149 2 HL149)) ds149 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_1 : PLift (slice 74 885452722774961348623 ((L10.liftH 149 2 HL149)) ds149 1 0 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_2 : PLift (slice 74 885452722774961348623 ((L10.liftH 149 2 HL149)) ds149 1 17 57 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_3 : PLift (slice 74 885452722774961348623 ((L10.liftH 149 2 HL149)) ds149 1 57 74 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch149_4 : PLift (seg 74 885452722774961348623 ((L10.liftH 149 2 HL149)) ds149 2 36 = true) := ⟨by decide +kernel⟩
theorem case149 : PrimeCase 149 :=
  prime_case10 (g := 2) (lift := (L10.liftH 149 2 HL149)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll149) (logSearch_of_spec9 <| search_spec9 (BM := 885452722774961348623) (ds := ds149) [(1, []), (1, [17, 57, 74]), (36, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch149_0.down, ⟨⟨srch149_1.down, ⟨srch149_2.down, ⟨srch149_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch149_4.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩)

/-! ### p = 151 -/

def HL151 : List (List ℕ) := [[0, 1, 6, 12, 15, 19, 37, 60, 67], [0, 1, 6, 12, 19, 37, 50, 65, 67], [0, 1, 6, 12, 37, 38, 60, 67, 70], [0, 1, 6, 12, 37, 43, 65, 66, 67], [0, 1, 6, 12, 37, 60, 65, 67, 70], [0, 1, 6, 12, 37, 65, 66, 67, 70], [0, 1, 12, 19, 26, 33, 34, 39, 46], [0, 1, 12, 19, 26, 33, 34, 46, 58], [0, 1, 12, 19, 37, 45, 46, 60, 62], [0, 3, 11, 12, 26, 52, 59, 60, 61], [0, 4, 12, 19, 27, 42, 45, 60, 72], [0, 5, 12, 41, 42, 53, 60, 67, 74], [0, 6, 12, 18, 24, 42, 46, 60, 72], [0, 6, 12, 18, 36, 40, 54, 66, 69], [0, 6, 12, 30, 34, 48, 60, 63, 69], [0, 6, 12, 37, 49, 60, 67, 70, 71], [0, 6, 12, 37, 53, 60, 67, 70, 71], [0, 12, 13, 29, 36, 45, 58, 60, 74], [0, 12, 15, 19, 27, 34, 42, 57, 60], [0, 12, 15, 21, 27, 33, 39, 57, 61], [0, 12, 23, 30, 33, 34, 38, 44, 50], [0, 12, 23, 30, 43, 58, 60, 68, 74], [0, 12, 24, 41, 42, 53, 60, 67, 74], [0, 12, 29, 30, 41, 48, 55, 62, 63]]
def HV151_0 : List (List (ℕ × List ℕ)) := [[(342, [156,158,186,196,202,210,220,254,272,275,290,301,335,352,360,400,401,422,441,443,458,459,460,481,520,528,531,537,540,546,559,571,580,615,625,634,668,698,711,726,727,732,734,1501])], [(230, [153,193,205,220,241,250,269,275,278,285,290,297,299,303,312,313,326,342,355,360,366,389,411,422,425,447,461,491,505,512,518,530,548,580,588,590,599,612,615,623,678,711,715,1501]), (422, [153,162,164,166,205,211,231,266,275,283,284,296,306,320,326,342,343,353,380,383,425,440,445,451,457,459,481,487,520,526,552,604,609,614,615,621,630,640,641,661,718,1501]), (486, [156,158,162,164,192,226,231,259,260,265,271,272,278,297,381,383,388,424,428,431,433,434,441,466,471,472,499,502,522,526,532,533,545,570,592,609,616,637,657,678,685,715,717,734,1501])], [(157, [157,161,172,191,194,196,205,223,241,246,250,259,267,275,279,283,296,304,312,326,340,352,358,376,386,395,404,441,446,464,472,473,495,504,540,547,558,640,705,722,725,1501])], [(86, [157,163,165,172,180,184,224,233,256,259,267,274,291,306,309,318,323,329,335,357,360,384,404,420,422,430,438,452,465,500,506,516,555,562,580,581,639,660,695,696,709,715,1501])], [(102, [173,181,184,185,187,188,236,239,271,285,301,304,305,314,353,357,377,384,404,409,438,453,468,487,546,571,573,579,607,609,610,611,626,631,634,658,678,689,690,692,700,705,711,729,749,1501]), (103, [159,162,176,184,214,236,251,273,287,297,303,316,342,345,374,382,401,420,456,464,472,504,508,509,510,512,519,539,542,589,597,614,617,640,642,649,659,682,690,706,747,749,1501]), (157, [171,180,184,203,214,233,251,259,276,287,293,294,295,297,305,311,312,313,319,329,330,335,340,346,349,354,356,380,400,410,434,443,490,504,508,523,539,564,597,640,682,705,715,1501])], [(54, [164,209,246,265,290,295,302,304,317,326,346,363,378,389,412,416,463,470,471,497,505,506,508,520,522,524,534,539,554,565,567,577,580,583,647,650,671,679,680,681,722,727,1501])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm151_0 : PLift (L10.hardsOK 151 6 (List.take 6 (List.drop 0 HL151)) HV151_0 = true) := ⟨by decide +kernel⟩
def HV151_1 : List (List (ℕ × List ℕ)) := [[(130, [154,173,205,237,271,284,312,313,316,336,342,356,365,395,396,400,428,430,458,461,475,476,509,516,526,543,580,586,588,591,602,606,614,623,634,635,645,647,657,665,683,703,709])], [(258, [156,179,186,206,229,240,246,275,282,288,291,306,324,326,330,355,356,378,389,396,404,427,441,443,447,493,505,509,521,528,561,585,588,592,625,653,658,668,679,698,700,717,725,735])], [(96, [164,165,184,205,255,256,259,285,286,292,321,342,362,400,437,444,449,457,468,470,471,489,497,500,508,517,530,536,538,545,551,580,586,602,645,654,672,679,693,706,715,716,731,747])], [(243, [175,195,198,238,253,259,265,288,291,323,330,343,346,354,377,378,382,403,414,416,418,424,428,442,450,471,494,507,522,563,595,601,671,722,729,734,735,745,1501])], [(225, [152,156,176,184,212,231,235,251,252,266,295,302,330,340,343,358,363,365,366,382,386,420,424,437,459,488,495,501,507,509,518,521,552,571,615,645,650,654,723,1501])], [(18, [156,160,189,197,200,205,218,231,239,240,241,250,274,279,284,296,304,305,312,340,374,416,431,464,476,486,505,515,517,534,544,546,587,591,623,625,634,637,640,685,709,721,746,749])], [(74, [174,207,211,233,239,287,290,296,311,318,320,321,336,374,391,404,422,440,465,471,495,508,512,517,529,538,562,578,579,592,615,639,645,657,665,666,667,670,671,672,678,685,731])], [(37, [157,158,161,162,190,196,212,242,293,303,309,313,378,383,400,401,412,420,424,443,450,474,484,496,502,517,520,539,553,563,594,596,608,625,634,635,648,693,722,747,749,1501])], [(274, [163,164,168,175,204,218,226,229,239,266,284,296,304,329,352,355,362,377,380,428,458,464,466,476,491,508,524,527,531,535,542,570,571,583,607,662,663,666,687,706,734,749])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm151_1 : PLift (L10.hardsOK 151 6 (List.take 9 (List.drop 6 HL151)) HV151_1 = true) := ⟨by decide +kernel⟩
def HV151_2 : List (List (ℕ × List ℕ)) := [[(445, [154,163,183,225,239,279,291,296,305,312,355,393,395,431,447,461,474,490,514,521,525,549,558,594,604,606,661,666,683,685,689,694,704,723,729,1501]), (482, [165,196,204,205,211,221,232,248,255,272,288,291,303,309,316,344,382,411,414,428,457,464,485,491,497,503,506,508,536,537,567,568,605,631,641,649,678,695,705,716,717,725,736,745,1501])], [(498, [155,158,164,168,189,191,197,207,224,235,246,260,270,288,290,309,342,349,361,365,425,450,458,466,493,495,509,554,565,578,592,610,614,645,649,667,688,696,705,715,737,746,1501])], [(217, [159,160,176,192,194,235,242,263,267,280,288,291,292,296,302,303,318,335,353,355,360,410,424,441,442,456,478,503,533,571,589,595,596,630,647,678,680,693,725,731,1501])], [(389, [154,156,168,173,175,194,213,238,241,259,267,273,286,294,297,313,318,321,340,352,377,384,400,431,443,447,479,481,515,537,563,615,616,631,635,648,649,690,693,749,1501])], [(296, [180,189,200,204,209,211,231,241,251,256,258,262,264,272,284,292,320,342,345,349,363,406,487,489,491,499,512,516,521,529,530,562,565,577,601,611,625,641,653,661,687,688,729])], [(188, [158,168,189,197,198,220,227,237,262,274,290,291,318,321,333,349,350,353,360,374,377,382,384,393,416,428,445,461,475,487,502,517,534,535,537,551,601,616,618,640,659,668,683,714,718,729,1501]), (375, [159,166,182,196,216,227,249,280,282,290,310,312,313,326,330,338,349,412,442,462,469,496,525,557,579,606,616,647,649,687,693,711,715,727,729,746,1501])], [(462, [154,170,179,189,200,204,227,234,250,284,291,295,310,321,322,353,358,360,362,389,395,396,400,411,418,422,425,447,449,451,486,524,534,536,537,541,545,614,630,641,665,730])], [(20, [153,160,164,180,204,231,233,235,271,278,296,302,321,330,360,366,374,384,447,451,453,455,464,468,475,479,489,495,497,514,567,574,583,614,616,626,640,647,688,715,723,735])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm151_2 : PLift (L10.hardsOK 151 6 (List.take 8 (List.drop 15 HL151)) HV151_2 = true) := ⟨by decide +kernel⟩
def HV151_3 : List (List (ℕ × List ℕ)) := [[(10, [184,190,191,193,198,207,224,235,246,262,301,323,362,390,430,434,446,459,463,464,471,491,495,515,520,546,551,583,612,614,619,630,631,635,637,645,648,679,680,721,722,727,747])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm151_3 : PLift (L10.hardsOK 151 6 (List.take 1 (List.drop 23 HL151)) HV151_3 = true) := ⟨by decide +kernel⟩
theorem hardAll151 : L10.From 151 6 HL151 0 := by
  have hp : Nat.Prime 151 := by norm_num
  have h5 : 5 < 151 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 6) hp h5 hm151_0.down <|
    L10.From.cons (a := 6) (m := 9) hp h5 hm151_1.down <|
    L10.From.cons (a := 15) (m := 8) hp h5 hm151_2.down <|
    L10.From.cons (a := 23) (m := 1) hp h5 hm151_3.down <|
    L10.From.nil (a := 24) (by decide +kernel)
def ds151 : List ℕ := [0, 12, 15, 1, 3, 7, 8, 14, 17, 18, 20, 21, 23, 26, 36, 2, 4, 9, 10, 13, 16, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 19, 24, 6, 11, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_0 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 0 0 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_1 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 0 66 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_2 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_3 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 2 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_4 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 7 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_5 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 13 20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_6 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 20 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_7 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 33 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_8 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 38 42 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_9 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 42 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_10 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 44 61 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_11 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 61 63 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_12 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 63 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_13 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 66 71 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_14 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 71 72 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_15 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 1 72 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_16 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 2 0 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_17 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 2 7 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_18 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 2 11 54 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_19 : PLift (slice 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 2 54 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch151_20 : PLift (seg 75 3732006921549214388291 ((L10.liftH 151 6 HL151)) ds151 3 35 = true) := ⟨by decide +kernel⟩
theorem case151 : PrimeCase 151 :=
  prime_case10 (g := 6) (lift := (L10.liftH 151 6 HL151)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll151) (logSearch_of_spec9 <| search_spec9 (BM := 3732006921549214388291) (ds := ds151) [(1, [66, 75]), (1, [2, 7, 13, 20, 33, 38, 42, 44, 61, 63, 66, 71, 72, 75]), (1, [7, 11, 54, 75]), (35, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch151_0.down, ⟨srch151_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch151_2.down, ⟨srch151_3.down, ⟨srch151_4.down, ⟨srch151_5.down, ⟨srch151_6.down, ⟨srch151_7.down, ⟨srch151_8.down, ⟨srch151_9.down, ⟨srch151_10.down, ⟨srch151_11.down, ⟨srch151_12.down, ⟨srch151_13.down, ⟨srch151_14.down, ⟨srch151_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch151_16.down, ⟨srch151_17.down, ⟨srch151_18.down, ⟨srch151_19.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨srch151_20.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 157 -/

def HL157 : List (List ℕ) := [[0, 1, 4, 8, 18, 48, 63, 67, 69], [0, 1, 4, 8, 25, 33, 52, 63, 69], [0, 1, 4, 8, 33, 48, 63, 67, 69], [0, 1, 4, 8, 37, 40, 46, 48, 69], [0, 2, 8, 11, 12, 37, 39, 44, 57], [0, 6, 8, 29, 38, 39, 42, 46, 75], [0, 8, 27, 38, 44, 53, 54, 57, 61]]
def HV157_0 : List (List (ℕ × List ℕ)) := [[(271, [182,187,195,196,199,201,215,223,233,251,265,268,269,276,284,291,292,309,310,322,325,331,334,335,338,340,341,355,370,390,410,425,435,458,467,485,512,541,558,585,614,625,633,678,741,1561])], [(251, [189,220,223,231,244,246,250,251,260,264,284,307,339,347,353,387,388,403,413,418,434,444,477,498,499,540,561,566,588,597,605,615,626,631,634,691,700,762,768,776,1561])], [(271, [188,189,194,199,201,209,228,244,248,253,264,284,287,290,291,300,311,322,328,339,358,385,386,389,390,397,403,414,422,426,427,433,460,465,519,525,530,544,608,631,654,694,696,729,732,1561])], [(367, [175,196,199,205,209,211,221,223,234,269,282,305,308,311,349,363,378,387,415,429,435,442,456,492,502,504,540,558,582,619,668,669,695,741,743,745,748,1561])], [(378, [168,172,176,178,192,193,195,218,226,232,280,292,297,313,334,341,344,345,356,379,405,406,423,451,516,551,578,588,621,628,630,660,663,670,684,704,707,717,762,764,768,775,779,1561])], [(251, [204,248,252,280,284,289,293,311,314,339,340,366,374,389,398,406,408,427,456,472,486,507,525,577,585,608,647,668,698,704,740,753,775,1561])], [(367, [190,192,204,215,252,260,264,290,293,328,347,378,413,426,433,434,448,449,510,511,513,556,605,614,619,630,655,671,674,691,704,747,753,754,760,1561])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm157_0 : PLift (L10.hardsOK 157 5 (List.take 7 (List.drop 0 HL157)) HV157_0 = true) := ⟨by decide +kernel⟩
theorem hardAll157 : L10.From 157 5 HL157 0 := by
  have hp : Nat.Prime 157 := by norm_num
  have h5 : 5 < 157 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 7) hp h5 hm157_0.down <|
    L10.From.nil (a := 7) (by decide +kernel)
def ds157 : List ℕ := [0, 8, 33, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 23, 27, 29, 32, 36, 38, 39, 1, 2, 3, 5, 16, 20, 21, 22, 24, 25, 30, 31, 34, 35, 37, 26, 28, 4, 19, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_0 : PLift (seg 78 765562678540985434419 ((L10.liftH 157 5 HL157)) ds157 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_1 : PLift (slice 78 765562678540985434419 ((L10.liftH 157 5 HL157)) ds157 1 0 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_2 : PLift (slice 78 765562678540985434419 ((L10.liftH 157 5 HL157)) ds157 1 9 64 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_3 : PLift (slice 78 765562678540985434419 ((L10.liftH 157 5 HL157)) ds157 1 64 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_4 : PLift (seg 78 765562678540985434419 ((L10.liftH 157 5 HL157)) ds157 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch157_5 : PLift (seg 78 765562678540985434419 ((L10.liftH 157 5 HL157)) ds157 3 37 = true) := ⟨by decide +kernel⟩
theorem case157 : PrimeCase 157 :=
  prime_case10 (g := 5) (lift := (L10.liftH 157 5 HL157)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll157) (logSearch_of_spec9 <| search_spec9 (BM := 765562678540985434419) (ds := ds157) [(1, []), (1, [9, 64, 78]), (1, []), (37, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch157_0.down, ⟨⟨srch157_1.down, ⟨srch157_2.down, ⟨srch157_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch157_4.down, ⟨srch157_5.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 163 -/

def HL163 : List (List ℕ) := [[0, 1, 2, 3, 15, 20, 21, 40, 73], [0, 1, 3, 15, 20, 21, 36, 40, 73], [0, 2, 15, 20, 23, 40, 57, 64, 73], [0, 3, 7, 17, 29, 37, 40, 52, 58], [0, 3, 13, 15, 20, 21, 35, 40, 73], [0, 3, 15, 20, 21, 29, 35, 40, 73], [0, 9, 17, 19, 32, 37, 40, 57, 74], [0, 23, 26, 30, 40, 52, 60, 63, 75]]
def HV163_0 : List (List (ℕ × List ℕ)) := [[(433, [163,195,199,214,230,251,252,279,282,285,287,289,292,301,336,353,358,384,391,395,404,431,450,465,467,473,504,512,540,550,555,575,579,590,593,621,637,653,675,756,795,797,1621])], [(409, [170,187,210,214,232,235,238,241,268,269,282,290,292,295,301,334,363,371,381,383,386,416,439,449,450,457,459,462,471,479,492,529,572,590,645,659,675,686,700,756,758,773,795,1621])], [(365, [170,219,230,234,238,241,259,285,301,307,314,323,324,359,364,404,415,451,465,473,477,498,500,506,512,556,567,579,601,637,661,672,688,700,709,713,762,774,782,784,795,799,1621])], [(183, [179,190,208,252,261,265,271,299,306,307,309,312,323,330,338,365,371,389,433,438,457,463,471,487,499,503,507,519,529,554,563,564,700,709,718,728,770,799,1621])], [(316, [175,176,207,217,230,232,254,270,276,295,296,309,312,319,336,366,385,395,447,462,471,496,517,530,539,557,559,560,573,577,608,636,658,670,721,732,754,756,782,795,802,807,1621])], [(284, [164,165,167,190,191,207,219,233,250,286,290,298,324,359,399,409,438,445,467,482,484,520,532,538,540,555,557,565,574,593,607,624,688,699,723,750,759,779,788,794,801,809,1621])], [(438, [176,192,195,209,270,331,374,376,403,407,445,475,479,499,500,514,515,526,529,538,577,582,614,621,624,642,655,678,725,728,741,757,763,765,773,775,783,784,800,804,807,808,1621])], [(366, [175,205,219,220,231,244,247,258,344,349,368,371,372,392,397,410,429,453,463,511,514,530,538,543,554,564,567,578,581,602,613,627,682,687,710,728,764,768,770,782,809,1621])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm163_0 : PLift (L10.hardsOK 163 2 (List.take 8 (List.drop 0 HL163)) HV163_0 = true) := ⟨by decide +kernel⟩
theorem hardAll163 : L10.From 163 2 HL163 0 := by
  have hp : Nat.Prime 163 := by norm_num
  have h5 : 5 < 163 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 8) hp h5 hm163_0.down <|
    L10.From.nil (a := 8) (by decide +kernel)
def ds163 : List ℕ := [0, 40, 3, 6, 8, 9, 10, 17, 21, 24, 25, 26, 28, 37, 39, 4, 5, 7, 13, 14, 15, 16, 22, 23, 27, 29, 30, 32, 33, 35, 36, 38, 2, 11, 12, 18, 31, 34, 19, 20, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_0 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 0 0 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_1 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 0 75 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_2 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 1 0 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_3 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 1 3 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_4 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 1 4 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_5 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 1 17 48 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_6 : PLift (slice 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 1 48 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_7 : PLift (seg 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch163_8 : PLift (seg 81 28334201290889052127263 ((L10.liftH 163 2 HL163)) ds163 3 38 = true) := ⟨by decide +kernel⟩
theorem case163 : PrimeCase 163 :=
  prime_case10 (g := 2) (lift := (L10.liftH 163 2 HL163)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll163) (logSearch_of_spec9 <| search_spec9 (BM := 28334201290889052127263) (ds := ds163) [(1, [75, 81]), (1, [3, 4, 17, 48, 81]), (1, []), (38, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch163_0.down, ⟨srch163_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch163_2.down, ⟨srch163_3.down, ⟨srch163_4.down, ⟨srch163_5.down, ⟨srch163_6.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨srch163_7.down, ⟨srch163_8.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 167 -/

def HL167 : List (List ℕ) := [[0, 1, 11, 12, 22, 35, 51, 77, 80], [0, 1, 11, 22, 35, 37, 40, 51, 52], [0, 1, 11, 22, 35, 37, 40, 51, 80], [0, 1, 11, 22, 35, 40, 48, 51, 80], [0, 3, 9, 18, 21, 22, 34, 39, 56], [0, 5, 22, 49, 52, 58, 67, 70, 71]]
def HV167_0 : List (List (ℕ × List ℕ)) := [[(486, [240,243,245,256,264,272,276,285,299,324,336,342,361,366,380,391,392,393,396,415,440,449,462,480,489,498,510,519,587,592,636,645,648,666,677,680,682,736,737,769,770,775,1661])], [(31, [171,172,176,193,204,209,223,224,242,244,283,287,302,304,305,315,318,323,351,355,378,387,398,425,432,435,443,465,505,524,578,614,639,679,711,729,732,747,758,766,812,815,1661])], [(31, [171,172,175,184,197,235,242,246,258,301,306,309,327,339,342,377,378,386,389,396,403,404,419,425,436,437,451,458,464,472,483,559,588,596,611,627,637,639,695,732,781,807,1661]), (442, [168,174,178,181,187,211,212,221,223,224,225,270,319,344,346,362,371,379,394,403,407,415,434,436,470,487,514,529,542,586,640,666,694,698,747,749,753,760,801,814,815,829,1661]), (443, [170,205,208,215,239,242,304,312,320,336,348,392,394,415,425,430,434,441,463,513,517,537,543,544,546,562,644,665,682,686,689,717,751,768,793,795,807,1661])], [(438, [166,200,205,217,233,251,267,299,316,322,332,333,337,346,389,420,449,460,487,504,523,525,530,542,570,584,587,588,610,620,679,681,699,729,737,747,753,755,763,766,770,778,792,1661])], [(198, [172,179,186,194,195,206,210,211,250,262,266,270,332,346,355,357,371,387,404,442,449,451,455,475,489,498,504,511,582,587,604,607,620,658,694,745,797,802,809,817])], [(51, [177,181,188,193,208,219,223,224,248,249,277,288,291,330,331,332,355,357,378,380,391,415,419,449,459,461,505,543,569,651,652,653,660,679,747,751,760,771,789,795,1661])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm167_0 : PLift (L10.hardsOK 167 5 (List.take 6 (List.drop 0 HL167)) HV167_0 = true) := ⟨by decide +kernel⟩
theorem hardAll167 : L10.From 167 5 HL167 0 := by
  have hp : Nat.Prime 167 := by norm_num
  have h5 : 5 < 167 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 6) hp h5 hm167_0.down <|
    L10.From.nil (a := 6) (by decide +kernel)
def ds167 : List ℕ := [0, 22, 5, 13, 18, 21, 24, 25, 27, 30, 31, 32, 33, 35, 37, 38, 41, 1, 2, 4, 6, 7, 9, 10, 12, 15, 16, 17, 19, 23, 26, 34, 36, 39, 3, 8, 14, 20, 28, 11, 29, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_0 : PLift (seg 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_1 : PLift (slice 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 1 0 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_2 : PLift (slice 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 1 12 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_3 : PLift (slice 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 1 36 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_4 : PLift (slice 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 1 81 83 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_5 : PLift (seg 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch167_6 : PLift (seg 83 1397820481184685404199171 ((L10.liftH 167 5 HL167)) ds167 3 39 = true) := ⟨by decide +kernel⟩
theorem case167 : PrimeCase 167 :=
  prime_case10 (g := 5) (lift := (L10.liftH 167 5 HL167)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll167) (logSearch_of_spec9 <| search_spec9 (BM := 1397820481184685404199171) (ds := ds167) [(1, []), (1, [12, 36, 81, 83]), (1, []), (39, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch167_0.down, ⟨⟨srch167_1.down, ⟨srch167_2.down, ⟨srch167_3.down, ⟨srch167_4.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨srch167_5.down, ⟨srch167_6.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 173 -/

def HL173 : List (List ℕ) := [[0, 4, 7, 13, 27, 32, 37, 43, 48], [0, 19, 32, 34, 41, 59, 62, 65, 71], [0, 20, 32, 33, 35, 41, 59, 61, 71], [0, 32, 33, 34, 35, 41, 59, 60, 71]]
def HV173_0 : List (List (ℕ × List ℕ)) := [[(474, [198,237,242,281,284,297,310,372,377,390,395,404,443,469,488,511,520,528,541,545,561,573,611,640,648,653,665,689,695,697,699,711,736,740,747,760,765,787,813,819,827,831,855,1721])], [(439, [210,239,269,279,316,327,363,382,397,408,419,427,458,460,469,482,487,489,516,534,546,554,556,632,635,649,699,716,717,745,766,803,810,845,849,1721])], [(415, [184,192,210,275,304,318,321,323,347,362,363,382,395,423,425,432,435,442,488,533,540,553,561,563,589,623,627,634,635,660,698,709,712,766,774,781,805,819,856,1721])], [(355, [173,184,188,208,212,214,228,229,270,275,278,286,311,313,316,326,348,370,382,390,391,395,404,418,420,436,451,454,481,492,501,504,515,526,559,583,607,676,726,740,826,1721])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm173_0 : PLift (L10.hardsOK 173 2 (List.take 4 (List.drop 0 HL173)) HV173_0 = true) := ⟨by decide +kernel⟩
theorem hardAll173 : L10.From 173 2 HL173 0 := by
  have hp : Nat.Prime 173 := by norm_num
  have h5 : 5 < 173 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 4) hp h5 hm173_0.down <|
    L10.From.nil (a := 4) (by decide +kernel)
def ds173 : List ℕ := [0, 32, 3, 8, 9, 11, 18, 28, 31, 33, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 20, 21, 24, 30, 34, 35, 37, 38, 39, 40, 41, 2, 17, 19, 22, 23, 25, 29, 36, 42, 43, 26, 27, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_0 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 0 0 45 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_1 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 0 45 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_2 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_3 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 1 4 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_4 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 1 11 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_5 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 1 30 74 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_6 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 1 74 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_7 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 2 0 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_8 : PLift (slice 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 2 53 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_9 : PLift (seg 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 3 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch173_10 : PLift (seg 86 9518537975675039516191 ((L10.liftH 173 2 HL173)) ds173 6 38 = true) := ⟨by decide +kernel⟩
theorem case173 : PrimeCase 173 :=
  prime_case10 (g := 2) (lift := (L10.liftH 173 2 HL173)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll173) (logSearch_of_spec9 <| search_spec9 (BM := 9518537975675039516191) (ds := ds173) [(1, [45, 86]), (1, [4, 11, 30, 74, 86]), (1, [53, 86]), (3, []), (38, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch173_0.down, ⟨srch173_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch173_2.down, ⟨srch173_3.down, ⟨srch173_4.down, ⟨srch173_5.down, ⟨srch173_6.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch173_7.down, ⟨srch173_8.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch173_9.down, ⟨srch173_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩)

/-! ### p = 179 -/

def HL179 : List (List ℕ) := [[0, 1, 2, 3, 19, 20, 38, 49, 82], [0, 4, 28, 35, 38, 50, 55, 60, 84], [0, 5, 29, 34, 38, 62, 69, 72, 84]]
def HV179_0 : List (List (ℕ × List ℕ)) := [[(465, [182,191,199,214,216,225,230,245,248,264,300,311,334,338,343,347,353,362,365,366,368,370,390,391,412,414,427,434,442,450,467,469,473,480,505,524,532,596,675,685,728,740,827,860,1781])], [(429, [211,221,230,234,260,288,302,308,325,347,349,377,380,403,412,424,437,475,491,532,546,555,561,570,615,620,622,700,702,713,791,793,810,825,858,877,878,1781])], [(366, [186,198,220,233,239,275,281,282,286,300,341,381,390,401,403,412,424,445,467,504,509,518,529,534,552,575,594,598,616,626,633,665,687,717,719,724,768,785,796,802,865,868,874,883,1781])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm179_0 : PLift (L10.hardsOK 179 2 (List.take 3 (List.drop 0 HL179)) HV179_0 = true) := ⟨by decide +kernel⟩
theorem hardAll179 : L10.From 179 2 HL179 0 := by
  have hp : Nat.Prime 179 := by norm_num
  have h5 : 5 < 179 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 3) hp h5 hm179_0.down <|
    L10.From.nil (a := 3) (by decide +kernel)
def ds179 : List ℕ := [0, 38, 3, 7, 8, 20, 26, 29, 35, 36, 37, 39, 4, 5, 9, 10, 11, 12, 13, 14, 16, 22, 23, 24, 28, 30, 31, 32, 33, 34, 40, 41, 42, 43, 44, 2, 6, 15, 17, 21, 25, 27, 18, 19, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_0 : PLift (seg 89 14658520712421682871566367 ((L10.liftH 179 2 HL179)) ds179 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_1 : PLift (slice 89 14658520712421682871566367 ((L10.liftH 179 2 HL179)) ds179 1 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_2 : PLift (slice 89 14658520712421682871566367 ((L10.liftH 179 2 HL179)) ds179 1 16 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_3 : PLift (slice 89 14658520712421682871566367 ((L10.liftH 179 2 HL179)) ds179 1 78 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_4 : PLift (seg 89 14658520712421682871566367 ((L10.liftH 179 2 HL179)) ds179 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch179_5 : PLift (seg 89 14658520712421682871566367 ((L10.liftH 179 2 HL179)) ds179 3 42 = true) := ⟨by decide +kernel⟩
theorem case179 : PrimeCase 179 :=
  prime_case10 (g := 2) (lift := (L10.liftH 179 2 HL179)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll179) (logSearch_of_spec9 <| search_spec9 (BM := 14658520712421682871566367) (ds := ds179) [(1, []), (1, [16, 78, 89]), (1, []), (42, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch179_0.down, ⟨⟨srch179_1.down, ⟨srch179_2.down, ⟨srch179_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch179_4.down, ⟨srch179_5.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩)

/-! ### p = 181 -/

def HL181 : List (List ℕ) := [[0, 1, 2, 3, 15, 22, 56, 57, 66], [0, 1, 3, 15, 22, 56, 58, 62, 66], [0, 3, 15, 45, 57, 62, 66, 74, 79]]
def HV181_0 : List (List (ℕ × List ℕ)) := [[(369, [183,191,203,207,214,236,241,259,266,281,284,290,304,307,308,314,321,322,356,370,375,381,407,424,432,433,438,469,474,477,494,503,511,513,565,583,590,612,667,673,702,717,816,830,873,1801])], [(110, [183,185,199,200,239,240,268,274,275,288,319,350,363,385,389,420,426,439,492,504,535,554,617,636,654,656,659,660,667,673,680,711,733,738,743,769,770,807,817,820,862,869,873]), (238, [203,210,217,232,239,243,260,267,375,387,417,419,420,465,469,529,534,555,557,594,604,615,616,619,637,670,673,679,689,718,727,739,740,746,760,766,781,796,804,807,864,886,1801])], [(237, [197,200,213,233,265,286,317,323,333,334,354,362,374,375,397,420,433,445,474,477,497,506,555,565,600,605,609,610,623,685,699,727,741,796,806,822,829,856,883,890,1801])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm181_0 : PLift (L10.hardsOK 181 2 (List.take 3 (List.drop 0 HL181)) HV181_0 = true) := ⟨by decide +kernel⟩
theorem hardAll181 : L10.From 181 2 HL181 0 := by
  have hp : Nat.Prime 181 := by norm_num
  have h5 : 5 < 181 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 3) hp h5 hm181_0.down <|
    L10.From.nil (a := 3) (by decide +kernel)
def ds181 : List ℕ := [0, 3, 13, 14, 15, 22, 41, 45, 4, 5, 6, 10, 11, 12, 17, 21, 23, 24, 25, 26, 29, 30, 31, 33, 37, 38, 40, 42, 43, 44, 2, 7, 8, 9, 16, 18, 19, 20, 27, 32, 36, 39, 28, 34, 35, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_0 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 0 0 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_1 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 0 24 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_2 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 0 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_3 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 6 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_4 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 8 26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_5 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 26 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_6 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 60 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_7 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 66 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_8 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 1 89 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_9 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 2 0 56 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_10 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 2 56 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_11 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 3 0 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_12 : PLift (slice 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 3 68 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch181_13 : PLift (seg 90 38704742170617677686603807 ((L10.liftH 181 2 HL181)) ds181 4 42 = true) := ⟨by decide +kernel⟩
theorem case181 : PrimeCase 181 :=
  prime_case10 (g := 2) (lift := (L10.liftH 181 2 HL181)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll181) (logSearch_of_spec9 <| search_spec9 (BM := 38704742170617677686603807) (ds := ds181) [(1, [24, 90]), (1, [6, 8, 26, 60, 66, 89, 90]), (1, [56, 90]), (1, [68, 90]), (42, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch181_0.down, ⟨srch181_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch181_2.down, ⟨srch181_3.down, ⟨srch181_4.down, ⟨srch181_5.down, ⟨srch181_6.down, ⟨srch181_7.down, ⟨srch181_8.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch181_9.down, ⟨srch181_10.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch181_11.down, ⟨srch181_12.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch181_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩)

/-! ### p = 191 -/

def HL191 : List (List ℕ) := [[0, 5, 12, 19, 40, 61, 63, 69, 84], [0, 5, 12, 19, 40, 61, 69, 84, 90], [0, 9, 12, 19, 40, 49, 61, 69, 84], [0, 12, 19, 40, 56, 61, 63, 69, 84], [0, 19, 33, 40, 56, 61, 63, 66, 69], [0, 19, 39, 40, 56, 61, 63, 69, 84]]
def HV191_0 : List (List (ℕ × List ℕ)) := [[(185, [193,223,232,250,268,269,291,314,315,326,334,358,359,373,384,397,402,408,413,419,420,427,431,452,470,498,515,522,534,537,559,574,600,634,669,695,765,856,864,876,883,894,1901])], [(215, [192,224,229,236,262,281,306,329,354,357,371,395,402,413,427,452,457,458,461,473,490,501,505,532,553,563,566,589,595,655,666,678,684,711,735,761,767,797,838,850,872,892,1901])], [(405, [192,198,201,205,212,213,246,267,293,294,344,358,359,392,398,406,408,427,449,486,494,505,573,604,618,667,674,689,695,724,745,787,813,837,857,876,885,893,896,899,909,916,941,943,947])], [(173, [192,205,213,223,228,232,235,244,262,264,297,299,306,324,329,333,334,339,369,406,420,437,439,453,456,486,487,489,504,515,526,533,539,547,549,587,656,685,719,735,767,789,832,1901])], [(221, [210,238,254,291,294,299,359,386,392,397,408,419,428,446,457,459,469,574,583,586,590,597,603,657,699,722,739,745,764,793,799,802,805,807,813,849,859,865,867,917,934,949])], [(171, [193,205,207,235,254,264,267,269,284,304,328,351,359,407,414,427,490,526,543,547,548,549,553,563,585,590,724,728,749,780,797,804,828,832,838,865,876,905,920,1901])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm191_0 : PLift (L10.hardsOK 191 19 (List.take 6 (List.drop 0 HL191)) HV191_0 = true) := ⟨by decide +kernel⟩
theorem hardAll191 : L10.From 191 19 HL191 0 := by
  have hp : Nat.Prime 191 := by norm_num
  have h5 : 5 < 191 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 6) hp h5 hm191_0.down <|
    L10.From.nil (a := 6) (by decide +kernel)
def ds191 : List ℕ := [0, 19, 32, 37, 40, 42, 1, 3, 6, 9, 12, 16, 18, 22, 26, 29, 30, 33, 35, 38, 43, 45, 47, 2, 4, 5, 7, 8, 11, 13, 14, 15, 17, 20, 24, 25, 27, 28, 31, 34, 36, 39, 41, 46, 10, 21, 23, 44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_0 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 0 0 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_1 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 0 39 95 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_2 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 1 0 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_3 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 1 4 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_4 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 1 17 28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_5 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 1 28 47 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_6 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 1 47 79 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_7 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 1 79 95 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_8 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 2 0 26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_9 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 2 26 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_10 : PLift (slice 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 2 81 95 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_11 : PLift (seg 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch191_12 : PLift (seg 95 20235078324651266650411253771 ((L10.liftH 191 19 HL191)) ds191 4 44 = true) := ⟨by decide +kernel⟩
theorem case191 : PrimeCase 191 :=
  prime_case10 (g := 19) (lift := (L10.liftH 191 19 HL191)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll191) (logSearch_of_spec9 <| search_spec9 (BM := 20235078324651266650411253771) (ds := ds191) [(1, [39, 95]), (1, [4, 17, 28, 47, 79, 95]), (1, [26, 81, 95]), (1, []), (44, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch191_0.down, ⟨srch191_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch191_2.down, ⟨srch191_3.down, ⟨srch191_4.down, ⟨srch191_5.down, ⟨srch191_6.down, ⟨srch191_7.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩, ⟨⟨srch191_8.down, ⟨srch191_9.down, ⟨srch191_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨srch191_11.down, ⟨srch191_12.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩)

/-! ### p = 193 -/

def HL193 : List (List ℕ) := [[0, 1, 6, 8, 22, 23, 34, 72, 84], [0, 1, 6, 8, 22, 34, 68, 72, 84]]
def HV193_0 : List (List (ℕ × List ℕ)) := [[(395, [199,204,206,210,217,228,232,234,236,262,271,272,315,351,353,359,372,388,400,436,457,466,479,518,530,535,574,575,581,601,642,652,658,686,696,697,726,762,793,846,912,959,1921])], [(395, [206,207,208,210,211,214,240,258,263,270,290,300,310,314,324,325,331,352,370,397,404,415,417,430,433,443,447,449,457,463,466,475,479,493,518,533,538,541,545,559,603,635,642,891,1921])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm193_0 : PLift (L10.hardsOK 193 5 (List.take 2 (List.drop 0 HL193)) HV193_0 = true) := ⟨by decide +kernel⟩
theorem hardAll193 : L10.From 193 5 HL193 0 := by
  have hp : Nat.Prime 193 := by norm_num
  have h5 : 5 < 193 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm193_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds193 : List ℕ := [0, 6, 8, 20, 24, 26, 1, 3, 5, 10, 13, 15, 17, 18, 22, 27, 29, 31, 33, 35, 36, 37, 38, 44, 47, 2, 4, 7, 11, 14, 16, 19, 21, 23, 25, 28, 30, 32, 39, 40, 41, 42, 43, 45, 48, 9, 12, 46, 34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_0 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 0 0 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_1 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 0 43 96 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_2 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 1 0 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_3 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 1 7 23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_4 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 1 23 41 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_5 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 1 41 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_6 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 1 69 96 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_7 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 2 0 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_8 : PLift (slice 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 2 39 96 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_9 : PLift (seg 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_10 : PLift (seg 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 4 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch193_11 : PLift (seg 96 212775961839224063359190339 ((L10.liftH 193 5 HL193)) ds193 13 36 = true) := ⟨by decide +kernel⟩
theorem case193 : PrimeCase 193 :=
  prime_case10 (g := 5) (lift := (L10.liftH 193 5 HL193)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll193) (logSearch_of_spec9 <| search_spec9 (BM := 212775961839224063359190339) (ds := ds193) [(1, [43, 96]), (1, [7, 23, 41, 69, 96]), (1, [39, 96]), (1, []), (9, []), (36, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch193_0.down, ⟨srch193_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch193_2.down, ⟨srch193_3.down, ⟨srch193_4.down, ⟨srch193_5.down, ⟨srch193_6.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch193_7.down, ⟨srch193_8.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch193_9.down, ⟨srch193_10.down, ⟨srch193_11.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩)

/-! ### p = 197 -/

def HL197 : List (List ℕ) := [[0, 1, 2, 3, 48, 68, 83, 84, 89], [0, 1, 3, 48, 68, 75, 83, 84, 89], [0, 3, 25, 29, 48, 54, 56, 84, 89]]
def HV197_0 : List (List (ℕ × List ℕ)) := [[(369, [211,212,213,214,224,253,258,268,279,291,292,300,311,320,322,354,364,375,381,414,417,420,424,427,429,431,436,440,462,505,506,513,521,526,536,562,595,739,781,814,826,843,947,1961])], [(345, [222,234,241,275,282,296,322,326,338,343,364,396,407,414,423,426,445,465,477,495,498,512,513,526,539,549,562,563,570,624,652,668,729,792,826,828,843,904,913,916,941,947,952,1961])], [(349, [200,231,245,251,273,296,311,335,347,396,405,411,414,460,478,494,555,573,576,577,621,634,661,737,739,745,759,778,792,794,840,843,858,890,914,929,941,951,1961])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm197_0 : PLift (L10.hardsOK 197 2 (List.take 3 (List.drop 0 HL197)) HV197_0 = true) := ⟨by decide +kernel⟩
theorem hardAll197 : L10.From 197 2 HL197 0 := by
  have hp : Nat.Prime 197 := by norm_num
  have h5 : 5 < 197 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 3) hp h5 hm197_0.down <|
    L10.From.nil (a := 3) (by decide +kernel)
def ds197 : List ℕ := [0, 3, 30, 35, 47, 48, 4, 6, 7, 8, 9, 10, 11, 14, 18, 19, 22, 23, 26, 31, 32, 36, 37, 38, 39, 41, 42, 43, 46, 2, 5, 12, 17, 20, 21, 24, 25, 27, 28, 29, 33, 34, 40, 44, 45, 49, 13, 15, 16, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_0 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 0 0 85 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_1 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 0 85 98 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_2 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 1 0 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_3 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 1 8 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_4 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 1 60 88 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_5 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 1 88 98 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_6 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 2 0 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_7 : PLift (slice 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 2 70 98 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_8 : PLift (seg 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch197_9 : PLift (seg 98 1924629682114881691523743775 ((L10.liftH 197 2 HL197)) ds197 4 46 = true) := ⟨by decide +kernel⟩
theorem case197 : PrimeCase 197 :=
  prime_case10 (g := 2) (lift := (L10.liftH 197 2 HL197)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll197) (logSearch_of_spec9 <| search_spec9 (BM := 1924629682114881691523743775) (ds := ds197) [(1, [85, 98]), (1, [8, 60, 88, 98]), (1, [70, 98]), (1, []), (46, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch197_0.down, ⟨srch197_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch197_2.down, ⟨srch197_3.down, ⟨srch197_4.down, ⟨srch197_5.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch197_6.down, ⟨srch197_7.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch197_8.down, ⟨srch197_9.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩)

/-! ### p = 199 -/

def HL199 : List (List ℕ) := [[0, 1, 2, 7, 8, 14, 21, 39, 43]]
def HV199_0 : List (List (ℕ × List ℕ)) := [[(391, [200,206,214,217,220,224,233,283,284,286,301,303,306,316,330,332,353,380,390,392,406,409,412,419,432,440,452,455,467,487,507,508,519,558,572,589,597,675,763,808,827,833,851,1981])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm199_0 : PLift (L10.hardsOK 199 3 (List.take 1 (List.drop 0 HL199)) HV199_0 = true) := ⟨by decide +kernel⟩
theorem hardAll199 : L10.From 199 3 HL199 0 := by
  have hp : Nat.Prime 199 := by norm_num
  have h5 : 5 < 199 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm199_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds199 : List ℕ := [0, 2, 20, 21, 29, 36, 42, 43, 3, 4, 5, 8, 10, 11, 17, 23, 24, 25, 28, 30, 32, 37, 38, 39, 44, 45, 46, 47, 48, 9, 12, 13, 14, 16, 18, 19, 22, 26, 27, 31, 33, 34, 35, 40, 41, 49, 15, 1, 6, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_0 : PLift (seg 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_1 : PLift (slice 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 1 0 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_2 : PLift (slice 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 1 12 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_3 : PLift (slice 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 1 43 99 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_4 : PLift (slice 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 2 0 40 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_5 : PLift (slice 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 2 40 99 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_6 : PLift (seg 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch199_7 : PLift (seg 99 1237949484055581525507359623 ((L10.liftH 199 3 HL199)) ds199 4 46 = true) := ⟨by decide +kernel⟩
theorem case199 : PrimeCase 199 :=
  prime_case10 (g := 3) (lift := (L10.liftH 199 3 HL199)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll199) (logSearch_of_spec9 <| search_spec9 (BM := 1237949484055581525507359623) (ds := ds199) [(1, []), (1, [12, 43, 99]), (1, [40, 99]), (1, []), (46, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨srch199_0.down, ⟨⟨srch199_1.down, ⟨srch199_2.down, ⟨srch199_3.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch199_4.down, ⟨srch199_5.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch199_6.down, ⟨srch199_7.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩)

/-! ### p = 211 -/

def HL211 : List (List ℕ) := [[0, 1, 2, 3, 27, 34, 43, 44, 86], [0, 3, 25, 27, 34, 39, 44, 49, 57]]
def HV211_0 : List (List (ℕ × List ℕ)) := [[(369, [216,234,246,248,249,265,267,268,275,279,289,291,295,301,305,308,310,313,327,346,351,393,410,426,444,458,467,482,485,486,488,496,511,520,530,543,545,559,562,577,586,766,1037,2101])], [(441, [244,279,295,306,327,338,358,360,361,388,394,411,427,440,471,485,504,514,533,543,599,621,633,663,692,712,715,730,745,803,820,829,890,964,966,1007,2101])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm211_0 : PLift (L10.hardsOK 211 2 (List.take 2 (List.drop 0 HL211)) HV211_0 = true) := ⟨by decide +kernel⟩
theorem hardAll211 : L10.From 211 2 HL211 0 := by
  have hp : Nat.Prime 211 := by norm_num
  have h5 : 5 < 211 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm211_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds211 : List ℕ := [0, 3, 19, 9, 11, 12, 13, 18, 23, 24, 33, 34, 36, 40, 44, 51, 4, 5, 6, 7, 8, 14, 15, 16, 17, 20, 21, 22, 25, 26, 27, 29, 30, 31, 32, 35, 37, 39, 46, 47, 49, 50, 52, 2, 10, 28, 38, 41, 45, 48, 42, 43, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_0 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 0 0 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_1 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 0 30 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_2 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 0 78 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_3 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 0 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_4 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 6 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_5 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 8 32 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_6 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 32 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_7 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 38 47 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_8 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 47 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_9 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 53 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_10 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 1 90 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_11 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 2 0 42 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_12 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 2 42 58 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_13 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 2 58 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_14 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 3 0 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_15 : PLift (slice 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 3 60 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_16 : PLift (seg 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_17 : PLift (seg 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 5 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch211_18 : PLift (seg 105 20039306682395906058903093279 ((L10.liftH 211 2 HL211)) ds211 9 44 = true) := ⟨by decide +kernel⟩
theorem case211 : PrimeCase 211 :=
  prime_case10 (g := 2) (lift := (L10.liftH 211 2 HL211)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll211) (logSearch_of_spec9 <| search_spec9 (BM := 20039306682395906058903093279) (ds := ds211) [(1, [30, 78, 105]), (1, [6, 8, 32, 38, 47, 53, 90, 105]), (1, [42, 58, 105]), (1, [60, 105]), (1, []), (4, []), (44, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch211_0.down, ⟨srch211_1.down, ⟨srch211_2.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch211_3.down, ⟨srch211_4.down, ⟨srch211_5.down, ⟨srch211_6.down, ⟨srch211_7.down, ⟨srch211_8.down, ⟨srch211_9.down, ⟨srch211_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch211_11.down, ⟨srch211_12.down, ⟨srch211_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch211_14.down, ⟨srch211_15.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch211_16.down, ⟨srch211_17.down, ⟨srch211_18.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 223 -/

def HL223 : List (List ℕ) := [[0, 1, 2, 12, 27, 70, 89, 99, 107], [0, 1, 2, 27, 69, 70, 89, 96, 99]]
def HV223_0 : List (List (ℕ × List ℕ)) := [[(242, [237,249,250,278,283,313,322,337,375,390,391,421,422,454,530,531,532,558,573,584,645,690,705,707,711,741,761,793,846,884,900,903,927,930,955,956,970,972,986,1016,1029,1096,1104,2221])], [(327, [235,237,238,240,249,251,254,257,265,287,317,325,343,351,356,370,381,389,391,417,444,447,453,454,495,497,504,505,508,510,512,550,565,572,578,586,599,614,683,722,729,840,903,993,1010,2221])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm223_0 : PLift (L10.hardsOK 223 3 (List.take 2 (List.drop 0 HL223)) HV223_0 = true) := ⟨by decide +kernel⟩
theorem hardAll223 : L10.From 223 3 HL223 0 := by
  have hp : Nat.Prime 223 := by norm_num
  have h5 : 5 < 223 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm223_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds223 : List ℕ := [0, 2, 15, 12, 13, 16, 19, 30, 40, 41, 44, 50, 3, 5, 6, 7, 8, 9, 10, 14, 17, 18, 20, 21, 22, 23, 24, 25, 32, 33, 34, 36, 37, 39, 45, 47, 48, 49, 51, 52, 53, 54, 55, 11, 26, 27, 28, 29, 31, 35, 38, 46, 4, 1, 43, 42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_0 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 0 0 37 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_1 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 0 37 91 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_2 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 0 91 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_3 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 0 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_4 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 5 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_5 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 30 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_6 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 36 57 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_7 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 57 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_8 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 68 92 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_9 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 92 110 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_10 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 1 110 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_11 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 2 0 22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_12 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 2 22 71 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_13 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 2 71 106 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_14 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 2 106 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_15 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 3 0 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_16 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 3 70 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_17 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 4 0 100 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_18 : PLift (slice 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 4 100 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_19 : PLift (seg 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch223_20 : PLift (seg 111 164241837806300332175898315849767 ((L10.liftH 223 3 HL223)) ds223 7 49 = true) := ⟨by decide +kernel⟩
theorem case223 : PrimeCase 223 :=
  prime_case10 (g := 3) (lift := (L10.liftH 223 3 HL223)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll223) (logSearch_of_spec9 <| search_spec9 (BM := 164241837806300332175898315849767) (ds := ds223) [(1, [37, 91, 111]), (1, [5, 30, 36, 57, 68, 92, 110, 111]), (1, [22, 71, 106, 111]), (1, [70, 111]), (1, [100, 111]), (2, []), (49, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch223_0.down, ⟨srch223_1.down, ⟨srch223_2.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch223_3.down, ⟨srch223_4.down, ⟨srch223_5.down, ⟨srch223_6.down, ⟨srch223_7.down, ⟨srch223_8.down, ⟨srch223_9.down, ⟨srch223_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch223_11.down, ⟨srch223_12.down, ⟨srch223_13.down, ⟨srch223_14.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch223_15.down, ⟨srch223_16.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch223_17.down, ⟨srch223_18.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch223_19.down, ⟨srch223_20.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 227 -/

def HL227 : List (List ℕ) := [[0, 1, 2, 3, 11, 41, 46, 47, 92]]
def HV227_0 : List (List (ℕ × List ℕ)) := [[(369, [258,280,286,301,312,315,320,326,327,348,356,369,383,394,415,418,419,422,443,458,471,472,477,478,503,519,535,537,549,560,573,599,629,631,651,663,696,816,817,822,829,850,895,909,1060,2261])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm227_0 : PLift (L10.hardsOK 227 2 (List.take 1 (List.drop 0 HL227)) HV227_0 = true) := ⟨by decide +kernel⟩
theorem hardAll227 : L10.From 227 2 HL227 0 := by
  have hp : Nat.Prime 227 := by norm_num
  have h5 : 5 < 227 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm227_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds227 : List ℕ := [0, 3, 21, 5, 7, 8, 14, 20, 22, 23, 31, 40, 41, 43, 47, 4, 6, 9, 10, 11, 12, 13, 15, 16, 19, 24, 25, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 48, 49, 50, 51, 53, 54, 55, 56, 2, 17, 18, 26, 27, 29, 44, 52, 28, 45, 46, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_0 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 0 0 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_1 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 0 43 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_2 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 1 0 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_3 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 1 7 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_4 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 1 16 45 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_5 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 1 45 61 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_6 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 1 61 103 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_7 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 1 103 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_8 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 2 0 34 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_9 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 2 34 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_10 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 2 70 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_11 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 3 0 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_12 : PLift (slice 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 3 81 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_13 : PLift (seg 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_14 : PLift (seg 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 5 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch227_15 : PLift (seg 113 648835323129793882105296467999 ((L10.liftH 227 2 HL227)) ds227 8 49 = true) := ⟨by decide +kernel⟩
theorem case227 : PrimeCase 227 :=
  prime_case10 (g := 2) (lift := (L10.liftH 227 2 HL227)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll227) (logSearch_of_spec9 <| search_spec9 (BM := 648835323129793882105296467999) (ds := ds227) [(1, [43, 113]), (1, [7, 16, 45, 61, 103, 113]), (1, [34, 70, 113]), (1, [81, 113]), (1, []), (3, []), (49, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch227_0.down, ⟨srch227_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch227_2.down, ⟨srch227_3.down, ⟨srch227_4.down, ⟨srch227_5.down, ⟨srch227_6.down, ⟨srch227_7.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩, ⟨⟨srch227_8.down, ⟨srch227_9.down, ⟨srch227_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch227_11.down, ⟨srch227_12.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch227_13.down, ⟨srch227_14.down, ⟨srch227_15.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 229 -/

def HL229 : List (List ℕ) := [[0, 11, 31, 35, 44, 51, 52, 72, 93]]
def HV229_0 : List (List (ℕ × List ℕ)) := [[(62, [270,287,290,298,305,316,321,335,338,341,342,344,359,360,363,370,388,412,417,443,446,457,465,490,504,507,523,529,531,542,563,565,566,584,605,632,637,650,663,669,708,778,858,999,1080,2281])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm229_0 : PLift (L10.hardsOK 229 6 (List.take 1 (List.drop 0 HL229)) HV229_0 = true) := ⟨by decide +kernel⟩
theorem hardAll229 : L10.From 229 6 HL229 0 := by
  have hp : Nat.Prime 229 := by norm_num
  have h5 : 5 < 229 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm229_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds229 : List ℕ := [0, 31, 40, 51, 1, 2, 7, 10, 13, 17, 19, 28, 35, 49, 53, 54, 4, 5, 6, 8, 11, 12, 14, 15, 16, 22, 24, 25, 26, 29, 30, 32, 33, 34, 36, 37, 38, 39, 43, 44, 46, 47, 50, 55, 56, 57, 3, 9, 18, 23, 27, 42, 45, 52, 48, 20, 41, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_0 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 0 0 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_1 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 0 70 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_2 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 1 0 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_3 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 1 6 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_4 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 1 27 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_5 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 1 70 96 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_6 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 1 96 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_7 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 2 0 51 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_8 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 2 51 107 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_9 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 2 107 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_10 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 3 0 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_11 : PLift (slice 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 3 89 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_12 : PLift (seg 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_13 : PLift (seg 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 5 11 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch229_14 : PLift (seg 114 162640736768352878247757236682795 ((L10.liftH 229 6 HL229)) ds229 16 42 = true) := ⟨by decide +kernel⟩
theorem case229 : PrimeCase 229 :=
  prime_case10 (g := 6) (lift := (L10.liftH 229 6 HL229)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll229) (logSearch_of_spec9 <| search_spec9 (BM := 162640736768352878247757236682795) (ds := ds229) [(1, [70, 114]), (1, [6, 27, 70, 96, 114]), (1, [51, 107, 114]), (1, [89, 114]), (1, []), (11, []), (42, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch229_0.down, ⟨srch229_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch229_2.down, ⟨srch229_3.down, ⟨srch229_4.down, ⟨srch229_5.down, ⟨srch229_6.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩, ⟨⟨srch229_7.down, ⟨srch229_8.down, ⟨srch229_9.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch229_10.down, ⟨srch229_11.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch229_12.down, ⟨srch229_13.down, ⟨srch229_14.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 233 -/

def HL233 : List (List ℕ) := [[0, 1, 2, 28, 49, 72, 73, 100, 106]]
def HV233_0 : List (List (ℕ × List ℕ)) := [[(279, [234,267,268,278,291,314,321,346,354,360,369,378,412,415,423,427,434,452,464,467,476,480,485,515,521,523,540,543,551,559,573,593,599,604,610,611,618,644,675,677,703,771,820,834,887,942,2321])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm233_0 : PLift (L10.hardsOK 233 3 (List.take 1 (List.drop 0 HL233)) HV233_0 = true) := ⟨by decide +kernel⟩
theorem hardAll233 : L10.From 233 3 HL233 0 := by
  have hp : Nat.Prime 233 := by norm_num
  have h5 : 5 < 233 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 1) hp h5 hm233_0.down <|
    L10.From.nil (a := 1) (by decide +kernel)
def ds233 : List ℕ := [0, 2, 16, 10, 11, 17, 20, 34, 43, 52, 3, 7, 8, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 31, 38, 39, 42, 46, 47, 48, 49, 51, 55, 56, 57, 58, 4, 5, 6, 12, 27, 28, 29, 30, 32, 33, 36, 37, 40, 41, 50, 53, 54, 9, 35, 1, 45, 44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_0 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 0 0 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_1 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 0 38 82 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_2 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 0 82 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_3 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 0 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_4 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 5 23 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_5 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 23 40 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_6 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 40 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_7 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 53 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_8 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 75 80 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_9 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 80 109 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_10 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 1 109 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_11 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 2 0 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_12 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 2 30 52 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_13 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 2 52 79 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_14 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 2 79 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_15 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 3 0 57 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_16 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 3 57 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_17 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 4 0 85 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_18 : PLift (slice 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 4 85 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_19 : PLift (seg 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch233_20 : PLift (seg 116 5447094631782730355729506803646503 ((L10.liftH 233 3 HL233)) ds233 6 53 = true) := ⟨by decide +kernel⟩
theorem case233 : PrimeCase 233 :=
  prime_case10 (g := 3) (lift := (L10.liftH 233 3 HL233)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll233) (logSearch_of_spec9 <| search_spec9 (BM := 5447094631782730355729506803646503) (ds := ds233) [(1, [38, 82, 116]), (1, [5, 23, 40, 53, 75, 80, 109, 116]), (1, [30, 52, 79, 116]), (1, [57, 116]), (1, [85, 116]), (1, []), (53, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch233_0.down, ⟨srch233_1.down, ⟨srch233_2.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch233_3.down, ⟨srch233_4.down, ⟨srch233_5.down, ⟨srch233_6.down, ⟨srch233_7.down, ⟨srch233_8.down, ⟨srch233_9.down, ⟨srch233_10.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨srch233_11.down, ⟨srch233_12.down, ⟨srch233_13.down, ⟨srch233_14.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch233_15.down, ⟨srch233_16.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch233_17.down, ⟨srch233_18.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch233_19.down, ⟨srch233_20.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩)

/-! ### p = 239 -/

def HL239 : List (List ℕ) := [[0, 1, 13, 19, 21, 29, 66, 74, 79], [0, 1, 19, 21, 29, 40, 66, 74, 79]]
def HV239_0 : List (List (ℕ × List ℕ)) := [[(171, [240,245,246,249,253,281,288,291,318,320,330,346,355,362,382,384,398,415,449,457,460,463,477,481,493,498,513,522,536,547,554,558,595,601,607,612,632,657,673,700,940,1095,1115,1173,2381])], [(151, [266,280,291,339,348,373,381,404,414,415,436,458,460,506,515,519,522,524,528,532,563,577,589,592,598,639,650,655,660,662,676,687,689,691,697,892,950,969,1094,1173,2381])]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hm239_0 : PLift (L10.hardsOK 239 7 (List.take 2 (List.drop 0 HL239)) HV239_0 = true) := ⟨by decide +kernel⟩
theorem hardAll239 : L10.From 239 7 HL239 0 := by
  have hp : Nat.Prime 239 := by norm_num
  have h5 : 5 < 239 := by norm_num
  exact
    L10.From.cons (a := 0) (m := 2) hp h5 hm239_0.down <|
    L10.From.nil (a := 2) (by decide +kernel)
def ds239 : List ℕ := [0, 29, 40, 1, 2, 5, 14, 21, 33, 36, 37, 46, 54, 6, 9, 10, 12, 15, 16, 17, 18, 19, 22, 24, 25, 26, 28, 30, 34, 35, 38, 39, 41, 42, 47, 48, 51, 52, 55, 59, 3, 7, 11, 13, 20, 23, 27, 31, 32, 43, 44, 49, 50, 56, 57, 58, 4, 8, 45, 53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_0 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 0 0 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_1 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 0 68 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_2 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 1 0 20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_3 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 1 20 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_4 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 1 44 76 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_5 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 1 76 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_6 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 2 0 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_7 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 2 24 73 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_8 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 2 73 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_9 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 3 0 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_10 : PLift (slice 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 3 78 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_11 : PLift (seg 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_12 : PLift (seg 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def srch239_13 : PLift (seg 119 49711692245041587522370019347 ((L10.liftH 239 7 HL239)) ds239 7 53 = true) := ⟨by decide +kernel⟩
theorem case239 : PrimeCase 239 :=
  prime_case10 (g := 7) (lift := (L10.liftH 239 7 HL239)) (by norm_num) (by norm_num) (by decide +kernel) (L10.liftH_spec3 (by norm_num) (by norm_num) hardAll239) (logSearch_of_spec9 <| search_spec9 (BM := 49711692245041587522370019347) (ds := ds239) [(1, [68, 119]), (1, [20, 44, 76, 119]), (1, [24, 73, 119]), (1, [78, 119]), (1, []), (2, []), (53, [])] (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨⟨srch239_0.down, ⟨srch239_1.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨⟨srch239_2.down, ⟨srch239_3.down, ⟨srch239_4.down, ⟨srch239_5.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩, ⟨⟨srch239_6.down, ⟨srch239_7.down, ⟨srch239_8.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩, ⟨⟨srch239_9.down, ⟨srch239_10.down, Nat.le_of_ble_eq_true rfl⟩⟩, ⟨srch239_11.down, ⟨srch239_12.down, ⟨srch239_13.down, Nat.le_of_ble_eq_true rfl⟩⟩⟩⟩⟩⟩⟩)

end LR10

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LR10.case89
  · exact LR10.case97
  · exact LR10.case109
  · exact LR10.case113
  · exact LR10.case127
  · exact LR10.case131
  · exact LR10.case137
  · exact LR10.case139
  · exact LR10.case149
  · exact LR10.case151
  · exact LR10.case157
  · exact LR10.case163
  · exact LR10.case167
  · exact LR10.case173
  · exact LR10.case179
  · exact LR10.case181
  · exact LR10.case191
  · exact LR10.case193
  · exact LR10.case197
  · exact LR10.case199
  · exact LR10.case211
  · exact LR10.case223
  · exact LR10.case227
  · exact LR10.case229
  · exact LR10.case233
  · exact LR10.case239
