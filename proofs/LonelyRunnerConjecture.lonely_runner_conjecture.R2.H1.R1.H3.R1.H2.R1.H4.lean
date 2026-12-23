import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.List.GetD

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1.H4: hypothesis H4 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1
-- Credit: @Pampasgras
-- Source: the packed counting bounds and the ratio symmetry follow proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean by @huurou
-- Source: the mod 9p sieve is due to M. Rosenfeld (arXiv:2512.01912) and T. Trakulthongchai (arXiv:2511.22427)

/-!
# Nine lonely runners: the sieve mod `9 p` at one prime

For a prime `p` and speeds `y 0, ..., y 7` prime to `p`, find `s` with every `s * y i % (9 p)` in `[p, 8 p]`.

1. *Glue.* The claim for a list of speeds does not depend on their order, on their signs mod `p`, or on scaling mod `p`
   (`Lifts.perm`, `signs`, `Lifts.scale`). With a primitive root `g` a list becomes eight logarithms `i < p / 2`.
2. *Search (engine A).* Times `s = 9 t` only see the residues mod `p`. `node` enumerates the lists of logarithms for which no
   such time works, up to translation. All kill counts of a node are the lanes of one product of packed words (`kill_bit`).
3. *Lift (engine B).* Such a list is passed to `B.liftOK`. One packed word has a lane for every vector of digits mod `3`,
   holding the good times `s = 3 m`; the few empty lanes are tested again with digits mod `9` and times prime to `3`.

All finite checks run in the kernel (`decide +kernel`), one definition per part of the search.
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

end LR9

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H2_R1.H4 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LR9.case151
  · exact LR9.case157
  · exact LR9.case163
  · exact LR9.case167
  · exact LR9.case173
  · exact LR9.case179
  · exact LR9.case181
  · exact LR9.case191
  · exact LR9.case193
  · exact LR9.case197
  · exact LR9.case199
