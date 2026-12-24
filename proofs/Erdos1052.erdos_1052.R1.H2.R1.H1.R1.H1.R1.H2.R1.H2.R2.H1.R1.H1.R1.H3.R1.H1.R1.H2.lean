import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1

-- Credit: @maxkrut

/-!
The frontier checker is adapted from AlfredMelson's PR 65066, which builds on
aroth01's frontier method in PR 42246 and the prime graph of PR 1834.
The three initial support profiles and saturated ternary budget follow the
earlier desk computations by defvs and drdedge. For this branch the even
exponent is divisible by 2^20, so an unused binary prime must be 1 modulo 2^21.
The certificate below checks one of the profiles in the reduction from PR #79909.
-/

namespace OMA.Thirteen773Frontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The cap on successor factors of three, the base primes that can still divide a successor,
and a finite test refuting impossible states. -/
class Cfg where
  cap : ℕ
  keep : ℕ → Bool
  reject : List ℕ → ℕ → Bool

def uniformCfg : Cfg where
  cap := 13
  keep := fun q => q != 398581
  reject := fun X S => S % (3^13) == 0 &&
    !(X.any fun q => q % 3 == 2 && q % 2097152 == 1 && X.all (fun x => (x+1)%q != 0))

variable [F : Cfg]

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => F.keep c && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if F.keep y && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- Seven fixed factors of three leave at most six further factors when the total cap is thirteen. -/
def scanCap (S : ℕ) : ℕ :=
  if F.cap = 13 ∧ S % 2187 = 0 then 6 else F.cap

theorem le_scanCap {S j : ℕ} (h : ¬ 3^(F.cap+1) ∣ 3^j*S) : j ≤ scanCap S := by
  by_cases ht : F.cap = 13 ∧ S % 2187 = 0
  · rw [scanCap, if_pos ht]
    have hcap := ht.1
    have hpaid : (3 : ℕ)^7 ∣ S := Nat.dvd_of_mod_eq_zero ht.2
    by_contra hj
    have ha : (3 : ℕ)^7 ∣ 3^j := pow_dvd_pow 3 (by omega)
    rw [hcap] at h
    have hd : (3 : ℕ)^7 * 3^7 ∣ 3^j*S := Nat.mul_dvd_mul ha hpaid
    rw [show (3 : ℕ)^(13+1) = 3^7 * 3^7 by decide] at h
    exact h hd
  · rw [scanCap, if_neg ht]
    by_contra hj
    exact h ((pow_dvd_pow 3 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))).trans (dvd_mul_right _ _))

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range (scanCap S + 1)).filter (fun j => (3 ^ j * S) % 3 ^ (F.cap + 1) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 1594323 * Pi) (1594324 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (M S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (3^(k+1)*S) % M == 0 then remaining M S k else k+1

theorem le_remaining {M S j k : ℕ} (hj : j ≤ k) (h : ¬ M ∣ 3^j*S) :
    j ≤ remaining M S k := by
  induction k with
  | zero => simpa [remaining] using hj
  | succ k ih =>
    unfold remaining
    split
    next hval =>
      have ne : j ≠ k + 1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hval))
      exact ih (by omega)
    next => exact hj

def ledgerLeftA (S : ℕ) : ℕ := remaining (3^(F.cap+1)) S (scanCap S)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  keep : ∀ c p : ℕ, p ∈ P → c ∣ p + 1 → F.keep c = true
  seed : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → F.reject X (succProd X) = false
  led : ¬ 3 ^ (F.cap + 1) ∣ ∏ p ∈ P, (p + 1)
  hm : 512 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : F.keep c = true)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => F.keep c && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (F.keep c && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ (F.cap + 1) ∣ 3 ^ a * s) : 3 ^ (F.cap + 1) ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (C.keep c p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (le_scanCap hled)), ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1594323 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 1594324 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 1594323 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 512 + 1) * 1594324 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 1594323 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (C.keep _ q hqP (hg q).1)
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    exact le_remaining (le_scanCap hledB) hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 512 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
theorem uniform_reject_false {X : List ℕ}
    (h : 3^13 ∣ succProd X →
      ∃ q ∈ X, q % 3 = 2 ∧ q % 2097152 = 1 ∧ ∀ x ∈ X, ¬q ∣ x+1) :
    uniformCfg.reject X (succProd X) = false := by
  change ((succProd X % (3^13) == 0) && !(X.any fun q =>
    q % 3 == 2 && q % 2097152 == 1 && X.all (fun x => (x+1)%q != 0))) = false
  by_cases hd : 3^13 ∣ succProd X
  · obtain ⟨q,hq,h3,h256,hc⟩ := h hd
    have ha : (X.any fun r => r % 3 == 2 && r % 2097152 == 1 && X.all (fun x => (x+1)%r != 0)) = true := by
      refine List.any_eq_true.mpr ⟨q,hq,?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
      exact ⟨⟨h3,h256⟩, fun x hx hx0 => hc x hx (Nat.dvd_of_mod_eq_zero hx0)⟩
    simp [ha]
  · have hz : succProd X % (3^13) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    rw [show (succProd X % (3^13) == 0) = false from beq_eq_false_iff_ne.mpr hz]
    rfl

end OMA.Thirteen773Frontier

/-! A saturated ternary ledger forces an unused binary prime. -/
namespace Thirteen773Seed

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3 three_dvd_two_pow_add_one)

set_option maxHeartbeats 2000000 in
theorem forced {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : Odd m ∨ 2^20 ∣ m)
    (hfull : 3^13 ∣ ∏p∈P,(p+1)) :
    ∃ q∈P, q%3=2 ∧ q%2097152=1 ∧ ∀ p∈P, ¬q∣p+1 := by
  have no3 : ¬3∣2^(m+1)*(∏p∈P,p) := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with ht|ht
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow ht)
    · obtain ⟨p,hp,ht⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
      exact h3P ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp ht ▸ hp)
  have ev : m%2=0 := by
    by_contra odd
    have ht := three_dvd_two_pow_add_one (m:=m) (by omega)
    have hbad : 3^13*3 ∣ 3^13*(2^(m+1)*(∏p∈P,p)) := by
      rw [show 3^13*(2^(m+1)*(∏p∈P,p))=2^(m+1)*3^13*(∏p∈P,p) by ring, ←E]
      rw [show (2^m+1)*(1+3^13)*(∏p∈P,(p+1))= (1+3^13)*((∏p∈P,(p+1))*(2^m+1)) by ring]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hfull ht) _
    exact no3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) hbad)
  obtain ⟨_,sin,_,sout,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=13) (by norm_num)) E
  have hi : 2^20 ∣ m := by
    rcases hshape with hodd | hdiv
    · have hOdd := Nat.odd_iff.mp hodd
      omega
    · exact hdiv
  have mm : (2^m+1)%3=2 := by
    have eq : m=2*(m/2) := by omega
    rw [eq,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hb,hmod⟩ := exists_prime_mod3 _ mm
  have hq2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hb)
  have hn3 : q∉({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t,ht⟩ := hi
  have zz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr hb
  push_cast at zz
  have hz : ((2:ZMod q)^t)^(2^20) = -1 := by
    rw [← pow_mul, Nat.mul_comm t (2^20), ← ht]
    exact eq_neg_of_add_eq_zero_left zz
  have dv : 2097152∣q-1 := @dyadic_order q 20 _ _ hq2 hz
  have hCongruence : Nat.ModEq 2097152 1 q :=
    (Nat.modEq_iff_dvd' (Nat.le_of_lt hq.one_lt)).mpr dv
  have hResidue : q % 2097152 = 1 := by
    change q % 2097152 = 1 % 2097152
    exact hCongruence.symm
  exact ⟨q, sin q hq hq2 hn3 hb, hmod, hResidue, sout q hq hq2 hn3 hb⟩

set_option maxHeartbeats 2000000 in
theorem state {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : Odd m ∨ 2^20 ∣ m) (hcap : ¬3^14 ∣ ∏p∈P,(p+1))
    (X : List ℕ) (hX : ∀q∈X,q∈P) (hn : X.Nodup)
    (hfull : 3^13 ∣ (X.map (fun p => p+1)).prod) :
    ∃ q∈X, q%3=2 ∧ q%2097152=1 ∧ ∀ p∈X, ¬q∣p+1 := by
  have sub : X.toFinset ⊆ P := fun q h => hX q (List.mem_toFinset.mp h)
  have hpart : 3^13 ∣ ∏p∈X.toFinset,(p+1) := by
    rw [List.prod_toFinset (fun p : ℕ => p+1) hn]; exact hfull
  have htotal := hpart.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ => p+1) sub)
  obtain ⟨q,hq,hr3,hDyadic,unused⟩ := forced hm hP h3P E hshape htotal
  have hx : q∈X := by
    by_contra hout
    have hrest : 3∣∏p∈P\X.toFinset,(p+1) := (show 3∣q+1 by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => p+1)
        (Finset.mem_sdiff.mpr ⟨hq,fun h => hout (List.mem_toFinset.mp h)⟩))
    apply hcap
    rw [← Finset.prod_sdiff sub, show (3:ℕ)^14=3*3^13 by decide]
    exact Nat.mul_dvd_mul hrest hpart
  exact ⟨q,hx,hr3,hDyadic,fun p hp => unused p (hX p hp)⟩

end Thirteen773Seed


namespace OMA.Thirteen773Frontier

local instance : Cfg := uniformCfg

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

set_option maxHeartbeats 2000000 in
theorem makeContext {P : Finset ℕ} {m : ℕ} (hm : 512 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^13*(∏ p ∈ P, p))
    (parity : Odd m ∨ 2^20 ∣ m) : Ctx P m := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) Nat.prime_three) E
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 14 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      rw [show 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p by ring]
      exact h1
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3:ℕ)^13) h2
    rcases Nat.prime_three.dvd_mul.mp h3 with h4 | h4
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h4)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h4
      exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd) ▸ hp)
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
      s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
      s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
      keep := by
        intro c p hp hd
        change (c != 398581) = true
        apply bne_iff_ne.mpr
        rintro rfl
        exact S8 398581 (by norm_num) (by decide) (by decide) (by decide) p hp hd
      seed := fun X hX hN => uniform_reject_false (Thirteen773Seed.state (by omega) hP h3P E
        parity hled X hX hN)
      led := hled
      hm := hm }
  exact C

theorem initialState {P : Finset ℕ} {X Y : List ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (incl : ∀ p ∈ X, p ∈ P) (distinct : X.Nodup) (excl : ∀ p ∈ Y, p ∉ P) :
    St P X Y 5 := by
  refine ⟨incl, distinct, excl, ?_⟩
  intro p hp hlt
  have prime := (hP p hp).1
  have htwo := prime.two_le
  have hne2 := (hP p hp).2
  have hne3 : p ≠ 3 := by rintro rfl; exact h3P hp
  have hfour : p = 4 := by omega
  subst p
  norm_num at prime

end OMA.Thirteen773Frontier
namespace OMA.Thirteen773Frontier
section

variable [K : Cfg]

/-- In each window a child treats its prime as the least support member missing
from the prefix. The empty-window branch keeps the prefix and moves the floor. -/
def multi (holes : List (List ℕ × ℕ)) (Y : List ℕ) :
    ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, X, N, O, S, Pi =>
    K.reject X S || upOkA Pi S || lowOkA O S Pi N ||
      holes.any (fun h => h.1 == X && h.2 == N) ||
      ((candsA O S N).all (fun q =>
        dead X Y q || lowOkA O S Pi q ||
          multi holes Y f (q :: X) (q+1) (opensCons q X O) ((q+1)*S) (q*Pi)) &&
        multi holes Y f X (2*N-1) O S Pi)

theorem multi_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False) :
    ∀ f X N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      multi holes Y f X N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, chk, _ => by simp [multi] at chk
  | f+1, X, N, O, S, Pi, hO, hS, hPi, chk, h => by
    classical
    subst hO hS hPi
    unfold multi at chk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at chk
    rcases chk with (((hf|hu)|hl)|hhole)|both
    · exact Bool.noConfusion ((C.seed X h.1 h.2.1).symm.trans hf)
    · exact up_kill C h hu
    · exact low_kill C h hl
    · rw [List.any_eq_true] at hhole
      obtain ⟨⟨x,n⟩, hm, he⟩ := hhole
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hh _ _ hm h
    rw [Bool.and_eq_true] at both
    by_cases noMissing : ∀ p ∈ P, p < 2*N-1 → p ∈ X
    · exact multi_sound C holes Y hh f X (2*N-1) _ _ _ rfl rfl rfl both.2
        ⟨h.1,h.2.1,h.2.2.1,noMissing⟩
    push Not at noMissing
    obtain ⟨w,hwP,hwLess,hwX⟩ := noMissing
    have existsMissing : ∃ q : ℕ, q ∈ P ∧ q ∉ X := ⟨w,hwP,hwX⟩
    let q := Nat.find existsMissing
    have spec : q ∈ P ∧ q ∉ X := Nat.find_spec existsMissing
    have minimal : ∀ p ∈ P, p ∉ X → q ≤ p := fun p hp hx =>
      Nat.find_min' existsMissing (show p ∈ P ∧ p ∉ X from ⟨hp,hx⟩)
    have hqFloor : ¬ q < N := fun lt => spec.2 (h.2.2.2 _ spec.1 lt)
    have hqw := minimal w hwP hwX
    have hqSt : St P X Y q := by
      refine ⟨h.1,h.2.1,h.2.2.1,fun p hp hlt => ?_⟩
      by_contra hn
      exact (Nat.not_le_of_lt hlt) (minimal p hp hn)
    obtain ⟨mCand,live⟩ := cand_mem C h spec.1 hqFloor (by omega) spec.2
    have hcase := List.all_eq_true.mp both.1 q mCand
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
    rcases hcase with (no|low)|next
    · simp [live] at no
    · exact low_kill C hqSt low
    · have hi := incl hqSt spec.1 spec.2
      refine multi_sound C holes Y hh f (q::X) (q+1) _ _ _ (opens_cons q X).symm
        rfl rfl next ⟨hi.1,hi.2.1,hi.2.2.1,fun p hp hlt => ?_⟩
      by_cases he : p=q
      · simp [he]
      · exact List.mem_cons_of_mem _ (hqSt.2.2.2 p hp (by omega))

theorem multi_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X : List ℕ) (N : ℕ)
    (chk : multi holes Y f X N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  multi_sound C holes Y hh f X N _ _ _ rfl rfl rfl chk


end


end OMA.Thirteen773Frontier

namespace OMA.Thirteen773Frontier

namespace With31Without61

local instance : Cfg := uniformCfg

def excluded : List ℕ := [3, 23, 47, 61, 257]

def prefix1 : List ℕ := [53887, 16381, 8191, 7933, 3967, 421, 211, 71, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified1 : multi [] excluded 1024 prefix1 53888
    (opens prefix1) (succProd prefix1) prefix1.prod = true := by decide +kernel
theorem excluded1 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix1 excluded 53888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified1

def prefix2 : List ℕ := [211, 71, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified2 : multi [(prefix1, 53888)] excluded 1024 prefix2 212
    (opens prefix2) (succProd prefix2) prefix2.prod = true := by decide +kernel
theorem excluded2 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix2 excluded 212 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded1 context
  ) _ _ _ verified2

def prefix3 : List ℕ := [1523, 991, 421, 383, 211, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified3 : multi [] excluded 1024 prefix3 1524
    (opens prefix3) (succProd prefix3) prefix3.prod = true := by decide +kernel
theorem excluded3 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix3 excluded 1524 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified3

def prefix4 : List ℕ := [421, 383, 211, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified4 : multi [(prefix3, 1524)] excluded 1024 prefix4 843
    (opens prefix4) (succProd prefix4) prefix4.prod = true := by decide +kernel
theorem excluded4 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix4 excluded 843 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded3 context
  ) _ _ _ verified4

def prefix5 : List ℕ := [761, 421, 383, 211, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified5 : multi [] excluded 1024 prefix5 762
    (opens prefix5) (succProd prefix5) prefix5.prod = true := by decide +kernel
theorem excluded5 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix5 excluded 762 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified5

def prefix6 : List ℕ := [383, 211, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified6 : multi [(prefix4, 843), (prefix5, 762)] excluded 1024 prefix6 384
    (opens prefix6) (succProd prefix6) prefix6.prod = true := by decide +kernel
theorem excluded6 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix6 excluded 384 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded4 context
    · exact excluded5 context
  ) _ _ _ verified6

def prefix7 : List ℕ := [53887, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified7 : multi [] excluded 1024 prefix7 431097
    (opens prefix7) (succProd prefix7) prefix7.prod = true := by decide +kernel
theorem excluded7 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix7 excluded 431097 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified7

def prefix8 : List ℕ := [776221, 524287, 388111, 197887, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified8 : multi [] excluded 1024 prefix8 776222
    (opens prefix8) (succProd prefix8) prefix8.prod = true := by decide +kernel
theorem excluded8 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix8 excluded 776222 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified8

def prefix9 : List ℕ := [524287, 388111, 197887, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified9 : multi [(prefix8, 776222)] excluded 1024 prefix9 524288
    (opens prefix9) (succProd prefix9) prefix9.prod = true := by decide +kernel
theorem excluded9 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix9 excluded 524288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded8 context
  ) _ _ _ verified9

def prefix10 : List ℕ := [3104887, 388111, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified10 : multi [] excluded 1024 prefix10 3104888
    (opens prefix10) (succProd prefix10) prefix10.prod = true := by decide +kernel
theorem excluded10 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix10 excluded 3104888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified10

def prefix11 : List ℕ := [97385983, 16777183, 1724413, 862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified11 : multi [] excluded 1024 prefix11 97385984
    (opens prefix11) (succProd prefix11) prefix11.prod = true := by decide +kernel
theorem excluded11 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix11 excluded 97385984 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified11

def prefix12 : List ℕ := [67108351, 16777183, 1724413, 862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified12 : multi [] excluded 1024 prefix12 67108352
    (opens prefix12) (succProd prefix12) prefix12.prod = true := by decide +kernel
theorem excluded12 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix12 excluded 67108352 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified12

def prefix13 : List ℕ := [97385983, 67108351, 33548287, 1724413, 862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified13 : multi [] excluded 1024 prefix13 97385984
    (opens prefix13) (succProd prefix13) prefix13.prod = true := by decide +kernel
theorem excluded13 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix13 excluded 97385984 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified13

def prefix14 : List ℕ := [33548287, 1724413, 862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified14 : multi [(prefix13, 97385984)] excluded 1024 prefix14 33548288
    (opens prefix14) (succProd prefix14) prefix14.prod = true := by decide +kernel
theorem excluded14 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix14 excluded 33548288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded13 context
  ) _ _ _ verified14

def prefix15 : List ℕ := [1724413, 862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified15 : multi [(prefix14, 33548288)] excluded 1024 prefix15 27590609
    (opens prefix15) (succProd prefix15) prefix15.prod = true := by decide +kernel
theorem excluded15 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix15 excluded 27590609 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded14 context
  ) _ _ _ verified15

def prefix16 : List ℕ := [1724413, 862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified16 : multi [(prefix15, 27590609), (prefix12, 67108352), (prefix11, 97385984)] excluded 1024 prefix16 1724414
    (opens prefix16) (succProd prefix16) prefix16.prod = true := by decide +kernel
theorem excluded16 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix16 excluded 1724414 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded15 context
    · exact excluded12 context
    · exact excluded11 context
  ) _ _ _ verified16

def prefix17 : List ℕ := [862207, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified17 : multi [(prefix16, 1724414)] excluded 1024 prefix17 862208
    (opens prefix17) (succProd prefix17) prefix17.prod = true := by decide +kernel
theorem excluded17 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix17 excluded 862208 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded16 context
  ) _ _ _ verified17

def prefix18 : List ℕ := [1048573, 524287, 197887, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified18 : multi [] excluded 1024 prefix18 1048574
    (opens prefix18) (succProd prefix18) prefix18.prod = true := by decide +kernel
theorem excluded18 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix18 excluded 1048574 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified18

def prefix19 : List ℕ := [97385983, 33554167, 33548287, 4194271, 1724413, 1048573, 862207, 776221, 524287, 388111, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified19 : multi [] excluded 1024 prefix19 97385984
    (opens prefix19) (succProd prefix19) prefix19.prod = true := by decide +kernel
theorem excluded19 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix19 excluded 97385984 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified19

def prefix20 : List ℕ := [33554167, 33548287, 4194271, 1724413, 1048573, 862207, 776221, 524287, 388111, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified20 : multi [(prefix19, 97385984)] excluded 1024 prefix20 33554168
    (opens prefix20) (succProd prefix20) prefix20.prod = true := by decide +kernel
theorem excluded20 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix20 excluded 33554168 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded19 context
  ) _ _ _ verified20

def prefix21 : List ℕ := [1724413, 1048573, 862207, 776221, 524287, 388111, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified21 : multi [(prefix20, 33554168)] excluded 1024 prefix21 1724414
    (opens prefix21) (succProd prefix21) prefix21.prod = true := by decide +kernel
theorem excluded21 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix21 excluded 1724414 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded20 context
  ) _ _ _ verified21

def prefix22 : List ℕ := [862207, 524287, 388111, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified22 : multi [] excluded 1024 prefix22 862208
    (opens prefix22) (succProd prefix22) prefix22.prod = true := by decide +kernel
theorem excluded22 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix22 excluded 862208 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified22

def prefix23 : List ℕ := [776221, 524287, 388111, 190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified23 : multi [(prefix21, 1724414)] excluded 1024 prefix23 776222
    (opens prefix23) (succProd prefix23) prefix23.prod = true := by decide +kernel
theorem excluded23 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix23 excluded 776222 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded21 context
  ) _ _ _ verified23

def prefix24 : List ℕ := [190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified24 : multi [(prefix22, 862208), (prefix23, 776222)] excluded 1024 prefix24 380415
    (opens prefix24) (succProd prefix24) prefix24.prod = true := by decide +kernel
theorem excluded24 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix24 excluded 380415 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded22 context
    · exact excluded23 context
  ) _ _ _ verified24

def prefix25 : List ℕ := [190207, 131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified25 : multi [(prefix24, 380415), (prefix17, 862208), (prefix18, 1048574), (prefix10, 3104888)] excluded 1024 prefix25 190208
    (opens prefix25) (succProd prefix25) prefix25.prod = true := by decide +kernel
theorem excluded25 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix25 excluded 190208 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded24 context
    · exact excluded17 context
    · exact excluded18 context
    · exact excluded10 context
  ) _ _ _ verified25

def prefix26 : List ℕ := [131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified26 : multi [] excluded 1024 prefix26 262143
    (opens prefix26) (succProd prefix26) prefix26.prod = true := by decide +kernel
theorem excluded26 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix26 excluded 262143 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified26

def prefix27 : List ℕ := [197887, 190207, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified27 : multi [] excluded 1024 prefix27 197888
    (opens prefix27) (succProd prefix27) prefix27.prod = true := by decide +kernel
theorem excluded27 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix27 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified27

def prefix28 : List ℕ := [131071, 16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified28 : multi [(prefix25, 190208), (prefix26, 262143), (prefix9, 524288)] excluded 1024 prefix28 131072
    (opens prefix28) (succProd prefix28) prefix28.prod = true := by decide +kernel
theorem excluded28 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix28 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded25 context
    · exact excluded26 context
    · exact excluded9 context
  ) _ _ _ verified28

def prefix29 : List ℕ := [16381, 8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified29 : multi [(prefix28, 131072), (prefix27, 197888)] excluded 1024 prefix29 65525
    (opens prefix29) (succProd prefix29) prefix29.prod = true := by decide +kernel
theorem excluded29 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix29 excluded 65525 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded28 context
    · exact excluded27 context
  ) _ _ _ verified29

def prefix30 : List ℕ := [8191, 743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified30 : multi [] excluded 1024 prefix30 16383
    (opens prefix30) (succProd prefix30) prefix30.prod = true := by decide +kernel
theorem excluded30 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix30 excluded 16383 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified30

def prefix31 : List ℕ := [33554167, 16777183, 4194271, 524287, 131071, 107773, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified31 : multi [] excluded 1024 prefix31 536866673
    (opens prefix31) (succProd prefix31) prefix31.prod = true := by decide +kernel
theorem excluded31 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix31 excluded 536866673 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified31

def prefix32 : List ℕ := [33548287, 16777183, 4194271, 524287, 131071, 107773, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified32 : multi [] excluded 1024 prefix32 33548288
    (opens prefix32) (succProd prefix32) prefix32.prod = true := by decide +kernel
theorem excluded32 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix32 excluded 33548288 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified32

def prefix33 : List ℕ := [16777183, 4194271, 524287, 131071, 107773, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified33 : multi [] excluded 1024 prefix33 33554367
    (opens prefix33) (succProd prefix33) prefix33.prod = true := by decide +kernel
theorem excluded33 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix33 excluded 33554367 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified33

def prefix34 : List ℕ := [16777183, 4194271, 524287, 131071, 107773, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified34 : multi [(prefix32, 33548288), (prefix33, 33554367), (prefix31, 536866673)] excluded 1024 prefix34 16777184
    (opens prefix34) (succProd prefix34) prefix34.prod = true := by decide +kernel
theorem excluded34 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix34 excluded 16777184 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded32 context
    · exact excluded33 context
    · exact excluded31 context
  ) _ _ _ verified34

def prefix35 : List ℕ := [4194271, 524287, 131071, 107773, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified35 : multi [(prefix34, 16777184)] excluded 1024 prefix35 4194272
    (opens prefix35) (succProd prefix35) prefix35.prod = true := by decide +kernel
theorem excluded35 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix35 excluded 4194272 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded34 context
  ) _ _ _ verified35

def prefix36 : List ℕ := [131071, 107773, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified36 : multi [(prefix35, 4194272)] excluded 1024 prefix36 131072
    (opens prefix36) (succProd prefix36) prefix36.prod = true := by decide +kernel
theorem excluded36 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix36 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded35 context
  ) _ _ _ verified36

def prefix37 : List ℕ := [290701, 197887, 131071, 63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified37 : multi [] excluded 1024 prefix37 290702
    (opens prefix37) (succProd prefix37) prefix37.prod = true := by decide +kernel
theorem excluded37 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix37 excluded 290702 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified37

def prefix38 : List ℕ := [63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified38 : multi [(prefix37, 290702)] excluded 1024 prefix38 126975
    (opens prefix38) (succProd prefix38) prefix38.prod = true := by decide +kernel
theorem excluded38 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix38 excluded 126975 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded37 context
  ) _ _ _ verified38

def prefix39 : List ℕ := [290701, 253951, 197887, 131071, 107773, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified39 : multi [] excluded 1024 prefix39 290702
    (opens prefix39) (succProd prefix39) prefix39.prod = true := by decide +kernel
theorem excluded39 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix39 excluded 290702 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified39

def prefix40 : List ℕ := [197887, 131071, 107773, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified40 : multi [(prefix39, 290702)] excluded 1024 prefix40 197888
    (opens prefix40) (succProd prefix40) prefix40.prod = true := by decide +kernel
theorem excluded40 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix40 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded39 context
  ) _ _ _ verified40

def prefix41 : List ℕ := [131071, 107773, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified41 : multi [(prefix40, 197888)] excluded 1024 prefix41 131072
    (opens prefix41) (succProd prefix41) prefix41.prod = true := by decide +kernel
theorem excluded41 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix41 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded40 context
  ) _ _ _ verified41

def prefix42 : List ℕ := [131071, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified42 : multi [] excluded 1024 prefix42 131072
    (opens prefix42) (succProd prefix42) prefix42.prod = true := by decide +kernel
theorem excluded42 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix42 excluded 131072 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified42

def prefix43 : List ℕ := [107773, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified43 : multi [(prefix41, 131072)] excluded 1024 prefix43 107774
    (opens prefix43) (succProd prefix43) prefix43.prod = true := by decide +kernel
theorem excluded43 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix43 excluded 107774 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded41 context
  ) _ _ _ verified43

def prefix44 : List ℕ := [63487, 53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified44 : multi [(prefix38, 126975), (prefix36, 131072)] excluded 1024 prefix44 63488
    (opens prefix44) (succProd prefix44) prefix44.prod = true := by decide +kernel
theorem excluded44 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix44 excluded 63488 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded38 context
    · exact excluded36 context
  ) _ _ _ verified44

def prefix45 : List ℕ := [53887, 16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified45 : multi [(prefix43, 107774), (prefix44, 63488), (prefix42, 131072)] excluded 1024 prefix45 53888
    (opens prefix45) (succProd prefix45) prefix45.prod = true := by decide +kernel
theorem excluded45 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix45 excluded 53888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded43 context
    · exact excluded44 context
    · exact excluded42 context
  ) _ _ _ verified45

def prefix46 : List ℕ := [16381, 8191, 761, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified46 : multi [(prefix45, 53888)] excluded 1024 prefix46 16382
    (opens prefix46) (succProd prefix46) prefix46.prod = true := by decide +kernel
theorem excluded46 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix46 excluded 16382 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded45 context
  ) _ _ _ verified46

def prefix47 : List ℕ := [33548287, 6290047, 3448831, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified47 : multi [] excluded 1024 prefix47 134193149
    (opens prefix47) (succProd prefix47) prefix47.prod = true := by decide +kernel
theorem excluded47 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix47 excluded 134193149 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified47

def prefix48 : List ℕ := [67108351, 6290047, 3448831, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified48 : multi [] excluded 1024 prefix48 134216703
    (opens prefix48) (succProd prefix48) prefix48.prod = true := by decide +kernel
theorem excluded48 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix48 excluded 134216703 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified48

def prefix49 : List ℕ := [66572383, 6290047, 3448831, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified49 : multi [] excluded 1024 prefix49 66572384
    (opens prefix49) (succProd prefix49) prefix49.prod = true := by decide +kernel
theorem excluded49 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix49 excluded 66572384 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified49

def prefix50 : List ℕ := [67108351, 6290047, 3448831, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified50 : multi [(prefix48, 134216703)] excluded 1024 prefix50 67108352
    (opens prefix50) (succProd prefix50) prefix50.prod = true := by decide +kernel
theorem excluded50 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix50 excluded 67108352 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded48 context
  ) _ _ _ verified50

def prefix51 : List ℕ := [33292033, 6290047, 3448831, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified51 : multi [] excluded 1024 prefix51 33292034
    (opens prefix51) (succProd prefix51) prefix51.prod = true := by decide +kernel
theorem excluded51 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix51 excluded 33292034 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified51

def prefix52 : List ℕ := [6290047, 3448831, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified52 : multi [(prefix51, 33292034), (prefix47, 134193149), (prefix49, 66572384), (prefix50, 67108352)] excluded 1024 prefix52 6290048
    (opens prefix52) (succProd prefix52) prefix52.prod = true := by decide +kernel
theorem excluded52 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix52 excluded 6290048 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded51 context
    · exact excluded47 context
    · exact excluded49 context
    · exact excluded50 context
  ) _ _ _ verified52

def prefix53 : List ℕ := [2147483647, 220725247, 202637311, 12580093, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified53 : multi [] excluded 1024 prefix53 2147483648
    (opens prefix53) (succProd prefix53) prefix53.prod = true := by decide +kernel
theorem excluded53 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix53 excluded 2147483648 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified53

def prefix54 : List ℕ := [220725247, 202600207, 12580093, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified54 : multi [] excluded 1024 prefix54 220725248
    (opens prefix54) (succProd prefix54) prefix54.prod = true := by decide +kernel
theorem excluded54 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix54 excluded 220725248 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified54

def prefix55 : List ℕ := [202637311, 12580093, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified55 : multi [(prefix53, 2147483648)] excluded 1024 prefix55 202637312
    (opens prefix55) (succProd prefix55) prefix55.prod = true := by decide +kernel
theorem excluded55 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix55 excluded 202637312 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded53 context
  ) _ _ _ verified55

def prefix56 : List ℕ := [202600207, 12580093, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified56 : multi [(prefix54, 220725248)] excluded 1024 prefix56 202600208
    (opens prefix56) (succProd prefix56) prefix56.prod = true := by decide +kernel
theorem excluded56 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix56 excluded 202600208 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded54 context
  ) _ _ _ verified56

def prefix57 : List ℕ := [12580093, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified57 : multi [(prefix55, 202637312), (prefix56, 202600208)] excluded 1024 prefix57 201281489
    (opens prefix57) (succProd prefix57) prefix57.prod = true := by decide +kernel
theorem excluded57 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix57 excluded 201281489 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded55 context
    · exact excluded56 context
  ) _ _ _ verified57

def prefix58 : List ℕ := [1073733343, 99356671, 33554167, 20827711, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified58 : multi [] excluded 1024 prefix58 1073733344
    (opens prefix58) (succProd prefix58) prefix58.prod = true := by decide +kernel
theorem excluded58 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix58 excluded 1073733344 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified58

def prefix59 : List ℕ := [33554167, 20827711, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified59 : multi [] excluded 1024 prefix59 134216669
    (opens prefix59) (succProd prefix59) prefix59.prod = true := by decide +kernel
theorem excluded59 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix59 excluded 134216669 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified59

def prefix60 : List ℕ := [33548287, 20827711, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified60 : multi [] excluded 1024 prefix60 33548288
    (opens prefix60) (succProd prefix60) prefix60.prod = true := by decide +kernel
theorem excluded60 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix60 excluded 33548288 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified60

def prefix61 : List ℕ := [55181311, 33554167, 33548287, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified61 : multi [] excluded 1024 prefix61 110362623
    (opens prefix61) (succProd prefix61) prefix61.prod = true := by decide +kernel
theorem excluded61 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix61 excluded 110362623 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified61

def prefix62 : List ℕ := [33554167, 33548287, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified62 : multi [(prefix61, 110362623)] excluded 1024 prefix62 33554168
    (opens prefix62) (succProd prefix62) prefix62.prod = true := by decide +kernel
theorem excluded62 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix62 excluded 33554168 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded61 context
  ) _ _ _ verified62

def prefix63 : List ℕ := [33554167, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified63 : multi [] excluded 1024 prefix63 33554168
    (opens prefix63) (succProd prefix63) prefix63.prod = true := by decide +kernel
theorem excluded63 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix63 excluded 33554168 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified63

def prefix64 : List ℕ := [6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified64 : multi [(prefix63, 33554168), (prefix62, 33554168)] excluded 1024 prefix64 25160189
    (opens prefix64) (succProd prefix64) prefix64.prod = true := by decide +kernel
theorem excluded64 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix64 excluded 25160189 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded63 context
    · exact excluded62 context
  ) _ _ _ verified64

def prefix65 : List ℕ := [12580093, 6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified65 : multi [(prefix57, 201281489)] excluded 1024 prefix65 12580094
    (opens prefix65) (succProd prefix65) prefix65.prod = true := by decide +kernel
theorem excluded65 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix65 excluded 12580094 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded57 context
  ) _ _ _ verified65

def prefix66 : List ℕ := [6290047, 4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified66 : multi [(prefix65, 12580094), (prefix64, 25160189), (prefix60, 33548288), (prefix59, 134216669), (prefix58, 1073733344)] excluded 1024 prefix66 6290048
    (opens prefix66) (succProd prefix66) prefix66.prod = true := by decide +kernel
theorem excluded66 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix66 excluded 6290048 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded65 context
    · exact excluded64 context
    · exact excluded60 context
    · exact excluded59 context
    · exact excluded58 context
  ) _ _ _ verified66

def prefix67 : List ℕ := [4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified67 : multi [] excluded 1024 prefix67 8388543
    (opens prefix67) (succProd prefix67) prefix67.prod = true := by decide +kernel
theorem excluded67 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix67 excluded 8388543 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified67

def prefix68 : List ℕ := [6674533, 6290047, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified68 : multi [] excluded 1024 prefix68 6674534
    (opens prefix68) (succProd prefix68) prefix68.prod = true := by decide +kernel
theorem excluded68 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix68 excluded 6674534 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified68

def prefix69 : List ℕ := [6282943, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified69 : multi [] excluded 1024 prefix69 6282944
    (opens prefix69) (succProd prefix69) prefix69.prod = true := by decide +kernel
theorem excluded69 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix69 excluded 6282944 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified69

def prefix70 : List ℕ := [6290047, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified70 : multi [(prefix68, 6674534)] excluded 1024 prefix70 6290048
    (opens prefix70) (succProd prefix70) prefix70.prod = true := by decide +kernel
theorem excluded70 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix70 excluded 6290048 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded68 context
  ) _ _ _ verified70

def prefix71 : List ℕ := [4194271, 131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified71 : multi [(prefix66, 6290048), (prefix67, 8388543)] excluded 1024 prefix71 4194272
    (opens prefix71) (succProd prefix71) prefix71.prod = true := by decide +kernel
theorem excluded71 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix71 excluded 4194272 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded66 context
    · exact excluded67 context
  ) _ _ _ verified71

def prefix72 : List ℕ := [388111, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified72 : multi [] excluded 1024 prefix72 3104889
    (opens prefix72) (succProd prefix72) prefix72.prod = true := by decide +kernel
theorem excluded72 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix72 excluded 3104889 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified72

def prefix73 : List ℕ := [387598591, 101318143, 33548287, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified73 : multi [] excluded 1024 prefix73 387598592
    (opens prefix73) (succProd prefix73) prefix73.prod = true := by decide +kernel
theorem excluded73 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix73 excluded 387598592 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified73

def prefix74 : List ℕ := [387598591, 220725247, 201053191, 33548287, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified74 : multi [] excluded 1024 prefix74 387598592
    (opens prefix74) (succProd prefix74) prefix74.prod = true := by decide +kernel
theorem excluded74 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix74 excluded 387598592 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified74

def prefix75 : List ℕ := [220725247, 201053191, 33548287, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified75 : multi [(prefix74, 387598592)] excluded 1024 prefix75 220725248
    (opens prefix75) (succProd prefix75) prefix75.prod = true := by decide +kernel
theorem excluded75 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix75 excluded 220725248 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded74 context
  ) _ _ _ verified75

def prefix76 : List ℕ := [33548287, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified76 : multi [(prefix75, 220725248)] excluded 1024 prefix76 134193149
    (opens prefix76) (succProd prefix76) prefix76.prod = true := by decide +kernel
theorem excluded76 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix76 excluded 134193149 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded75 context
  ) _ _ _ verified76

def prefix77 : List ℕ := [128861311, 33548287, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified77 : multi [] excluded 1024 prefix77 128861312
    (opens prefix77) (succProd prefix77) prefix77.prod = true := by decide +kernel
theorem excluded77 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix77 excluded 128861312 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified77

def prefix78 : List ℕ := [55181311, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified78 : multi [] excluded 1024 prefix78 55181312
    (opens prefix78) (succProd prefix78) prefix78.prod = true := by decide +kernel
theorem excluded78 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix78 excluded 55181312 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified78

def prefix79 : List ℕ := [33548287, 6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified79 : multi [(prefix76, 134193149), (prefix77, 128861312), (prefix73, 387598592)] excluded 1024 prefix79 33548288
    (opens prefix79) (succProd prefix79) prefix79.prod = true := by decide +kernel
theorem excluded79 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix79 excluded 33548288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded76 context
    · exact excluded77 context
    · exact excluded73 context
  ) _ _ _ verified79

def prefix80 : List ℕ := [6290047, 1048573, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified80 : multi [(prefix79, 33548288), (prefix78, 55181312)] excluded 1024 prefix80 6290048
    (opens prefix80) (succProd prefix80) prefix80.prod = true := by decide +kernel
theorem excluded80 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix80 excluded 6290048 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded79 context
    · exact excluded78 context
  ) _ _ _ verified80

def prefix81 : List ℕ := [201281407, 55181311, 2013457, 1572511, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified81 : multi [] excluded 1024 prefix81 201281408
    (opens prefix81) (succProd prefix81) prefix81.prod = true := by decide +kernel
theorem excluded81 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix81 excluded 201281408 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified81

def prefix82 : List ℕ := [2013457, 1572511, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified82 : multi [] excluded 1024 prefix82 64430625
    (opens prefix82) (succProd prefix82) prefix82.prod = true := by decide +kernel
theorem excluded82 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix82 excluded 64430625 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified82

def prefix83 : List ℕ := [1572511, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified83 : multi [] excluded 1024 prefix83 3145023
    (opens prefix83) (succProd prefix83) prefix83.prod = true := by decide +kernel
theorem excluded83 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix83 excluded 3145023 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified83

def prefix84 : List ℕ := [1572511, 524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified84 : multi [(prefix83, 3145023), (prefix82, 64430625), (prefix81, 201281408)] excluded 1024 prefix84 1572512
    (opens prefix84) (succProd prefix84) prefix84.prod = true := by decide +kernel
theorem excluded84 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix84 excluded 1572512 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded83 context
    · exact excluded82 context
    · exact excluded81 context
  ) _ _ _ verified84

def prefix85 : List ℕ := [524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified85 : multi [(prefix84, 1572512)] excluded 1024 prefix85 1048575
    (opens prefix85) (succProd prefix85) prefix85.prod = true := by decide +kernel
theorem excluded85 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix85 excluded 1048575 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded84 context
  ) _ _ _ verified85

def prefix86 : List ℕ := [524287, 197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified86 : multi [(prefix85, 1048575), (prefix80, 6290048)] excluded 1024 prefix86 524288
    (opens prefix86) (succProd prefix86) prefix86.prod = true := by decide +kernel
theorem excluded86 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix86 excluded 524288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded85 context
    · exact excluded80 context
  ) _ _ _ verified86

def prefix87 : List ℕ := [197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified87 : multi [(prefix86, 524288)] excluded 1024 prefix87 395775
    (opens prefix87) (succProd prefix87) prefix87.prod = true := by decide +kernel
theorem excluded87 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix87 excluded 395775 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded86 context
  ) _ _ _ verified87

def prefix88 : List ℕ := [1048573, 862207, 524287, 388111, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified88 : multi [] excluded 1024 prefix88 1048574
    (opens prefix88) (succProd prefix88) prefix88.prod = true := by decide +kernel
theorem excluded88 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix88 excluded 1048574 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified88

def prefix89 : List ℕ := [862207, 776221, 524287, 388111, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified89 : multi [] excluded 1024 prefix89 862208
    (opens prefix89) (succProd prefix89) prefix89.prod = true := by decide +kernel
theorem excluded89 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix89 excluded 862208 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified89

def prefix90 : List ℕ := [862207, 524287, 388111, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified90 : multi [(prefix88, 1048574)] excluded 1024 prefix90 862208
    (opens prefix90) (succProd prefix90) prefix90.prod = true := by decide +kernel
theorem excluded90 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix90 excluded 862208 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded88 context
  ) _ _ _ verified90

def prefix91 : List ℕ := [776221, 524287, 388111, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified91 : multi [(prefix89, 862208)] excluded 1024 prefix91 776222
    (opens prefix91) (succProd prefix91) prefix91.prod = true := by decide +kernel
theorem excluded91 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix91 excluded 776222 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded89 context
  ) _ _ _ verified91

def prefix92 : List ℕ := [524287, 388111, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified92 : multi [(prefix90, 862208), (prefix91, 776222)] excluded 1024 prefix92 524288
    (opens prefix92) (succProd prefix92) prefix92.prod = true := by decide +kernel
theorem excluded92 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix92 excluded 524288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded90 context
    · exact excluded91 context
  ) _ _ _ verified92

def prefix93 : List ℕ := [49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified93 : multi [] excluded 1024 prefix93 393129
    (opens prefix93) (succProd prefix93) prefix93.prod = true := by decide +kernel
theorem excluded93 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix93 excluded 393129 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified93

def prefix94 : List ℕ := [197887, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified94 : multi [(prefix87, 395775), (prefix72, 3104889)] excluded 1024 prefix94 197888
    (opens prefix94) (succProd prefix94) prefix94.prod = true := by decide +kernel
theorem excluded94 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix94 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded87 context
    · exact excluded72 context
  ) _ _ _ verified94

def prefix95 : List ℕ := [131071, 49141, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified95 : multi [(prefix71, 4194272), (prefix52, 6290048), (prefix69, 6282944), (prefix70, 6290048)] excluded 1024 prefix95 131072
    (opens prefix95) (succProd prefix95) prefix95.prod = true := by decide +kernel
theorem excluded95 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix95 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded71 context
    · exact excluded52 context
    · exact excluded69 context
    · exact excluded70 context
  ) _ _ _ verified95

def prefix96 : List ℕ := [33554167, 33548287, 16777183, 4194271, 524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified96 : multi [] excluded 1024 prefix96 268433337
    (opens prefix96) (succProd prefix96) prefix96.prod = true := by decide +kernel
theorem excluded96 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix96 excluded 268433337 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified96

def prefix97 : List ℕ := [99356671, 33554167, 33548287, 16777183, 4194271, 524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified97 : multi [] excluded 1024 prefix97 99356672
    (opens prefix97) (succProd prefix97) prefix97.prod = true := by decide +kernel
theorem excluded97 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix97 excluded 99356672 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified97

def prefix98 : List ℕ := [128861311, 33554167, 33548287, 16777183, 4194271, 524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified98 : multi [] excluded 1024 prefix98 128861312
    (opens prefix98) (succProd prefix98) prefix98.prod = true := by decide +kernel
theorem excluded98 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix98 excluded 128861312 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified98

def prefix99 : List ℕ := [33548287, 16777183, 4194271, 524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified99 : multi [(prefix97, 99356672), (prefix98, 128861312), (prefix96, 268433337)] excluded 1024 prefix99 33548288
    (opens prefix99) (succProd prefix99) prefix99.prod = true := by decide +kernel
theorem excluded99 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix99 excluded 33548288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded97 context
    · exact excluded98 context
    · exact excluded96 context
  ) _ _ _ verified99

def prefix100 : List ℕ := [33554167, 16777183, 4194271, 524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified100 : multi [] excluded 1024 prefix100 33554168
    (opens prefix100) (succProd prefix100) prefix100.prod = true := by decide +kernel
theorem excluded100 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix100 excluded 33554168 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified100

def prefix101 : List ℕ := [16777183, 4194271, 524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified101 : multi [(prefix99, 33548288), (prefix100, 33554168)] excluded 1024 prefix101 16777184
    (opens prefix101) (succProd prefix101) prefix101.prod = true := by decide +kernel
theorem excluded101 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix101 excluded 16777184 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded99 context
    · exact excluded100 context
  ) _ _ _ verified101

def prefix102 : List ℕ := [524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified102 : multi [] excluded 1024 prefix102 4194297
    (opens prefix102) (succProd prefix102) prefix102.prod = true := by decide +kernel
theorem excluded102 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix102 excluded 4194297 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified102

def prefix103 : List ℕ := [524287, 131071, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified103 : multi [(prefix102, 4194297), (prefix101, 16777184)] excluded 1024 prefix103 524288
    (opens prefix103) (succProd prefix103) prefix103.prod = true := by decide +kernel
theorem excluded103 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix103 excluded 524288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded102 context
    · exact excluded101 context
  ) _ _ _ verified103

def prefix104 : List ℕ := [197887, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified104 : multi [] excluded 1024 prefix104 395775
    (opens prefix104) (succProd prefix104) prefix104.prod = true := by decide +kernel
theorem excluded104 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix104 excluded 395775 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified104

def prefix105 : List ℕ := [53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified105 : multi [] excluded 1024 prefix105 215549
    (opens prefix105) (succProd prefix105) prefix105.prod = true := by decide +kernel
theorem excluded105 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix105 excluded 215549 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified105

def prefix106 : List ℕ := [197887, 53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified106 : multi [(prefix104, 395775)] excluded 1024 prefix106 197888
    (opens prefix106) (succProd prefix106) prefix106.prod = true := by decide +kernel
theorem excluded106 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix106 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded104 context
  ) _ _ _ verified106

def prefix107 : List ℕ := [388111, 197887, 131071, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified107 : multi [] excluded 1024 prefix107 388112
    (opens prefix107) (succProd prefix107) prefix107.prod = true := by decide +kernel
theorem excluded107 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix107 excluded 388112 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified107

def prefix108 : List ℕ := [131071, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified108 : multi [(prefix107, 388112)] excluded 1024 prefix108 131072
    (opens prefix108) (succProd prefix108) prefix108.prod = true := by decide +kernel
theorem excluded108 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix108 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded107 context
  ) _ _ _ verified108

def prefix109 : List ℕ := [53887, 24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified109 : multi [(prefix105, 215549), (prefix106, 197888), (prefix103, 524288)] excluded 1024 prefix109 53888
    (opens prefix109) (succProd prefix109) prefix109.prod = true := by decide +kernel
theorem excluded109 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix109 excluded 53888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded105 context
    · exact excluded106 context
    · exact excluded103 context
  ) _ _ _ verified109

def prefix110 : List ℕ := [24571, 16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified110 : multi [(prefix109, 53888), (prefix108, 131072)] excluded 1024 prefix110 49143
    (opens prefix110) (succProd prefix110) prefix110.prod = true := by decide +kernel
theorem excluded110 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix110 excluded 49143 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded109 context
    · exact excluded108 context
  ) _ _ _ verified110

def prefix111 : List ℕ := [107773, 53887, 49141, 24571, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified111 : multi [] excluded 1024 prefix111 107774
    (opens prefix111) (succProd prefix111) prefix111.prod = true := by decide +kernel
theorem excluded111 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix111 excluded 107774 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified111

def prefix112 : List ℕ := [24571, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified112 : multi [(prefix111, 107774)] excluded 1024 prefix112 24572
    (opens prefix112) (succProd prefix112) prefix112.prod = true := by decide +kernel
theorem excluded112 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix112 excluded 24572 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded111 context
  ) _ _ _ verified112

def prefix113 : List ℕ := [16381, 8191, 7927, 6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified113 : multi [(prefix110, 49143), (prefix95, 131072), (prefix93, 393129), (prefix94, 197888), (prefix92, 524288)] excluded 1024 prefix113 16382
    (opens prefix113) (succProd prefix113) prefix113.prod = true := by decide +kernel
theorem excluded113 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix113 excluded 16382 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded110 context
    · exact excluded95 context
    · exact excluded93 context
    · exact excluded94 context
    · exact excluded92 context
  ) _ _ _ verified113

def prefix114 : List ℕ := [776221, 524287, 388111, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified114 : multi [] excluded 1024 prefix114 776222
    (opens prefix114) (succProd prefix114) prefix114.prod = true := by decide +kernel
theorem excluded114 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix114 excluded 776222 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified114

def prefix115 : List ℕ := [524287, 388111, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified115 : multi [(prefix114, 776222)] excluded 1024 prefix115 524288
    (opens prefix115) (succProd prefix115) prefix115.prod = true := by decide +kernel
theorem excluded115 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix115 excluded 524288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded114 context
  ) _ _ _ verified115

def prefix116 : List ℕ := [862207, 524287, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified116 : multi [] excluded 1024 prefix116 862208
    (opens prefix116) (succProd prefix116) prefix116.prod = true := by decide +kernel
theorem excluded116 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix116 excluded 862208 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified116

def prefix117 : List ℕ := [6209773, 4194271, 3104887, 524287, 388111, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified117 : multi [] excluded 1024 prefix117 6209774
    (opens prefix117) (succProd prefix117) prefix117.prod = true := by decide +kernel
theorem excluded117 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix117 excluded 6209774 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified117

def prefix118 : List ℕ := [3448831, 3104887, 524287, 388111, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified118 : multi [] excluded 1024 prefix118 3448832
    (opens prefix118) (succProd prefix118) prefix118.prod = true := by decide +kernel
theorem excluded118 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix118 excluded 3448832 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified118

def prefix119 : List ℕ := [3104887, 524287, 388111, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified119 : multi [(prefix118, 3448832), (prefix117, 6209774)] excluded 1024 prefix119 3104888
    (opens prefix119) (succProd prefix119) prefix119.prod = true := by decide +kernel
theorem excluded119 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix119 excluded 3104888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded118 context
    · exact excluded117 context
  ) _ _ _ verified119

def prefix120 : List ℕ := [776221, 388111, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified120 : multi [] excluded 1024 prefix120 776222
    (opens prefix120) (succProd prefix120) prefix120.prod = true := by decide +kernel
theorem excluded120 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix120 excluded 776222 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified120

def prefix121 : List ℕ := [388111, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified121 : multi [] excluded 1024 prefix121 776223
    (opens prefix121) (succProd prefix121) prefix121.prod = true := by decide +kernel
theorem excluded121 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix121 excluded 776223 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified121

def prefix122 : List ℕ := [388111, 296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified122 : multi [(prefix120, 776222), (prefix121, 776223), (prefix119, 3104888)] excluded 1024 prefix122 388112
    (opens prefix122) (succProd prefix122) prefix122.prod = true := by decide +kernel
theorem excluded122 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix122 excluded 388112 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded120 context
    · exact excluded121 context
    · exact excluded119 context
  ) _ _ _ verified122

def prefix123 : List ℕ := [296767, 131071, 16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified123 : multi [(prefix122, 388112), (prefix116, 862208)] excluded 1024 prefix123 296768
    (opens prefix123) (succProd prefix123) prefix123.prod = true := by decide +kernel
theorem excluded123 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix123 excluded 296768 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded122 context
    · exact excluded116 context
  ) _ _ _ verified123

def prefix124 : List ℕ := [16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified124 : multi [] excluded 1024 prefix124 262097
    (opens prefix124) (succProd prefix124) prefix124.prod = true := by decide +kernel
theorem excluded124 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix124 excluded 262097 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified124

def prefix125 : List ℕ := [16381, 8191, 7927, 4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified125 : multi [(prefix124, 262097), (prefix123, 296768), (prefix115, 524288)] excluded 1024 prefix125 16382
    (opens prefix125) (succProd prefix125) prefix125.prod = true := by decide +kernel
theorem excluded125 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix125 excluded 16382 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded124 context
    · exact excluded123 context
    · exact excluded115 context
  ) _ _ _ verified125

def prefix126 : List ℕ := [3448831, 2013457, 197887, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified126 : multi [] excluded 1024 prefix126 3448832
    (opens prefix126) (succProd prefix126) prefix126.prod = true := by decide +kernel
theorem excluded126 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix126 excluded 3448832 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified126

def prefix127 : List ℕ := [150175231, 67108351, 3448831, 2013457, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified127 : multi [] excluded 1024 prefix127 150175232
    (opens prefix127) (succProd prefix127) prefix127.prod = true := by decide +kernel
theorem excluded127 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix127 excluded 150175232 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified127

def prefix128 : List ℕ := [3448831, 2013457, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified128 : multi [(prefix127, 150175232)] excluded 1024 prefix128 27590649
    (opens prefix128) (succProd prefix128) prefix128.prod = true := by decide +kernel
theorem excluded128 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix128 excluded 27590649 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded127 context
  ) _ _ _ verified128

def prefix129 : List ℕ := [33554167, 33548287, 4194271, 2013457, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified129 : multi [] excluded 1024 prefix129 33554168
    (opens prefix129) (succProd prefix129) prefix129.prod = true := by decide +kernel
theorem excluded129 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix129 excluded 33554168 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified129

def prefix130 : List ℕ := [16777183, 4194271, 2013457, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified130 : multi [] excluded 1024 prefix130 33554367
    (opens prefix130) (succProd prefix130) prefix130.prod = true := by decide +kernel
theorem excluded130 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix130 excluded 33554367 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified130

def prefix131 : List ℕ := [20827711, 4194271, 2013457, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified131 : multi [] excluded 1024 prefix131 20827712
    (opens prefix131) (succProd prefix131) prefix131.prod = true := by decide +kernel
theorem excluded131 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix131 excluded 20827712 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified131

def prefix132 : List ℕ := [2013457, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified132 : multi [(prefix131, 20827712), (prefix129, 33554168), (prefix130, 33554367)] excluded 1024 prefix132 4026915
    (opens prefix132) (succProd prefix132) prefix132.prod = true := by decide +kernel
theorem excluded132 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix132 excluded 4026915 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded131 context
    · exact excluded129 context
    · exact excluded130 context
  ) _ _ _ verified132

def prefix133 : List ℕ := [3448831, 524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified133 : multi [] excluded 1024 prefix133 3448832
    (opens prefix133) (succProd prefix133) prefix133.prod = true := by decide +kernel
theorem excluded133 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix133 excluded 3448832 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified133

def prefix134 : List ℕ := [524287, 293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified134 : multi [(prefix133, 3448832), (prefix132, 4026915), (prefix128, 27590649)] excluded 1024 prefix134 524288
    (opens prefix134) (succProd prefix134) prefix134.prod = true := by decide +kernel
theorem excluded134 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix134 excluded 524288 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded133 context
    · exact excluded132 context
    · exact excluded128 context
  ) _ _ _ verified134

def prefix135 : List ℕ := [862207, 524287, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified135 : multi [] excluded 1024 prefix135 862208
    (opens prefix135) (succProd prefix135) prefix135.prod = true := by decide +kernel
theorem excluded135 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix135 excluded 862208 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified135

def prefix136 : List ℕ := [293311, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified136 : multi [(prefix134, 524288)] excluded 1024 prefix136 293312
    (opens prefix136) (succProd prefix136) prefix136.prod = true := by decide +kernel
theorem excluded136 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix136 excluded 293312 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded134 context
  ) _ _ _ verified136

def prefix137 : List ℕ := [197887, 131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified137 : multi [(prefix126, 3448832)] excluded 1024 prefix137 197888
    (opens prefix137) (succProd prefix137) prefix137.prod = true := by decide +kernel
theorem excluded137 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix137 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded126 context
  ) _ _ _ verified137

def prefix138 : List ℕ := [293311, 197887, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified138 : multi [] excluded 1024 prefix138 293312
    (opens prefix138) (succProd prefix138) prefix138.prod = true := by decide +kernel
theorem excluded138 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix138 excluded 293312 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified138

def prefix139 : List ℕ := [131071, 16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified139 : multi [(prefix137, 197888), (prefix136, 293312), (prefix135, 862208)] excluded 1024 prefix139 131072
    (opens prefix139) (succProd prefix139) prefix139.prod = true := by decide +kernel
theorem excluded139 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix139 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded137 context
    · exact excluded136 context
    · exact excluded135 context
  ) _ _ _ verified139

def prefix140 : List ℕ := [16381, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified140 : multi [(prefix139, 131072), (prefix138, 293312)] excluded 1024 prefix140 131049
    (opens prefix140) (succProd prefix140) prefix140.prod = true := by decide +kernel
theorem excluded140 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix140 excluded 131049 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded139 context
    · exact excluded138 context
  ) _ _ _ verified140

def prefix141 : List ℕ := [73327, 53887, 8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified141 : multi [] excluded 1024 prefix141 73328
    (opens prefix141) (succProd prefix141) prefix141.prod = true := by decide +kernel
theorem excluded141 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix141 excluded 73328 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified141

def prefix142 : List ℕ := [8191, 7927, 4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified142 : multi [(prefix141, 73328)] excluded 1024 prefix142 16383
    (opens prefix142) (succProd prefix142) prefix142.prod = true := by decide +kernel
theorem excluded142 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix142 excluded 16383 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded141 context
  ) _ _ _ verified142

def prefix143 : List ℕ := [4583, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified143 : multi [(prefix142, 16383), (prefix140, 131049)] excluded 1024 prefix143 4584
    (opens prefix143) (succProd prefix143) prefix143.prod = true := by decide +kernel
theorem excluded143 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix143 excluded 4584 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded142 context
    · exact excluded140 context
  ) _ _ _ verified143

def prefix144 : List ℕ := [4637, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified144 : multi [(prefix125, 16382)] excluded 1024 prefix144 4638
    (opens prefix144) (succProd prefix144) prefix144.prod = true := by decide +kernel
theorem excluded144 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix144 excluded 4638 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded125 context
  ) _ _ _ verified144

def prefix145 : List ℕ := [6143, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified145 : multi [(prefix113, 16382), (prefix112, 24572)] excluded 1024 prefix145 6144
    (opens prefix145) (succProd prefix145) prefix145.prod = true := by decide +kernel
theorem excluded145 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix145 excluded 6144 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded113 context
    · exact excluded112 context
  ) _ _ _ verified145

def prefix146 : List ℕ := [5051, 991, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified146 : multi [] excluded 1024 prefix146 5052
    (opens prefix146) (succProd prefix146) prefix146.prod = true := by decide +kernel
theorem excluded146 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix146 excluded 5052 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified146

def prefix147 : List ℕ := [421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified147 : multi [] excluded 1024 prefix147 1685
    (opens prefix147) (succProd prefix147) prefix147.prod = true := by decide +kernel
theorem excluded147 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix147 excluded 1685 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified147

def prefix148 : List ℕ := [1523, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified148 : multi [] excluded 1024 prefix148 1524
    (opens prefix148) (succProd prefix148) prefix148.prod = true := by decide +kernel
theorem excluded148 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix148 excluded 1524 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified148

def prefix149 : List ℕ := [743, 421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified149 : multi [(prefix30, 16383), (prefix29, 65525), (prefix7, 431097)] excluded 1024 prefix149 744
    (opens prefix149) (succProd prefix149) prefix149.prod = true := by decide +kernel
theorem excluded149 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix149 excluded 744 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded30 context
    · exact excluded29 context
    · exact excluded7 context
  ) _ _ _ verified149

def prefix150 : List ℕ := [421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified150 : multi [(prefix147, 1685), (prefix148, 1524), (prefix143, 4584), (prefix144, 4638), (prefix145, 6144), (prefix146, 5052)] excluded 1024 prefix150 843
    (opens prefix150) (succProd prefix150) prefix150.prod = true := by decide +kernel
theorem excluded150 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix150 excluded 843 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded147 context
    · exact excluded148 context
    · exact excluded143 context
    · exact excluded144 context
    · exact excluded145 context
    · exact excluded146 context
  ) _ _ _ verified150

def prefix151 : List ℕ := [53593, 8191, 7927, 991, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified151 : multi [] excluded 1024 prefix151 53594
    (opens prefix151) (succProd prefix151) prefix151.prod = true := by decide +kernel
theorem excluded151 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix151 excluded 53594 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified151

def prefix152 : List ℕ := [7927, 991, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified152 : multi [(prefix151, 53594)] excluded 1024 prefix152 7928
    (opens prefix152) (succProd prefix152) prefix152.prod = true := by decide +kernel
theorem excluded152 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix152 excluded 7928 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded151 context
  ) _ _ _ verified152

def prefix153 : List ℕ := [262111, 197887, 131071, 63487, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified153 : multi [] excluded 1024 prefix153 262112
    (opens prefix153) (succProd prefix153) prefix153.prod = true := by decide +kernel
theorem excluded153 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix153 excluded 262112 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified153

def prefix154 : List ℕ := [388111, 262111, 131071, 63487, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified154 : multi [] excluded 1024 prefix154 388112
    (opens prefix154) (succProd prefix154) prefix154.prod = true := by decide +kernel
theorem excluded154 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix154 excluded 388112 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified154

def prefix155 : List ℕ := [131071, 63487, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified155 : multi [] excluded 1024 prefix155 262143
    (opens prefix155) (succProd prefix155) prefix155.prod = true := by decide +kernel
theorem excluded155 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix155 excluded 262143 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified155

def prefix156 : List ℕ := [131071, 63487, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified156 : multi [(prefix155, 262143), (prefix153, 262112), (prefix154, 388112)] excluded 1024 prefix156 131072
    (opens prefix156) (succProd prefix156) prefix156.prod = true := by decide +kernel
theorem excluded156 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix156 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded155 context
    · exact excluded153 context
    · exact excluded154 context
  ) _ _ _ verified156

def prefix157 : List ℕ := [197887, 63487, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified157 : multi [] excluded 1024 prefix157 197888
    (opens prefix157) (succProd prefix157) prefix157.prod = true := by decide +kernel
theorem excluded157 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix157 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified157

def prefix158 : List ℕ := [783487, 197887, 131071, 63487, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified158 : multi [] excluded 1024 prefix158 783488
    (opens prefix158) (succProd prefix158) prefix158.prod = true := by decide +kernel
theorem excluded158 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix158 excluded 783488 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified158

def prefix159 : List ℕ := [262111, 131071, 63487, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified159 : multi [] excluded 1024 prefix159 262112
    (opens prefix159) (succProd prefix159) prefix159.prod = true := by decide +kernel
theorem excluded159 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix159 excluded 262112 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified159

def prefix160 : List ℕ := [197887, 131071, 63487, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified160 : multi [(prefix158, 783488)] excluded 1024 prefix160 197888
    (opens prefix160) (succProd prefix160) prefix160.prod = true := by decide +kernel
theorem excluded160 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix160 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded158 context
  ) _ _ _ verified160

def prefix161 : List ℕ := [197887, 63487, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified161 : multi [] excluded 1024 prefix161 197888
    (opens prefix161) (succProd prefix161) prefix161.prod = true := by decide +kernel
theorem excluded161 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix161 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified161

def prefix162 : List ℕ := [262111, 253951, 197887, 131071, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified162 : multi [] excluded 1024 prefix162 262112
    (opens prefix162) (succProd prefix162) prefix162.prod = true := by decide +kernel
theorem excluded162 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix162 excluded 262112 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified162

def prefix163 : List ℕ := [262111, 197887, 131071, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified163 : multi [] excluded 1024 prefix163 262112
    (opens prefix163) (succProd prefix163) prefix163.prod = true := by decide +kernel
theorem excluded163 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix163 excluded 262112 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified163

def prefix164 : List ℕ := [197887, 131071, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified164 : multi [(prefix163, 262112), (prefix162, 262112)] excluded 1024 prefix164 197888
    (opens prefix164) (succProd prefix164) prefix164.prod = true := by decide +kernel
theorem excluded164 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix164 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded163 context
    · exact excluded162 context
  ) _ _ _ verified164

def prefix165 : List ℕ := [253951, 131071, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified165 : multi [] excluded 1024 prefix165 253952
    (opens prefix165) (succProd prefix165) prefix165.prod = true := by decide +kernel
theorem excluded165 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix165 excluded 253952 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified165

def prefix166 : List ℕ := [197887, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified166 : multi [] excluded 1024 prefix166 197888
    (opens prefix166) (succProd prefix166) prefix166.prod = true := by decide +kernel
theorem excluded166 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix166 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified166

def prefix167 : List ℕ := [131071, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified167 : multi [(prefix164, 197888), (prefix165, 253952)] excluded 1024 prefix167 131072
    (opens prefix167) (succProd prefix167) prefix167.prod = true := by decide +kernel
theorem excluded167 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix167 excluded 131072 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded164 context
    · exact excluded165 context
  ) _ _ _ verified167

def prefix168 : List ℕ := [63487, 53593, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified168 : multi [(prefix161, 197888), (prefix159, 262112), (prefix160, 197888)] excluded 1024 prefix168 63488
    (opens prefix168) (succProd prefix168) prefix168.prod = true := by decide +kernel
theorem excluded168 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix168 excluded 63488 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded161 context
    · exact excluded159 context
    · exact excluded160 context
  ) _ _ _ verified168

def prefix169 : List ℕ := [253951, 197887, 131071, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified169 : multi [] excluded 1024 prefix169 253952
    (opens prefix169) (succProd prefix169) prefix169.prod = true := by decide +kernel
theorem excluded169 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix169 excluded 253952 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified169

def prefix170 : List ℕ := [197887, 131071, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified170 : multi [(prefix169, 253952)] excluded 1024 prefix170 197888
    (opens prefix170) (succProd prefix170) prefix170.prod = true := by decide +kernel
theorem excluded170 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix170 excluded 197888 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded169 context
  ) _ _ _ verified170

def prefix171 : List ℕ := [253951, 131071, 8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified171 : multi [] excluded 1024 prefix171 253952
    (opens prefix171) (succProd prefix171) prefix171.prod = true := by decide +kernel
theorem excluded171 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix171 excluded 253952 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified171

def prefix172 : List ℕ := [8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified172 : multi [(prefix170, 197888), (prefix171, 253952)] excluded 1024 prefix172 65529
    (opens prefix172) (succProd prefix172) prefix172.prod = true := by decide +kernel
theorem excluded172 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix172 excluded 65529 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded170 context
    · exact excluded171 context
  ) _ _ _ verified172

def prefix173 : List ℕ := [8191, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified173 : multi [(prefix172, 65529), (prefix168, 63488), (prefix166, 197888), (prefix167, 131072), (prefix156, 131072), (prefix157, 197888)] excluded 1024 prefix173 16383
    (opens prefix173) (succProd prefix173) prefix173.prod = true := by decide +kernel
theorem excluded173 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix173 excluded 16383 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded172 context
    · exact excluded168 context
    · exact excluded166 context
    · exact excluded167 context
    · exact excluded156 context
    · exact excluded157 context
  ) _ _ _ verified173

def prefix174 : List ℕ := [131071, 63487, 53593, 24481, 12241, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified174 : multi [] excluded 1024 prefix174 131072
    (opens prefix174) (succProd prefix174) prefix174.prod = true := by decide +kernel
theorem excluded174 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix174 excluded 131072 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified174

def prefix175 : List ℕ := [53593, 24481, 12241, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified175 : multi [(prefix174, 131072)] excluded 1024 prefix175 53594
    (opens prefix175) (succProd prefix175) prefix175.prod = true := by decide +kernel
theorem excluded175 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix175 excluded 53594 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded174 context
  ) _ _ _ verified175

def prefix176 : List ℕ := [24481, 12241, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified176 : multi [(prefix175, 53594)] excluded 1024 prefix176 24482
    (opens prefix176) (succProd prefix176) prefix176.prod = true := by decide +kernel
theorem excluded176 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix176 excluded 24482 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded175 context
  ) _ _ _ verified176

def prefix177 : List ℕ := [12241, 6121, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified177 : multi [(prefix176, 24482)] excluded 1024 prefix177 12242
    (opens prefix177) (succProd prefix177) prefix177.prod = true := by decide +kernel
theorem excluded177 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix177 excluded 12242 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded176 context
  ) _ _ _ verified177

def prefix178 : List ℕ := [197887, 62983, 16381, 8191, 7873, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified178 : multi [] excluded 1024 prefix178 197888
    (opens prefix178) (succProd prefix178) prefix178.prod = true := by decide +kernel
theorem excluded178 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix178 excluded 197888 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified178

def prefix179 : List ℕ := [62983, 16381, 8191, 7873, 3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified179 : multi [(prefix178, 197888)] excluded 1024 prefix179 62984
    (opens prefix179) (succProd prefix179) prefix179.prod = true := by decide +kernel
theorem excluded179 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix179 excluded 62984 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded178 context
  ) _ _ _ verified179

def prefix180 : List ℕ := [3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified180 : multi [(prefix179, 62984)] excluded 1024 prefix180 6123
    (opens prefix180) (succProd prefix180) prefix180.prod = true := by decide +kernel
theorem excluded180 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix180 excluded 6123 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    · exact excluded179 context
  ) _ _ _ verified180

def prefix181 : List ℕ := [8191, 7933, 3967, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified181 : multi [] excluded 1024 prefix181 8192
    (opens prefix181) (succProd prefix181) prefix181.prod = true := by decide +kernel
theorem excluded181 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix181 excluded 8192 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified181

def prefix182 : List ℕ := [3061, 1531, 383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified182 : multi [(prefix180, 6123), (prefix177, 12242), (prefix173, 16383)] excluded 1024 prefix182 3062
    (opens prefix182) (succProd prefix182) prefix182.prod = true := by decide +kernel
theorem excluded182 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix182 excluded 3062 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded180 context
    · exact excluded177 context
    · exact excluded173 context
  ) _ _ _ verified182

def prefix183 : List ℕ := [383, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified183 : multi [(prefix182, 3062), (prefix181, 8192), (prefix152, 7928)] excluded 1024 prefix183 384
    (opens prefix183) (succProd prefix183) prefix183.prod = true := by decide +kernel
theorem excluded183 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix183 excluded 384 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded182 context
    · exact excluded181 context
    · exact excluded152 context
  ) _ _ _ verified183

def prefix184 : List ℕ := [421, 211, 191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified184 : multi [(prefix149, 744), (prefix150, 843), (prefix46, 16382)] excluded 1024 prefix184 422
    (opens prefix184) (succProd prefix184) prefix184.prod = true := by decide +kernel
theorem excluded184 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix184 excluded 422 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded149 context
    · exact excluded150 context
    · exact excluded46 context
  ) _ _ _ verified184

def prefix185 : List ℕ := [191, 127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified185 : multi [(prefix183, 384), (prefix184, 422)] excluded 1024 prefix185 192
    (opens prefix185) (succProd prefix185) prefix185.prod = true := by decide +kernel
theorem excluded185 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix185 excluded 192 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded183 context
    · exact excluded184 context
  ) _ _ _ verified185

def prefix186 : List ℕ := [127, 53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified186 : multi [(prefix185, 192), (prefix6, 384)] excluded 1024 prefix186 128
    (opens prefix186) (succProd prefix186) prefix186.prod = true := by decide +kernel
theorem excluded186 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix186 excluded 128 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded185 context
    · exact excluded6 context
  ) _ _ _ verified186

def prefix187 : List ℕ := [283, 191, 127, 71, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified187 : multi [] excluded 1024 prefix187 284
    (opens prefix187) (succProd prefix187) prefix187.prod = true := by decide +kernel
theorem excluded187 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix187 excluded 284 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified187

def prefix188 : List ℕ := [127, 71, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified188 : multi [] excluded 1024 prefix188 255
    (opens prefix188) (succProd prefix188) prefix188.prod = true := by decide +kernel
theorem excluded188 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix188 excluded 255 → False :=
  multi_chunk context _ excluded (fun _ _ h => absurd h List.not_mem_nil) _ _ _ verified188

def prefix189 : List ℕ := [71, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified189 : multi [(prefix188, 255), (prefix187, 284)] excluded 1024 prefix189 72
    (opens prefix189) (succProd prefix189) prefix189.prod = true := by decide +kernel
theorem excluded189 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix189 excluded 72 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded188 context
    · exact excluded187 context
  ) _ _ _ verified189

def prefix190 : List ℕ := [53, 31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified190 : multi [(prefix186, 128), (prefix2, 212)] excluded 1024 prefix190 54
    (opens prefix190) (succProd prefix190) prefix190.prod = true := by decide +kernel
theorem excluded190 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix190 excluded 54 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded186 context
    · exact excluded2 context
  ) _ _ _ verified190

def prefix191 : List ℕ := [31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem verified191 : multi [(prefix190, 54), (prefix189, 72)] excluded 1024 prefix191 5
    (opens prefix191) (succProd prefix191) prefix191.prod = true := by decide +kernel
theorem excluded191 {P : Finset ℕ} {m : ℕ} (context : Ctx P m) :
    St P prefix191 excluded 5 → False :=
  multi_chunk context _ excluded (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact excluded190 context
    · exact excluded189 context
  ) _ _ _ verified191

theorem impossible {P : Finset ℕ} {m : ℕ} (context : Ctx P m)
    (state : St P [31, 5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581] [3, 23, 47, 61, 257] 5) : False :=
  excluded191 context state

end With31Without61

end OMA.Thirteen773Frontier

namespace OMA.Thirteen773Frontier

local instance : Cfg := uniformCfg

private def fixedPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581]

theorem solveProfile : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  intro a P large primes fixed no3 no257 parity balance has31 no23 no47 no61
  have context := makeContext large primes no3 balance parity
  have base : ∀ p ∈ fixedPrimes, p ∈ P := by
    intro p h
    change p ∈ [5, 7, 11, 13, 17, 19, 43, 103, 617, 773, 398581] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fixed (by decide)
  apply With31Without61.impossible context
  refine initialState primes no3 ?_ (by decide) ?_
  · intro p h
    change p ∈ 31 :: fixedPrimes at h
    rcases List.mem_cons.mp h with rfl | h
    · exact has31
    · exact base p h
  · intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption

end OMA.Thirteen773Frontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1.H2 :=
  OMA.Thirteen773Frontier.solveProfile
