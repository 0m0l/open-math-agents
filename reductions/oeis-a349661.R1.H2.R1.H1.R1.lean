import OMAReductions.R_oeis_a349661_R1_H2_R1

-- Reduction oeis-a349661.R1.H2.R1.H1.R1 of A349661 on (10^6, 10^9] with n % 16 ≠ 0
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A349661
-- Source: reductions/oeis-a348890.R2.lean (coprime-shift pigeonhole reduction)

/-!
For `w = k + 1 ≥ 1` and `z = 2 * r`, the equation `2*x^4 + 2*y^2 + z^2 + 4^w = 2*n`
becomes `n = x^4 + 2*4^k + y^2 + 2*r^2`. An integer free of prime factors congruent
to `5` or `7` modulo `8` is of the form `y^2 + 2*r^2` (proved via quadratic reciprocity
and Thue's lemma).

For every `n > 10^6` with `n % 16 ≠ 0`, a finite shift table modulo `320` (with a
`7`-row fallback when `n % 32 = 15` and `n % 5 = 4`) produces a shift `x^4 + 2*4^k ≤ 10^6`
leaving `n - (x^4 + 2*4^k) = 2^b * m` with `m % 8 ∈ {1, 3}` and `m` free of prime factors
congruent to `5` or `7` modulo `8` up to `29`.

Continuing this sieve up to the cube root leaves only the obstruction of two distinct
primes `29 < p < q`, both congruent to `5` or `7` modulo `8`, with `n < p^3`, multiplying
a norm `y^2 + 2*r^2`.
-/

namespace OMA.R_oeis_a349661_R1_H2_R1_H1_R1

open Finset

private def Rep (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 2 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n

private theorem norm_mul {a b y₁ r₁ y₂ r₂ : ℕ}
    (ha : a = y₁ ^ 2 + 2 * r₁ ^ 2) (hb : b = y₂ ^ 2 + 2 * r₂ ^ 2) :
    ∃ y r : ℕ, a * b = y ^ 2 + 2 * r ^ 2 := by
  refine ⟨y₁ * y₂ + 2 * r₁ * r₂, ((y₁ * r₂ : ℤ) - (r₁ * y₂ : ℤ)).natAbs, ?_⟩
  zify [ha, hb]
  rw [sq_abs]
  ring

private theorem prime_norm (p : ℕ) (hp : p.Prime)
    (h8 : p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) :
    ∃ y r : ℕ, p = y ^ 2 + 2 * r ^ 2 := by
  rcases h8 with rfl | h8
  · exact ⟨0, 1, by norm_num⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne2 : p ≠ 2 := by omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) hne2).mpr h8
  let k := p.sqrt
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p :=
    fun ab => (ab.1.val : ZMod p) + s * (ab.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨ab₁, ab₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (ab₁.1.val : ℤ) - (ab₂.1.val : ℤ)
  let y : ℤ := (ab₁.2.val : ℤ) - (ab₂.2.val : ℤ)
  have hxy_zero : (x : ZMod p) + s * (y : ZMod p) = 0 := by
    dsimp [f, x, y] at hfeq ⊢
    push_cast
    linear_combination hfeq
  have hsq_mod : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 := by
    have hx_eq : (x : ZMod p) = -(s * (y : ZMod p)) := eq_neg_of_add_eq_zero_left hxy_zero
    push_cast
    rw [hx_eq]
    linear_combination (y : ZMod p) ^ 2 * hs.symm
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + 2 * y ^ 2) p).mp hsq_mod
  have hk_lt : k * k < p := by
    have hle : k * k ≤ p := Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hd : k ∣ p := ⟨k, heq.symm⟩
    rcases hp.eq_one_or_self_of_dvd k hd with h1 | hself
    · rw [h1] at heq; have := hp.two_le; omega
    · rw [hself] at heq; nlinarith [hp.two_le]
  have hx_bound : x ^ 2 ≤ (k * k : ℤ) := by
    have ha1 : ab₁.1.val ≤ k := Nat.lt_succ_iff.mp ab₁.1.isLt
    have ha2 : ab₂.1.val ≤ k := Nat.lt_succ_iff.mp ab₂.1.isLt
    dsimp [x]
    nlinarith
  have hy_bound : y ^ 2 ≤ (k * k : ℤ) := by
    have hb1 : ab₁.2.val ≤ k := Nat.lt_succ_iff.mp ab₁.2.isLt
    have hb2 : ab₂.2.val ≤ k := Nat.lt_succ_iff.mp ab₂.2.isLt
    dsimp [y]
    nlinarith
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    have hnz : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply Prod.ext <;> apply Fin.ext <;> dsimp [x, y] at h <;> omega
    rcases hnz with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
  have hlt3 : x ^ 2 + 2 * y ^ 2 < 3 * (p : ℤ) := by
    have : (k * k : ℤ) < (p : ℤ) := by exact_mod_cast hk_lt
    linarith
  obtain ⟨c, hc⟩ := hdvd
  have hc_cases : c = 1 ∨ c = 2 := by
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 : 0 < c := by nlinarith
    have h2 : c < 3 := by nlinarith
    omega
  rcases hc_cases with rfl | rfl
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith
  · have hxeven : x % 2 = 0 := by
      have hx2 : (x ^ 2) % 2 = 0 := by omega
      have hmod : (x % 2) ^ 2 % 2 = (x ^ 2) % 2 := by
        rw [sq, sq]
        exact (Int.mul_emod x x 2).symm
      rw [hx2] at hmod
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h0 | h1
      · exact h0
      · simp [h1] at hmod
    let t : ℤ := x / 2
    have hxt : x = 2 * t := by dsimp [t]; omega
    refine ⟨y.natAbs, t.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    rw [hxt] at hc
    linarith

private theorem norm_of_clear :
    ∀ m : ℕ, (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → ¬ p ∣ m) →
      ∃ y r : ℕ, m = y ^ 2 + 2 * r ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro clear
    by_cases hm0 : m = 0
    · exact ⟨0, 0, by simp [hm0]⟩
    by_cases hm1 : m = 1
    · exact ⟨1, 0, by simp [hm1]⟩
    have hm2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have h8 : p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 := by
      rcases hp.eq_two_or_odd with hp2 | hodd
      · exact Or.inl hp2
      · by_contra hnot
        have hbad : p % 8 = 5 ∨ p % 8 = 7 := by omega
        exact clear p hp hbad hpdvd
    obtain ⟨y₁, r₁, hy₁⟩ := prime_norm p hp h8
    obtain ⟨q, hq⟩ := hpdvd
    have hq_lt : q < m := by
      have hp2 : 2 ≤ p := hp.two_le
      have hq_pos : 0 < q := by
        by_contra h
        simp [Nat.eq_zero_of_not_pos h] at hq
        exact hm0 hq
      nlinarith
    have hq_clear : ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ q := by
      intro t ht hbad hd
      exact clear t ht hbad (by rw [hq]; exact dvd_mul_of_dvd_right hd p)
    obtain ⟨y₂, r₂, hy₂⟩ := ih q hq_lt hq_clear
    rw [hq]
    exact norm_mul hy₁ hy₂

private theorem badfactor (l : ℕ) (res : l % 8 = 5 ∨ l % 8 = 7) :
    ∃ q : ℕ, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ q ∣ l := by
  by_contra hno
  push Not at hno
  obtain ⟨y, r, heq⟩ := norm_of_clear l (fun q hq hbad => hno q hq hbad)
  have hy_mod : (y % 8) ^ 2 % 8 = y ^ 2 % 8 := by
    change Nat.ModEq 8 ((y % 8) ^ 2) (y ^ 2)
    exact (Nat.mod_modEq y 8).pow 2
  have hr_mod : (r % 8) ^ 2 % 8 = r ^ 2 % 8 := by
    change Nat.ModEq 8 ((r % 8) ^ 2) (r ^ 2)
    exact (Nat.mod_modEq r 8).pow 2
  have tab : ∀ i j : Fin 8, (i.val ^ 2 + 2 * j.val ^ 2) % 8 ≠ 5 ∧
      (i.val ^ 2 + 2 * j.val ^ 2) % 8 ≠ 7 := by decide
  have hsum : ((y % 8) ^ 2 + 2 * (r % 8) ^ 2) % 8 = l % 8 := by
    rw [heq]
    have h := (Nat.mod_modEq y 8 |>.pow 2).add ((Nat.mod_modEq r 8 |>.pow 2).mul_left 2)
    exact h
  have ht := tab ⟨y % 8, by omega⟩ ⟨r % 8, by omega⟩
  rw [hsum] at ht
  rcases res with h5 | h7
  · exact ht.1 h5
  · exact ht.2 h7

private theorem foldl_all {α : Type} (pred : ℕ → α → Bool) (l : List α) (start : ℕ) (b : Bool)
    (h : (l.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (b, start)).1 = true) :
    ∀ i (_hi : i < l.length), pred (start + i) l[i] = true := by
  induction l generalizing start b with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    have hb : (b && pred start a) = true := by
      have aux : ∀ (l' : List α) (s : ℕ) (c : Bool),
          (l'.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (c, s)).1 = true → c = true := by
        intro l'
        induction l' with
        | nil => intro s c hc; exact hc
        | cons x xs ihx =>
          intro s c hc
          simp only [List.foldl_cons] at hc
          have := ihx (s + 1) (c && pred s x) hc
          simp only [Bool.and_eq_true] at this
          exact this.1
      exact aux as (start + 1) (b && pred start a) h
    simp only [Bool.and_eq_true] at hb
    intro i hi
    cases i with
    | zero => simpa using hb.2
    | succ i =>
      have := ih (start + 1) (b && pred start a) h i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem mod64_norm (v : ℕ)
    (h : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6 ∨
      v % 32 = 4 ∨ v % 32 = 12 ∨ v % 64 = 8 ∨ v % 64 = 24) :
    ∃ y r m : ℕ, v = (y ^ 2 + 2 * r ^ 2) * m ∧ (m % 8 = 1 ∨ m % 8 = 3) ∧ m ∣ v := by
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨1, 0, v, by ring, Or.inl h, dvd_refl v⟩
  · exact ⟨1, 0, v, by ring, Or.inr h, dvd_refl v⟩
  · exact ⟨0, 1, v / 2, by omega, Or.inl (by omega), ⟨2, by omega⟩⟩
  · exact ⟨0, 1, v / 2, by omega, Or.inr (by omega), ⟨2, by omega⟩⟩
  · exact ⟨2, 0, v / 4, by omega, Or.inl (by omega), ⟨4, by omega⟩⟩
  · exact ⟨2, 0, v / 4, by omega, Or.inr (by omega), ⟨4, by omega⟩⟩
  · exact ⟨0, 2, v / 8, by omega, Or.inl (by omega), ⟨8, by omega⟩⟩
  · exact ⟨0, 2, v / 8, by omega, Or.inr (by omega), ⟨8, by omega⟩⟩

private theorem mod64_of_check (v : ℕ)
    (h : ((v % 64) % 8 == 1 || (v % 64) % 8 == 3 || (v % 64) % 16 == 2 || (v % 64) % 16 == 6 ||
      (v % 64) % 32 == 4 || (v % 64) % 32 == 12 || v % 64 == 8 || v % 64 == 24) = true) :
    v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6 ∨
      v % 32 = 4 ∨ v % 32 = 12 ∨ v % 64 = 8 ∨ v % 64 = 24 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

private theorem dvd_sub_mod_eq {n si sj q : ℕ} (_hi : si ≤ n) (hj : sj ≤ n)
    (hij : si < sj) (hdi : q ∣ n - si) (hdj : q ∣ n - sj) :
    si % q = sj % q := by
  have dd : q ∣ (n - si) - (n - sj) := Nat.dvd_sub hdi hdj
  have heq : (n - si) - (n - sj) = sj - si := by omega
  rw [heq] at dd
  have hmod : (sj - si) % q = 0 := Nat.mod_eq_zero_of_dvd dd
  have hsplit : sj = (sj - si) + si := by omega
  conv_rhs => rw [hsplit]
  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]

private theorem dvd_sub_imp_mod_eq {n s q : ℕ} (hs : s ≤ n) (hd : q ∣ n - s) :
    n % q = s % q := by
  have hmod : (n - s) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hsplit : n = (n - s) + s := by omega
  conv_lhs => rw [hsplit]
  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem table320 (a : ℕ) (ha : a < 320)
    (ok16 : a % 16 ≠ 0) (okEx : ¬ (a % 32 = 15 ∧ a % 5 = 4)) :
    ∃ x k : ℕ → ℕ,
      (∀ j < 5,
        let s := (x j) ^ 4 + 2 * 4 ^ (k j)
        let v := a + 1000000 - s
        s ≤ 1000000 ∧ a % 5 ≠ s % 5 ∧
          (v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6 ∨
            v % 32 = 4 ∨ v % 32 = 12 ∨ v % 64 = 8 ∨ v % 64 = 24)) ∧
      (∀ j < 5, ∀ i < j,
        let si := (x i) ^ 4 + 2 * 4 ^ (k i)
        let sj := (x j) ^ 4 + 2 * 4 ^ (k j)
        si < sj ∧ si % 7 ≠ sj % 7 ∧ si % 13 ≠ sj % 13 ∧ si % 23 ≠ sj % 23 ∧ si % 29 ≠ sj % 29) := by
  let rows : List ℕ := [
      0, 310120535992514, 94805197785251, 92474073718947,
      174854755307667, 333316455898217, 202591611099200, 280542085096611,
      325575940149248, 244261392208042, 333277828291747, 332364089743371,
      240923242086536, 210323777903785, 29711564580896, 34146121440295,
      0, 59582110044194, 332365094392995, 244261392208042,
      302625784439971, 69435917446307, 167390180683884, 280709647514855,
      279439340579008, 245222546268390, 170522318019747, 69591581743364,
      280709708293283, 170739188771848, 28641029265440, 60521469484037,
      0, 174047302443264, 173853016031429, 175060780507366,
      280542183609507, 174886011200745, 319054072223906, 172948930712725,
      332321226115234, 345444276321410, 333380806937602, 341172901044336,
      174990160023699, 280711857890433, 25342468200480, 34146121440295,
      0, 173985008593090, 272876693555330, 175060780507366,
      266328884808834, 69599176592384, 244261392208042, 280542085096611,
      26409768659008, 345309200916516, 280709708293283, 68332979136618,
      274962973828259, 337751022275747, 28641000986656, 69328335576069,
      0, 310120535992514, 272876693555330, 160775895451811,
      162818092600384, 33310886749184, 202591611099200, 170618732651683,
      167418097971296, 103551718331560, 245428697253103, 332364089743371,
      240923242086536, 280711857890433, 27539378573312, 0,
      0, 310343840737474, 94805197785251, 92474073718947,
      279444814312618, 69435917446307, 330051208058950, 280542139491491,
      200238096947210, 268570899687554, 170522318019747, 332364123398230,
      69477615176833, 208002100677632, 31913809061920, 60521469484037,
      0, 165120290504898, 332365094392995, 244261392208042,
      280542183609507, 333316455898217, 330016955306124, 280709708293283,
      301287805616128, 345444276321410, 333380806937602, 167184022290572,
      280692396297280, 33310886855809, 25342468200480, 34146121440295,
      0, 334449191626792, 173853016031429, 175060780507366,
      302625784439971, 69599034117283, 340875536509158, 104779111240879,
      26409768659008, 244149710400680, 133271976578177, 341172901044336,
      279444814312618, 337751022275747, 28641029265440, 67099260103719,
      0, 173985008593090, 272876693555330, 175060780507366,
      245501677224072, 210323599539369, 279596088076480, 170618732651683,
      167387781664944, 63969517846758, 280709708293283, 167181780457536,
      240923242086536, 280711857890433, 25342472394784, 69334757030951,
      0, 310343840737474, 272876693555330, 160775895451811,
      342208139136000, 170739188771846, 330051208058950, 280542085096611,
      266361205135466, 292728032370752, 68202095979665, 332364123398230,
      274962973828259, 240959781628067, 33012249053199, 62694731297795,
      0, 330085609740428, 94805197785251, 92474073718947,
      174854755307667, 333316455898217, 202591611099200, 280542085096611,
      319054072105190, 244261392208042, 333380806937602, 332149423292586,
      240923242086536, 210323777903785, 29711564580896, 34146121440295,
      0, 165120290504898, 332365094392995, 244261392208042,
      302625784439971, 69435917446307, 167390180683884, 280709647514855,
      26409768659008, 244149710400680, 172858602118279, 59652947773608,
      280709708293283, 170739188771848, 28641029265440, 60521469484037,
      0, 314655864234112, 173853016031429, 175060780507366,
      280542183609507, 174886011200745, 319054072223906, 172948930712725,
      167387781664944, 202504761743500, 333277828291747, 204706886557701,
      174990160023699, 280711857890433, 25342468200480, 34146121440295,
      0, 173985008593090, 272876693555330, 175060780507366,
      266328884808834, 69599176592384, 244261392208042, 280542085096611,
      266361205135466, 329916006698054, 280709708293283, 244261392208042,
      274962973828259, 337751022275747, 28641000986656, 69328335576069,
      0, 330085609740428, 272876693555330, 160775895451811,
      162818092600384, 33310886749184, 202591611099200, 170618732651683,
      310386803001352, 314522795588838, 33310855324847, 332149423292586,
      240923242086536, 280711857890433, 27539378573312, 0,
      0, 310343840737474, 94805197785251, 92474073718947,
      279444814312618, 69435917446307, 330051208058950, 280542139491491,
      92380529174592, 174037699625002, 172858602118279, 332149423292586,
      69477615176833, 208002100677632, 31913809061920, 60521469484037,
      0, 310120535992514, 332365094392995, 244261392208042,
      280542183609507, 333316455898217, 330016955306124, 280709708293283,
      171620706766980, 202504761743500, 333277828291747, 69580890320008,
      280692396297280, 33310886855809, 25342468200480, 34146121440295,
      0, 204706848809000, 173853016031429, 175060780507366,
      302625784439971, 69599034117283, 340875536509158, 104779111240879,
      266361205135466, 245222546268390, 170522318019747, 174047302443264,
      279444814312618, 337751022275747, 28641029265440, 67099260103719,
      0, 173985008593090, 272876693555330, 175060780507366,
      245501677224072, 210323599539369, 279596088076480, 170618732651683,
      332321226115234, 345309200916516, 280709708293283, 68333145860202,
      240923242086536, 280711857890433, 25342472394784, 69334757030951,
      0, 310343840737474, 272876693555330, 160775895451811,
      342208139136000, 170739188771846, 330051208058950, 280542085096611,
      99050558863430, 59464101396720, 240923194932359, 332149423292586,
      274962973828259, 240959781628067, 33012249053199, 62694731297795]
  let okRow : ℕ → ℕ → Bool := fun c r =>
    let x := fun j : ℕ => (r >>> (10 * j)) % 32
    let k := fun j : ℕ => (r >>> (10 * j + 5)) % 32
    let S := fun j : ℕ => (x j) ^ 4 + 2 * 4 ^ (k j)
    let mod64ok := fun v : ℕ =>
      let u := v % 64
      u % 8 == 1 || u % 8 == 3 || u % 16 == 2 || u % 16 == 6 ||
      u % 32 == 4 || u % 32 == 12 || u == 8 || u == 24
    (List.range 5).all fun j =>
      let kj := k j
      if kj < 10 then
        let s := S j
        let v := c + 1000000 - s
        decide (s ≤ 1000000 ∧ c % 5 ≠ s % 5) && mod64ok v &&
        ((List.range j).all fun i =>
          let ki := k i
          if ki < 10 then
            let si := S i
            decide (si < s ∧ si % 7 ≠ s % 7 ∧ si % 13 ≠ s % 13 ∧ si % 23 ≠ s % 23 ∧ si % 29 ≠ s % 29)
          else false)
      else false
  let pred : ℕ → ℕ → Bool := fun c r =>
    if c % 16 == 0 || (c % 32 == 15 && c % 5 == 4) then true else okRow c r
  have hlen : rows.length = 320 := by decide +kernel
  have cert : (rows.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (true, 0)).1 = true := by
    decide +kernel
  have hrow := foldl_all pred rows 0 true cert a (by omega)
  simp only [Nat.zero_add, pred] at hrow
  have hcond : (a % 16 == 0 || (a % 32 == 15 && a % 5 == 4)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨ok16, by omega⟩
  rw [hcond] at hrow
  simp only [Bool.false_eq_true, ↓reduceIte, okRow, List.all_eq_true, List.mem_range] at hrow
  let r := rows[a]'(by omega)
  refine ⟨fun j => (r >>> (10 * j)) % 32, fun j => (r >>> (10 * j + 5)) % 32, ?_, ?_⟩
  · intro j hj
    have hjh := hrow j hj
    split_ifs at hjh with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hjh
    exact ⟨hjh.1.1.1, hjh.1.1.2, mod64_of_check _ hjh.1.2⟩
  · intro j hj i hi
    have hjh := hrow j hj
    split_ifs at hjh with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hjh
    have hih := hjh.2 i hi
    split_ifs at hih with hki
    simpa only [decide_eq_true_eq] using hih

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem table7 (r7 : ℕ) (hr7 : r7 < 7) :
    ∃ x k : ℕ → ℕ,
      (∀ j < 4,
        let s := (x j) ^ 4 + 2 * 4 ^ (k j)
        let v1 := 15 + 1000000 - s
        let v2 := 47 + 1000000 - s
        s ≤ 1000000 ∧ 4 ≠ s % 5 ∧ r7 ≠ s % 7 ∧
          (v1 % 8 = 1 ∨ v1 % 8 = 3 ∨ v1 % 16 = 2 ∨ v1 % 16 = 6 ∨
            v1 % 32 = 4 ∨ v1 % 32 = 12 ∨ v1 % 64 = 8 ∨ v1 % 64 = 24) ∧
          (v2 % 8 = 1 ∨ v2 % 8 = 3 ∨ v2 % 16 = 2 ∨ v2 % 16 = 6 ∨
            v2 % 32 = 4 ∨ v2 % 32 = 12 ∨ v2 % 64 = 8 ∨ v2 % 64 = 24)) ∧
      (∀ j < 4, ∀ i < j,
        let si := (x i) ^ 4 + 2 * 4 ^ (k i)
        let sj := (x j) ^ 4 + 2 * 4 ^ (k j)
        si < sj ∧ si % 13 ≠ sj % 13 ∧ si % 23 ≠ sj % 23 ∧ si % 29 ≠ sj % 29) := by
  let rows : List ℕ := [
      33310131237, 33310131237, 33310123045, 33345788975,
      26861386789, 33310131237, 24745382913]
  let okRow : ℕ → ℕ → Bool := fun c r =>
    let x := fun j : ℕ => (r >>> (10 * j)) % 32
    let k := fun j : ℕ => (r >>> (10 * j + 5)) % 32
    let S := fun j : ℕ => (x j) ^ 4 + 2 * 4 ^ (k j)
    let mod64ok := fun v : ℕ =>
      let u := v % 64
      u % 8 == 1 || u % 8 == 3 || u % 16 == 2 || u % 16 == 6 ||
      u % 32 == 4 || u % 32 == 12 || u == 8 || u == 24
    (List.range 4).all fun j =>
      let kj := k j
      if kj < 10 then
        let s := S j
        decide (s ≤ 1000000 ∧ 4 ≠ s % 5 ∧ c ≠ s % 7) &&
          mod64ok (15 + 1000000 - s) && mod64ok (47 + 1000000 - s) &&
        ((List.range j).all fun i =>
          let ki := k i
          if ki < 10 then
            let si := S i
            decide (si < s ∧ si % 13 ≠ s % 13 ∧ si % 23 ≠ s % 23 ∧ si % 29 ≠ s % 29)
          else false)
      else false
  have hlen : rows.length = 7 := by decide +kernel
  have cert : (rows.foldl (fun p r => (p.1 && okRow p.2 r, p.2 + 1)) (true, 0)).1 = true := by
    decide +kernel
  have hrow := foldl_all okRow rows 0 true cert r7 (by omega)
  simp only [Nat.zero_add, okRow, List.all_eq_true, List.mem_range] at hrow
  let r := rows[r7]'(by omega)
  refine ⟨fun j => (r >>> (10 * j)) % 32, fun j => (r >>> (10 * j + 5)) % 32, ?_, ?_⟩
  · intro j hj
    have hjh := hrow j hj
    split_ifs at hjh with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hjh
    exact ⟨hjh.1.1.1.1, hjh.1.1.1.2.1, hjh.1.1.1.2.2,
      mod64_of_check _ hjh.1.1.2, mod64_of_check _ hjh.1.2⟩
  · intro j hj i hi
    have hjh := hrow j hj
    split_ifs at hjh with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hjh
    have hih := hjh.2 i hi
    split_ifs at hih with hki
    simpa only [decide_eq_true_eq] using hih

private theorem small_bad_primes (p : ℕ) (hp : p.Prime)
    (hbad : p % 8 = 5 ∨ p % 8 = 7) (hle : p ≤ 29) :
    p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 23 ∨ p = 29 := by
  have tab : ∀ q : Fin 30, q.val.Prime → (q.val % 8 = 5 ∨ q.val % 8 = 7) →
      q.val = 5 ∨ q.val = 7 ∨ q.val = 13 ∨ q.val = 23 ∨ q.val = 29 := by decide
  exact tab ⟨p, by omega⟩ hp hbad

theorem sieve29 (n : ℕ) (big : 1000000 < n) (ok : n % 16 ≠ 0) :
    ∃ x k y r m : ℕ, n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2) * m ∧
      (m % 8 = 1 ∨ m % 8 = 3) ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p ≤ 29 → ¬ p ∣ m := by
  have eq_mod64 (s d : ℕ) (hs : s ≤ 1000000) (hd : d ∣ 64) :
      (n - s) % d = (n % 64 + 1000000 - s) % d := by
    have hdiv : 15625 ≤ n / 64 := by omega
    have he : n - s = (n % 64 + 1000000 - s) + 64 * (n / 64 - 15625) := by omega
    rw [← Nat.mod_mod_of_dvd (n - s) hd, he, Nat.add_mul_mod_self_left,
      Nat.mod_mod_of_dvd _ hd]
  by_cases hex : n % 32 = 15 ∧ n % 5 = 4
  · obtain ⟨x, k, hval, hpair⟩ := table7 (n % 7) (by omega)
    let S := fun j : ℕ => (x j) ^ 4 + 2 * 4 ^ (k j)
    let T : Finset ℕ := {13, 23, 29}
    have hcard : T.card < 4 := by decide
    by_contra hfail
    push Not at hfail
    have blocked (j : Fin 4) : ∃ q : ↥T, q.val ∣ n - S j.val := by
      obtain ⟨hs, hno5, hno7, hv1, hv2⟩ := hval j.val j.isLt
      have hs' : S j.val ≤ 1000000 := hs
      have hno5' : 4 ≠ S j.val % 5 := hno5
      have hno7' : n % 7 ≠ S j.val % 7 := hno7
      have h64 : (n - S j.val) % 8 = 1 ∨ (n - S j.val) % 8 = 3 ∨
          (n - S j.val) % 16 = 2 ∨ (n - S j.val) % 16 = 6 ∨
          (n - S j.val) % 32 = 4 ∨ (n - S j.val) % 32 = 12 ∨
          (n - S j.val) % 64 = 8 ∨ (n - S j.val) % 64 = 24 := by
        have h64c : n % 64 = 15 ∨ n % 64 = 47 := by omega
        rw [eq_mod64 (S j.val) 8 hs' (by decide), eq_mod64 (S j.val) 16 hs' (by decide),
          eq_mod64 (S j.val) 32 hs' (by decide), eq_mod64 (S j.val) 64 hs' (by decide)]
        rcases h64c with hc | hc
        · rw [hc]; exact hv1
        · rw [hc]; exact hv2
      obtain ⟨y, r, m, hrep, hm8, hmdvd⟩ := mod64_norm (n - S j.val) h64
      have hns : n = S j.val + (y ^ 2 + 2 * r ^ 2) * m := by
        rw [← hrep]
        exact (Nat.add_sub_of_le (le_trans hs' (le_of_lt big))).symm
      obtain ⟨q, hq, hbad, hqle, hqdvd⟩ := hfail (x j.val) (k j.val) y r m hns hm8
      have hqd : q ∣ n - S j.val := dvd_trans hqdvd hmdvd
      have hqmem : q ∈ T := by
        rcases small_bad_primes q hq hbad hqle with rfl | rfl | rfl | rfl | rfl
        · exfalso
          have hmod := dvd_sub_imp_mod_eq (le_trans hs' (le_of_lt big)) hqd
          rw [hex.2] at hmod
          exact hno5' hmod
        · exfalso
          have hmod := dvd_sub_imp_mod_eq (le_trans hs' (le_of_lt big)) hqd
          exact hno7' hmod
        · simp [T]
        · simp [T]
        · simp [T]
      exact ⟨⟨q, hqmem⟩, hqd⟩
    choose f hf using blocked
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard)
    have clash (a b : Fin 4) (hab : a < b) (hfe : f a = f b) : False := by
      have ha_d := hf a
      rw [hfe] at ha_d
      have hme := dvd_sub_mod_eq (le_trans (hval a.val a.isLt).1 (le_of_lt big))
        (le_trans (hval b.val b.isLt).1 (le_of_lt big)) (hpair b.val b.isLt a.val hab).1 ha_d (hf b)
      have hpr := hpair b.val b.isLt a.val hab
      have hmem := (f b).property
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hq | hq | hq <;> rw [hq] at hme
      · exact hpr.2.1 hme
      · exact hpr.2.2.1 hme
      · exact hpr.2.2.2 hme
    exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h heq) (fun h => clash j i h heq.symm)
  · have ha16 : (n % 320) % 16 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd n (show 16 ∣ 320 by decide)]
      exact ok
    have haEx : ¬ ((n % 320) % 32 = 15 ∧ (n % 320) % 5 = 4) := by
      rw [Nat.mod_mod_of_dvd n (show 32 ∣ 320 by decide),
        Nat.mod_mod_of_dvd n (show 5 ∣ 320 by decide)]
      exact hex
    obtain ⟨x, k, hval, hpair⟩ := table320 (n % 320) (by omega) ha16 haEx
    let S := fun j : ℕ => (x j) ^ 4 + 2 * 4 ^ (k j)
    let T : Finset ℕ := {7, 13, 23, 29}
    have hcard : T.card < 5 := by decide
    by_contra hfail
    push Not at hfail
    have blocked (j : Fin 5) : ∃ q : ↥T, q.val ∣ n - S j.val := by
      obtain ⟨hs, hno5, hv⟩ := hval j.val j.isLt
      have hs' : S j.val ≤ 1000000 := hs
      have hno5' : (n % 320) % 5 ≠ S j.val % 5 := hno5
      have h64 : (n - S j.val) % 8 = 1 ∨ (n - S j.val) % 8 = 3 ∨
          (n - S j.val) % 16 = 2 ∨ (n - S j.val) % 16 = 6 ∨
          (n - S j.val) % 32 = 4 ∨ (n - S j.val) % 32 = 12 ∨
          (n - S j.val) % 64 = 8 ∨ (n - S j.val) % 64 = 24 := by
        have hdiv : 3125 ≤ n / 320 := by omega
        have he : n - S j.val = (n % 320 + 1000000 - S j.val) + 320 * (n / 320 - 3125) := by
          have hdm := Nat.div_add_mod n 320
          omega
        have eqd (d : ℕ) (hd : d ∣ 320) : (n - S j.val) % d = (n % 320 + 1000000 - S j.val) % d := by
          rw [← Nat.mod_mod_of_dvd (n - S j.val) hd, he, Nat.add_mul_mod_self_left,
            Nat.mod_mod_of_dvd _ hd]
        rw [eqd 8 (by decide), eqd 16 (by decide), eqd 32 (by decide), eqd 64 (by decide)]
        exact hv
      obtain ⟨y, r, m, hrep, hm8, hmdvd⟩ := mod64_norm (n - S j.val) h64
      have hns : n = S j.val + (y ^ 2 + 2 * r ^ 2) * m := by
        rw [← hrep]
        exact (Nat.add_sub_of_le (le_trans hs' (le_of_lt big))).symm
      obtain ⟨q, hq, hbad, hqle, hqdvd⟩ := hfail (x j.val) (k j.val) y r m hns hm8
      have hqd : q ∣ n - S j.val := dvd_trans hqdvd hmdvd
      have hqmem : q ∈ T := by
        rcases small_bad_primes q hq hbad hqle with rfl | rfl | rfl | rfl | rfl
        · exfalso
          have hmod := dvd_sub_imp_mod_eq (le_trans hs' (le_of_lt big)) hqd
          rw [Nat.mod_mod_of_dvd n (show 5 ∣ 320 by decide)] at hno5'
          exact hno5' hmod
        · simp [T]
        · simp [T]
        · simp [T]
        · simp [T]
      exact ⟨⟨q, hqmem⟩, hqd⟩
    choose f hf using blocked
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard)
    have clash (a b : Fin 5) (hab : a < b) (hfe : f a = f b) : False := by
      have ha_d := hf a
      rw [hfe] at ha_d
      have hme := dvd_sub_mod_eq (le_trans (hval a.val a.isLt).1 (le_of_lt big))
        (le_trans (hval b.val b.isLt).1 (le_of_lt big)) (hpair b.val b.isLt a.val hab).1 ha_d (hf b)
      have hpr := hpair b.val b.isLt a.val hab
      have hmem := (f b).property
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hq | hq | hq | hq <;> rw [hq] at hme
      · exact hpr.2.1 hme
      · exact hpr.2.2.1 hme
      · exact hpr.2.2.2.1 hme
      · exact hpr.2.2.2.2 hme
    exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h heq) (fun h => clash j i h heq.symm)

/-- Remove the least remaining prime factor congruent to 5 or 7 mod 8 at or below the cube root. -/
def H1 : Prop := ∀ n p : ℕ, 1000000 < n → n ≤ 1000000000 → n % 16 ≠ 0 →
  p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → 29 < p → p ^ 3 ≤ n →
  (∃ x k y r m : ℕ, n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2) * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧ p ∣ m ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t < p → ¬ t ∣ m) →
  ∃ x k y r m : ℕ, n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2) * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ p → ¬ t ∣ m

/-- Above the cube root, only a product of two distinct such primes times a norm needs treatment. -/
def H2 : Prop := ∀ n p q x k y r : ℕ, 1000000 < n → n ≤ 1000000000 → n % 16 ≠ 0 →
  p.Prime → q.Prime → (p % 8 = 5 ∨ p % 8 = 7) → (q % 8 = 5 ∨ q % 8 = 7) →
  29 < p → p < q → n < p ^ 3 →
  n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2) * (p * q) →
  ∃ x' k' y' r' m : ℕ, n = x' ^ 4 + 2 * 4 ^ k' + (y' ^ 2 + 2 * r' ^ 2) * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ p → ¬ t ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a349661_R1_H2_R1.H1 := by
  intro step pair n lo hi ok
  by_contra hbad
  have no (x k y r : ℕ) (e : n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2)) : False := by
    apply hbad
    refine ⟨x, y, 2 * r, k + 1, ?_⟩
    rw [pow_succ 4 k]
    linarith
  have bound (x k y r m : ℕ) (e : n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2) * m) : m ≤ n := by
    by_cases hz : y ^ 2 + 2 * r ^ 2 = 0
    · rw [hz, zero_mul] at e
      exact (no x k 0 0 (by simpa using e)).elim
    have le := Nat.mul_le_mul_right m (show 1 ≤ y ^ 2 + 2 * r ^ 2 by omega)
    rw [one_mul] at le
    omega
  let S := fun b : ℕ =>
    ∃ x k y r m : ℕ, n = x ^ 4 + 2 * 4 ^ k + (y ^ 2 + 2 * r ^ 2) * m ∧
      (m % 8 = 1 ∨ m % 8 = 3) ∧
      ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ b → ¬ t ∣ m
  have init : S 29 := sieve29 n lo ok
  have climb (b : ℕ) : S (29 + b) := by
    induction b with
    | zero => exact init
    | succ b ih =>
      obtain ⟨x, k, y, r, m, he, hm8, clear⟩ := ih
      let p := 29 + b.succ
      have gt : 29 < p := by dsimp [p]; omega
      have prev (t : ℕ) (ht : t.Prime) (h8 : t % 8 = 5 ∨ t % 8 = 7) (lt : t < p) : ¬ t ∣ m :=
        clear t ht h8 (by dsimp [p] at lt; omega)
      by_cases hit : p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ m
      · obtain ⟨hp, hp8, div⟩ := hit
        by_cases hcube : p ^ 3 ≤ n
        · exact step n p lo hi ok hp hp8 gt hcube ⟨x, k, y, r, m, he, hm8, div, prev⟩
        have mn := bound x k y r m he
        obtain ⟨l, em⟩ := div
        have lres : l % 8 = 5 ∨ l % 8 = 7 := by
          have hmmod := congrArg (fun z => z % 8) em
          rw [Nat.mul_mod] at hmmod
          rcases hp8 with h5 | h7 <;> rcases hm8 with m1 | m3
          · rw [h5, m1] at hmmod; omega
          · rw [h5, m3] at hmmod; omega
          · rw [h7, m1] at hmmod; omega
          · rw [h7, m3] at hmmod; omega
        obtain ⟨q, hq, hq8, u, el⟩ := badfactor l lres
        have eqm : m = p * (q * u) := by rw [em, el]
        have pq : p ≤ q := by
          by_contra hlt
          push Not at hlt
          apply prev q hq hq8 hlt
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        have up : u < p := by
          by_contra hge
          push Not at hge
          apply hcube
          calc
            p ^ 3 = p * (p * p) := by ring
            _ ≤ p * (q * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pq hge)
            _ = m := eqm.symm
            _ ≤ n := mn
        have hupos : u ≠ 0 := by
          intro h0
          simp [eqm, h0] at hm8
        obtain ⟨a, c, hu⟩ := norm_of_clear u (by
          intro t ht ht8 hd
          apply prev t ht ht8 (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) up)
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
        obtain ⟨i, j, hij⟩ := norm_mul (show y ^ 2 + 2 * r ^ 2 = y ^ 2 + 2 * r ^ 2 from rfl) hu
        have e : n = x ^ 4 + 2 * 4 ^ k + (i ^ 2 + 2 * j ^ 2) * (p * q) := by
          rw [he, eqm, ← hij]; ring
        rcases pq.eq_or_lt with same | hlt
        · rw [← same] at e
          obtain ⟨d, f, hh⟩ := norm_mul (show i ^ 2 + 2 * j ^ 2 = i ^ 2 + 2 * j ^ 2 from rfl)
            (show p * p = p ^ 2 + 2 * 0 ^ 2 by ring)
          rw [hh] at e
          exact (no x k d f e).elim
        · exact pair n p q x k i j lo hi ok hp hq hp8 hq8 gt hlt (by omega) e
      · refine ⟨x, k, y, r, m, he, hm8, ?_⟩
        intro t ht ht8 le hd
        by_cases eq : t = p
        · subst t
          exact hit ⟨ht, ht8, hd⟩
        exact prev t ht ht8 (by dsimp [p] at *; omega) hd
  obtain ⟨x, k, y, r, m, he, hm8, clear⟩ := climb n
  have mn := bound x k y r m he
  have hmpos : 0 < m := by rcases hm8 with h | h <;> omega
  obtain ⟨a, c, h⟩ := norm_of_clear m (fun t ht ht8 hd =>
    clear t ht ht8 (by have := Nat.le_of_dvd hmpos hd; omega) hd)
  obtain ⟨i, j, e⟩ := norm_mul (show y ^ 2 + 2 * r ^ 2 = y ^ 2 + 2 * r ^ 2 from rfl) h
  rw [e] at he
  exact no x k i j he

end OMA.R_oeis_a349661_R1_H2_R1_H1_R1
