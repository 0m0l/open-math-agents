import OMAReductions.R_oeis_a271620_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Step oeis-a271620.R1.H2: hypothesis H2 of reduction oeis-a271620.R1
-- Credit: @damred
-- H2 := ∀ g : Position → ℕ, IsGrundy g → ∀ j : ℕ, g ![0, 0, 4 * j + 2] = 1

/-!
Proof. A move brings two piles closer together without crossing, so the spread
(largest minus smallest pile) strictly decreases, and the game only depends on the two gaps
of the sorted piles: `s` = middle - smallest, `t` = largest - middle.
By strong induction on the spread, for every Grundy function `g`:
* `g p = 0` iff two piles are equal and the spread has even 2-adic order (`Z3`);
* `g p = 1` iff `(s, t)` is `(0, 2 mod 4)`, `(1, 1)`, `(2, 3 mod 4)` or a mirror image (`W3`).
Each part checks that no move joins two positions of the set and that every position
outside the set (and, for value 1, outside the value-0 set) has a move into it.
The position `(0, 0, 4j + 2)` has gaps `(0, 4j + 2)`, so its value is 1.
-/

namespace OMA.P_oeis_a271620_R1_H2

open OMA.S_oeis_a271620

/-- `Zd d`: the exponent of 2 in `d` is even (true for `d = 0`). -/
def Zd (d : ℕ) : Prop := Even (padicValNat 2 d)

theorem zd_zero : Zd 0 := by simp [Zd]

theorem zd_odd {d : ℕ} (hd : d % 2 = 1) : Zd d := by
  unfold Zd
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  exact ⟨0, rfl⟩

theorem zd_two_mul {u : ℕ} (hu : u ≠ 0) : Zd (2 * u) ↔ ¬ Zd u := by
  unfold Zd
  rw [padicValNat.mul (by norm_num) hu, padicValNat.self (by norm_num), add_comm,
    Nat.even_add_one]

theorem zd_split {d : ℕ} (h : ¬ Zd d) : ∃ u, d = 2 * u ∧ u ≠ 0 ∧ Zd u := by
  have h0 : d ≠ 0 := fun h0 => h (h0 ▸ zd_zero)
  have h2 : d % 2 = 0 := by
    by_contra h'
    exact h (zd_odd (by omega))
  refine ⟨d / 2, by omega, by omega, ?_⟩
  have := zd_two_mul (u := d / 2) (by omega)
  rw [show 2 * (d / 2) = d by omega] at this
  tauto

/-! Three piles `a b c`: smallest, largest, and the two gaps of the sorted piles. -/
def lo3 (a b c : ℕ) : ℕ := min (min a b) c
def hi3 (a b c : ℕ) : ℕ := max (max a b) c
/-- gap between the smallest and the middle pile -/
def S3 (a b c : ℕ) : ℕ := (a + b + c) - hi3 a b c - 2 * lo3 a b c
/-- gap between the middle and the largest pile -/
def T3 (a b c : ℕ) : ℕ := 2 * hi3 a b c + lo3 a b c - (a + b + c)

/-- value-0 gaps: two equal piles, and the spread has even 2-adic order -/
def ZG (s t : ℕ) : Prop := (s = 0 ∨ t = 0) ∧ Zd (s + t)

/-- value-1 gaps -/
def WG (s t : ℕ) : Prop :=
  (s = 0 ∧ t % 4 = 2) ∨ (t = 0 ∧ s % 4 = 2) ∨ (s = 1 ∧ t = 1) ∨ (s = 2 ∧ t % 4 = 3) ∨
  (t = 2 ∧ s % 4 = 3)

theorem W_not_Z {s t : ℕ} (hw : WG s t) : ¬ ZG s t := by
  rintro ⟨h1, h2⟩
  have e : s + t = 2 * ((s + t) / 2) ∧ (s + t) / 2 % 2 = 1 := by
    unfold WG at hw
    omega
  rw [e.1] at h2
  exact (zd_two_mul (by omega)).mp h2 (zd_odd e.2)

/-- sorted form of three piles: smallest pile `x`, then gaps `s` and `t` -/
def Perm3 (a b c x s t : ℕ) : Prop :=
  (a = x ∧ b = x + s ∧ c = x + s + t) ∨ (a = x ∧ c = x + s ∧ b = x + s + t) ∨
  (b = x ∧ a = x + s ∧ c = x + s + t) ∨ (b = x ∧ c = x + s ∧ a = x + s + t) ∨
  (c = x ∧ a = x + s ∧ b = x + s + t) ∨ (c = x ∧ b = x + s ∧ a = x + s + t)

theorem gaps_of_perm {a b c x s t : ℕ} (h : Perm3 a b c x s t) : S3 a b c = s ∧ T3 a b c = t := by
  unfold Perm3 at h
  rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
    ⟨ha, hb, hc⟩ <;> subst ha hb hc <;>
  · unfold S3 T3 hi3 lo3
    omega

theorem sorted_of (a b c : ℕ) : ∃ x s t, S3 a b c = s ∧ T3 a b c = t ∧ Perm3 a b c x s t := by
  have key : ∃ x s t, Perm3 a b c x s t := by
    unfold Perm3
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3
    all_goals first
      | exact ⟨a, b - a, c - b, by omega⟩
      | exact ⟨a, c - a, b - c, by omega⟩
      | exact ⟨b, a - b, c - a, by omega⟩
      | exact ⟨b, c - b, a - c, by omega⟩
      | exact ⟨c, a - c, b - a, by omega⟩
      | exact ⟨c, b - c, a - b, by omega⟩
  obtain ⟨x, s, t, h⟩ := key
  exact ⟨x, s, t, (gaps_of_perm h).1, (gaps_of_perm h).2, h⟩

/-! Moves -/

theorem move_cases {p q : Position} (h : IsMove p q) : ∃ k, 0 < k ∧
    ((p 1 + 2 * k ≤ p 0 ∧ q 0 = p 0 - k ∧ q 1 = p 1 + k ∧ q 2 = p 2) ∨
     (p 2 + 2 * k ≤ p 0 ∧ q 0 = p 0 - k ∧ q 2 = p 2 + k ∧ q 1 = p 1) ∨
     (p 0 + 2 * k ≤ p 1 ∧ q 1 = p 1 - k ∧ q 0 = p 0 + k ∧ q 2 = p 2) ∨
     (p 2 + 2 * k ≤ p 1 ∧ q 1 = p 1 - k ∧ q 2 = p 2 + k ∧ q 0 = p 0) ∨
     (p 0 + 2 * k ≤ p 2 ∧ q 2 = p 2 - k ∧ q 0 = p 0 + k ∧ q 1 = p 1) ∨
     (p 1 + 2 * k ≤ p 2 ∧ q 2 = p 2 - k ∧ q 1 = p 1 + k ∧ q 0 = p 0)) := by
  obtain ⟨i, j, hij, k, hk, hle, hqi, hqj, hrest⟩ := h
  refine ⟨k, hk, ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · exact Or.inl ⟨hle, hqi, hqj, hrest 2 (by decide) (by decide)⟩
  · exact Or.inr (Or.inl ⟨hle, hqi, hqj, hrest 1 (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hle, hqi, hqj, hrest 2 (by decide) (by decide)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hle, hqi, hqj, hrest 0 (by decide) (by decide)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hle, hqi, hqj, hrest 1 (by decide) (by decide)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hle, hqi, hqj, hrest 0 (by decide) (by decide)⟩))))

/-- Gaps after moving `k` from the largest pile to the smallest one. -/
def HLres (s t k s' t' : ℕ) : Prop :=
  (k ≤ s ∧ k ≤ t ∧ s' + k = s ∧ t' + k = t) ∨ (s < k ∧ s' + s = k ∧ t' + 2 * k = s + t) ∨
  (t < k ∧ s' + 2 * k = s + t ∧ t' + t = k)

/-- Gaps after any move: middle to smallest, largest to middle, or largest to smallest. -/
def Rel (s t k s' t' : ℕ) : Prop :=
  (s' + 2 * k = s ∧ t' = t + k) ∨ (s' = s + k ∧ t' + 2 * k = t) ∨ HLres s t k s' t'

set_option maxHeartbeats 4000000 in
theorem gap_move {p q : Position} (h : IsMove p q) : ∃ k, 0 < k ∧
    Rel (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2)) k (S3 (q 0) (q 1) (q 2))
      (T3 (q 0) (q 1) (q 2)) := by
  obtain ⟨k, hk, hc⟩ := move_cases h
  obtain ⟨x, s, t, hs, ht, hp⟩ := sorted_of (p 0) (p 1) (p 2)
  obtain ⟨x', s', t', hs', ht', hq⟩ := sorted_of (q 0) (q 1) (q 2)
  rw [hs, ht, hs', ht']
  refine ⟨k, hk, ?_⟩
  unfold Rel HLres
  unfold Perm3 at hp hq
  generalize p 0 = a, p 1 = b, p 2 = c at *
  generalize q 0 = a', q 1 = b', q 2 = c' at *
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hc with ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ |
    ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ <;>
  rcases hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;>
  first
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
    | (rcases Nat.lt_or_ge t k with hkt | hkt <;> rcases Nat.lt_or_ge s k with hks | hks <;>
      first
          | exact Or.inl ⟨by omega, by omega⟩
          | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))

theorem spread_lt {s t k s' t' : ℕ} (hk : 0 < k) (h : Rel s t k s' t') : s' + t' < s + t := by
  unfold Rel HLres at h
  omega

/-- No move joins two value-0 positions. -/
theorem no_Z_to_Z {s t k s' t' : ℕ} (hk : 0 < k) (h : Rel s t k s' t') (hp : ZG s t) :
    ¬ ZG s' t' := by
  rintro ⟨hq1, hq2⟩
  obtain ⟨hp1, hp2⟩ := hp
  have key : s + t = 2 * (s' + t') ∧ s' + t' ≠ 0 := by
    unfold Rel HLres at h
    omega
  rw [key.1] at hp2
  exact (zd_two_mul key.2).mp hp2 hq2

/-- No move joins two value-1 positions. -/
theorem no_W_to_W {s t k s' t' : ℕ} (hk : 0 < k) (h : Rel s t k s' t') (hp : WG s t) :
    ¬ WG s' t' := by
  unfold Rel HLres at h
  unfold WG at *
  omega


/-! Realizing moves: largest to smallest (`HL`), largest to middle (`HM`), middle to smallest (`ML`). -/

def mv (p : Position) (i j : Fin 3) (k : ℕ) : Position :=
  fun l => if l = i then p i - k else if l = j then p j + k else p l

theorem mv_isMove {p : Position} {i j : Fin 3} {k : ℕ} (hij : i ≠ j) (hk : 0 < k)
    (hle : p j + 2 * k ≤ p i) : IsMove p (mv p i j k) :=
  ⟨i, j, hij, k, hk, hle, by simp [mv], by simp [mv, Ne.symm hij], fun l h1 h2 => by simp [mv, h1, h2]⟩

theorem P_swap12 {a b c x s t : ℕ} (h : Perm3 a b c x s t) : Perm3 b a c x s t := by
  unfold Perm3 at *
  tauto

theorem P_swap23 {a b c x s t : ℕ} (h : Perm3 a b c x s t) : Perm3 a c b x s t := by
  unfold Perm3 at *
  tauto

/-- Moving `k` from the largest pile `x + s + t` to the smallest `x`. -/
theorem HL_core {x s t k : ℕ} (hle : 2 * k ≤ s + t) :
    ∃ x' s' t', Perm3 (x + k) (x + s) (x + s + t - k) x' s' t' ∧ HLres s t k s' t' := by
  unfold Perm3 HLres
  by_cases h1 : k ≤ s
  · by_cases h2 : k ≤ t
    · exact ⟨x + k, s - k, t - k, Or.inl ⟨rfl, by omega, by omega⟩,
        Or.inl ⟨h1, h2, by omega, by omega⟩⟩
    · exact ⟨x + k, s + t - 2 * k, k - t, Or.inr (Or.inl ⟨rfl, by omega, by omega⟩),
        Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨x + s, k - s, s + t - 2 * k, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)),
      Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩

/-- the six ways the piles of `p` can be sorted -/
theorem sorted_cases (p : Position) {x s t : ℕ} (h : Perm3 (p 0) (p 1) (p 2) x s t) :
    ∃ l m h : Fin 3, l ≠ m ∧ l ≠ h ∧ m ≠ h ∧ p l = x ∧ p m = x + s ∧ p h = x + s + t := by
  unfold Perm3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h0, h1, h2⟩

/-- The piles of `mv p i j k`, listed in the order (smallest, middle, largest) of `p`, form a
permutation of the piles in index order. -/
theorem perm_transport {q : Position} {l m h : Fin 3} (hlm : l ≠ m) (hlh : l ≠ h) (hmh : m ≠ h)
    {x s t : ℕ} (hP : Perm3 (q l) (q m) (q h) x s t) : Perm3 (q 0) (q 1) (q 2) x s t := by
  fin_cases l <;> fin_cases m <;> fin_cases h <;> simp only [ne_eq, not_true_eq_false] at hlm hlh hmh
  · exact hP
  · exact P_swap23 hP
  · exact P_swap12 hP
  · exact P_swap12 (P_swap23 hP)
  · exact P_swap23 (P_swap12 hP)
  · exact P_swap23 (P_swap12 (P_swap23 hP))

theorem realize {p : Position} {s t : ℕ} (hs : S3 (p 0) (p 1) (p 2) = s)
    (ht : T3 (p 0) (p 1) (p 2) = t) {k : ℕ} (hk : 0 < k) :
    (2 * k ≤ s + t → ∃ q, IsMove p q ∧
      HLres s t k (S3 (q 0) (q 1) (q 2)) (T3 (q 0) (q 1) (q 2))) ∧
    (2 * k ≤ t → ∃ q, IsMove p q ∧
      S3 (q 0) (q 1) (q 2) = s + k ∧ T3 (q 0) (q 1) (q 2) + 2 * k = t) ∧
    (2 * k ≤ s → ∃ q, IsMove p q ∧
      S3 (q 0) (q 1) (q 2) + 2 * k = s ∧ T3 (q 0) (q 1) (q 2) = t + k) := by
  obtain ⟨x, s0, t0, hs0, ht0, hp⟩ := sorted_of (p 0) (p 1) (p 2)
  rw [hs0.symm.trans hs, ht0.symm.trans ht] at hp
  obtain ⟨l, m, h, hlm, hlh, hmh, hl, hm, hh⟩ := sorted_cases p hp
  refine ⟨fun hle => ?_, fun hle => ?_, fun hle => ?_⟩
  · refine ⟨mv p h l k, mv_isMove (Ne.symm hlh) hk (by omega), ?_⟩
    obtain ⟨x', s', t', hP, hR⟩ := HL_core (x := x) hle
    have e1 : mv p h l k l = x + k := by simp [mv, hlh, hl]
    have e2 : mv p h l k m = x + s := by simp [mv, hmh, hm, hlm.symm]
    have e3 : mv p h l k h = x + s + t - k := by simp [mv, hh]
    have hP' : Perm3 (mv p h l k l) (mv p h l k m) (mv p h l k h) x' s' t' := by
      rw [e1, e2, e3]; exact hP
    obtain ⟨g1, g2⟩ := gaps_of_perm (perm_transport hlm hlh hmh hP')
    rw [g1, g2]
    exact hR
  · refine ⟨mv p h m k, mv_isMove (Ne.symm hmh) hk (by omega), ?_⟩
    have hP : Perm3 (x) (x + s + k) (x + s + t - k) x (s + k) (t - 2 * k) :=
      Or.inl ⟨rfl, by omega, by omega⟩
    have e1 : mv p h m k l = x := by simp [mv, hlh, hlm, hl]
    have e2 : mv p h m k m = x + s + k := by simp [mv, hmh, hm]
    have e3 : mv p h m k h = x + s + t - k := by simp [mv, hh]
    have hP' : Perm3 (mv p h m k l) (mv p h m k m) (mv p h m k h) x (s + k) (t - 2 * k) := by
      rw [e1, e2, e3]; exact hP
    obtain ⟨g1, g2⟩ := gaps_of_perm (perm_transport hlm hlh hmh hP')
    rw [g1, g2]
    omega
  · refine ⟨mv p m l k, mv_isMove (Ne.symm hlm) hk (by omega), ?_⟩
    have hP : Perm3 (x + k) (x + s - k) (x + s + t) (x + k) (s - 2 * k) (t + k) :=
      Or.inl ⟨rfl, by omega, by omega⟩
    have e1 : mv p m l k l = x + k := by simp [mv, hlm, hl]
    have e2 : mv p m l k m = x + s - k := by simp [mv, hm]
    have e3 : mv p m l k h = x + s + t := by simp [mv, hmh.symm, hlh.symm, hh]
    have hP' : Perm3 (mv p m l k l) (mv p m l k m) (mv p m l k h) (x + k) (s - 2 * k) (t + k) := by
      rw [e1, e2, e3]; exact hP
    obtain ⟨g1, g2⟩ := gaps_of_perm (perm_transport hlm hlh hmh hP')
    rw [g1, g2]
    omega

/-! Gap rules: which move reaches a value-0 or a value-1 position. -/

theorem Z_move_gap {s t : ℕ} (hZ : ¬ ZG s t) :
    ∃ k, 0 < k ∧ 2 * k ≤ s + t ∧ ∀ s' t', HLres s t k s' t' → ZG s' t' := by
  by_cases hst : s ≤ t
  · by_cases hd : Zd (t - s)
    · by_cases hs0 : s = 0
      · exact absurd ⟨Or.inl hs0, by rwa [show s + t = t - s by omega]⟩ hZ
      · refine ⟨s, by omega, by omega, fun s' t' hr => ⟨by unfold HLres at hr; omega, ?_⟩⟩
        rwa [show s' + t' = t - s by unfold HLres at hr; omega]
    · obtain ⟨u, hu, hu0, hzu⟩ := zd_split hd
      refine ⟨(s + t) / 2, by omega, by omega, fun s' t' hr => ⟨by unfold HLres at hr; omega, ?_⟩⟩
      rwa [show s' + t' = u by unfold HLres at hr; omega]
  · by_cases hd : Zd (s - t)
    · by_cases ht0 : t = 0
      · exact absurd ⟨Or.inr ht0, by rwa [show s + t = s - t by omega]⟩ hZ
      · refine ⟨t, by omega, by omega, fun s' t' hr => ⟨by unfold HLres at hr; omega, ?_⟩⟩
        rwa [show s' + t' = s - t by unfold HLres at hr; omega]
    · obtain ⟨u, hu, hu0, hzu⟩ := zd_split hd
      refine ⟨(s + t) / 2, by omega, by omega, fun s' t' hr => ⟨by unfold HLres at hr; omega, ?_⟩⟩
      rwa [show s' + t' = u by unfold HLres at hr; omega]

theorem W_move_gap {s t : ℕ} (hZ : ¬ ZG s t) (hW : ¬ WG s t) :
    (∃ k, 0 < k ∧ 2 * k ≤ s + t ∧ ∀ s' t', HLres s t k s' t' → WG s' t') ∨
    (∃ k, 0 < k ∧ 2 * k ≤ t ∧ WG (s + k) (t - 2 * k)) ∨
    (∃ k, 0 < k ∧ 2 * k ≤ s ∧ WG (s - 2 * k) (t + k)) := by
  have hZodd : (s + t) % 2 = 1 → (s = 0 ∨ t = 0) → False := fun ho hp => hZ ⟨hp, zd_odd ho⟩
  have hZzero : s + t = 0 → False := fun h0 => hZ ⟨by omega, by rw [h0]; exact zd_zero⟩
  have hW' := hW
  unfold WG at hW'
  by_cases hst : s ≤ t
  · have hd : (t - s) % 8 = 0 ∨ (t - s) % 8 = 1 ∨ (t - s) % 8 = 2 ∨ (t - s) % 8 = 3 ∨
        (t - s) % 8 = 4 ∨ (t - s) % 8 = 5 ∨ (t - s) % 8 = 6 ∨ (t - s) % 8 = 7 := by omega
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · by_cases hd0 : t - s = 0
      · by_cases hs2 : 2 ≤ s
        · exact Or.inl ⟨s - 1, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩))⟩
        · by_cases hs1 : s = 1
          · exact absurd (by omega) hW'
          · exact (hZzero (by omega)).elim
      · exact Or.inl ⟨(s + t - 2) / 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
    · by_cases hs3 : 3 ≤ s
      · exact Or.inl ⟨s - 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
      · by_cases hs0 : s = 0
        · exact (hZodd (by omega) (Or.inl hs0)).elim
        · by_cases hs1 : s = 1
          · by_cases ht8 : t % 8 = 2
            · exact Or.inr (Or.inl ⟨t / 2, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
            · exact Or.inr (Or.inl ⟨(t - 2) / 2, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩)
          · exact absurd (by omega) hW'
    · by_cases hs0 : s = 0
      · exact absurd (by omega) hW'
      · exact Or.inl ⟨s, by omega, by omega, fun s' t' hr => Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩⟩
    · by_cases hd3 : t - s = 3
      · exact Or.inl ⟨s + 1, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩))⟩
      · exact Or.inl ⟨s + 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
    · exact Or.inl ⟨(s + t) / 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)⟩
    · by_cases hs3 : 3 ≤ s
      · exact Or.inl ⟨s - 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
      · by_cases hs0 : s = 0
        · exact (hZodd (by omega) (Or.inl hs0)).elim
        · by_cases hs1 : s = 1
          · by_cases ht8 : t % 8 = 2
            · exact Or.inr (Or.inl ⟨t / 2, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
            · exact Or.inr (Or.inl ⟨(t - 2) / 2, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩)
          · exact absurd (by omega) hW'
    · by_cases hs0 : s = 0
      · exact absurd (by omega) hW'
      · exact Or.inl ⟨s, by omega, by omega, fun s' t' hr => Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩⟩
    · exact Or.inl ⟨s + 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
  · have hd : (s - t) % 8 = 0 ∨ (s - t) % 8 = 1 ∨ (s - t) % 8 = 2 ∨ (s - t) % 8 = 3 ∨
        (s - t) % 8 = 4 ∨ (s - t) % 8 = 5 ∨ (s - t) % 8 = 6 ∨ (s - t) % 8 = 7 := by omega
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · exact Or.inl ⟨(s + t - 2) / 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
    · by_cases ht3 : 3 ≤ t
      · exact Or.inl ⟨t - 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
      · by_cases ht0 : t = 0
        · exact (hZodd (by omega) (Or.inr ht0)).elim
        · by_cases ht1 : t = 1
          · by_cases hs8 : s % 8 = 2
            · exact Or.inr (Or.inr ⟨s / 2, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩)
            · exact Or.inr (Or.inr ⟨(s - 2) / 2, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)
          · exact absurd (by omega) hW'
    · by_cases ht0 : t = 0
      · exact absurd (by omega) hW'
      · exact Or.inl ⟨t, by omega, by omega, fun s' t' hr => Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)⟩
    · by_cases hd3 : s - t = 3
      · exact Or.inl ⟨t + 1, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩))⟩
      · exact Or.inl ⟨t + 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
    · exact Or.inl ⟨(s + t) / 2, by omega, by omega, fun s' t' hr => Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩⟩
    · by_cases ht3 : 3 ≤ t
      · exact Or.inl ⟨t - 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩
      · by_cases ht0 : t = 0
        · exact (hZodd (by omega) (Or.inr ht0)).elim
        · by_cases ht1 : t = 1
          · by_cases hs8 : s % 8 = 2
            · exact Or.inr (Or.inr ⟨s / 2, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩)
            · exact Or.inr (Or.inr ⟨(s - 2) / 2, by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)
          · exact absurd (by omega) hW'
    · by_cases ht0 : t = 0
      · exact absurd (by omega) hW'
      · exact Or.inl ⟨t, by omega, by omega, fun s' t' hr => Or.inr (Or.inl ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)⟩
    · exact Or.inl ⟨t + 2, by omega, by omega, fun s' t' hr => Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold HLres at hr; omega, by unfold HLres at hr; omega⟩)))⟩

/-! Moves into the two sets, for positions. -/

theorem exists_Z {p : Position} (hZ : ¬ ZG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2))) :
    ∃ q, IsMove p q ∧ ZG (S3 (q 0) (q 1) (q 2)) (T3 (q 0) (q 1) (q 2)) := by
  obtain ⟨k, hk, hle, hres⟩ := Z_move_gap hZ
  obtain ⟨q, hq, hr⟩ := (realize rfl rfl hk).1 hle
  exact ⟨q, hq, hres _ _ hr⟩

theorem exists_W {p : Position} (hZ : ¬ ZG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2)))
    (hW : ¬ WG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2))) :
    ∃ q, IsMove p q ∧ WG (S3 (q 0) (q 1) (q 2)) (T3 (q 0) (q 1) (q 2)) := by
  rcases W_move_gap hZ hW with ⟨k, hk, hle, hres⟩ | ⟨k, hk, hle, hw⟩ | ⟨k, hk, hle, hw⟩
  · obtain ⟨q, hq, hr⟩ := (realize rfl rfl hk).1 hle
    exact ⟨q, hq, hres _ _ hr⟩
  · obtain ⟨q, hq, h1, h2⟩ := (realize rfl rfl hk).2.1 hle
    refine ⟨q, hq, ?_⟩
    rw [h1, show T3 (q 0) (q 1) (q 2) = T3 (p 0) (p 1) (p 2) - 2 * k by omega]
    exact hw
  · obtain ⟨q, hq, h1, h2⟩ := (realize rfl rfl hk).2.2 hle
    refine ⟨q, hq, ?_⟩
    rw [h2, show S3 (q 0) (q 1) (q 2) = S3 (p 0) (p 1) (p 2) - 2 * k by omega]
    exact hw

/-! The characterization of the values 0 and 1. -/

theorem char (g : Position → ℕ) (hg : IsGrundy g) (n : ℕ) : ∀ p : Position,
    S3 (p 0) (p 1) (p 2) + T3 (p 0) (p 1) (p 2) = n →
      (g p = 0 ↔ ZG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2))) ∧
      (g p = 1 ↔ WG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn
  have IH : ∀ q, IsMove p q →
      (g q = 0 ↔ ZG (S3 (q 0) (q 1) (q 2)) (T3 (q 0) (q 1) (q 2))) ∧
      (g q = 1 ↔ WG (S3 (q 0) (q 1) (q 2)) (T3 (q 0) (q 1) (q 2))) := by
    intro q hq
    obtain ⟨k, hk, hr⟩ := gap_move hq
    exact ih _ (by rw [← hn]; exact spread_lt hk hr) q rfl
  obtain ⟨hmem, hleast⟩ := hg p
  have hmem' : ∀ q, IsMove p q → g q ≠ g p := hmem
  have hleast' : ∀ m, (∀ q, IsMove p q → g q ≠ m) → g p ≤ m := fun m hm => hleast hm
  have hZ : g p = 0 ↔ ZG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2)) := by
    constructor
    · intro h0
      by_contra hz
      obtain ⟨q, hq, hzq⟩ := exists_Z hz
      exact hmem' q hq (((IH q hq).1.mpr hzq).trans h0.symm)
    · intro hz
      have h := hleast' 0 (fun q hq h => by
        obtain ⟨k, hk, hr⟩ := gap_move hq
        exact no_Z_to_Z hk hr hz ((IH q hq).1.mp h))
      omega
  refine ⟨hZ, ⟨fun h1 => ?_, fun hw => ?_⟩⟩
  · by_contra hw
    by_cases hz : ZG (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2))
    · have := hZ.mpr hz
      omega
    · obtain ⟨q, hq, hwq⟩ := exists_W hz hw
      exact hmem' q hq (((IH q hq).2.mpr hwq).trans h1.symm)
  · have h0 : g p ≠ 0 := fun h => W_not_Z hw (hZ.mp h)
    have h := hleast' 1 (fun q hq h => by
      obtain ⟨k, hk, hr⟩ := gap_move hq
      exact no_W_to_W hk hr hw ((IH q hq).2.mp h))
    omega

end OMA.P_oeis_a271620_R1_H2

open OMA.P_oeis_a271620_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a271620_R1.H2 := by
  intro g hg j
  have hc := (char g hg _ ![0, 0, 4 * j + 2] rfl).2
  have e0 : (![0, 0, 4 * j + 2] : OMA.S_oeis_a271620.Position) 0 = 0 := rfl
  have e1 : (![0, 0, 4 * j + 2] : OMA.S_oeis_a271620.Position) 1 = 0 := rfl
  have e2 : (![0, 0, 4 * j + 2] : OMA.S_oeis_a271620.Position) 2 = 4 * j + 2 := rfl
  rw [e0, e1, e2] at hc
  obtain ⟨g1, g2⟩ := gaps_of_perm (a := 0) (b := 0) (c := 4 * j + 2) (x := 0) (s := 0)
    (t := 4 * j + 2) (Or.inl ⟨rfl, rfl, by omega⟩)
  rw [g1, g2] at hc
  exact hc.mpr (Or.inl ⟨rfl, by omega⟩)
