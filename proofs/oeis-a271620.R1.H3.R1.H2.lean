import OMAReductions.R_oeis_a271620_R1_H3_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

-- Credit: @sturdy4days
-- uses note #2515685

/-!
# Localizing Grundy colors in three-pile Sharing Nim

The counting argument follows TheBeems, Left to Solve desk note 2515685 on
oeis-a271620.R1.H3. The deviation graph is described in notes 1219232 and
2515095. For a selected pair of color c and row j > 0, put d = j-1.
Counting endpoints, sums and free vertices in the preceding d slots gives
19*d ≤ 128*c. Together with the small colors this implies j ≤ 7*c.

The gap and color classification lemmas below are adapted from the merged
proofs/oeis-a271620.R1.H2.lean by damred. The proof of localization starts in
the SharingLocal namespace. See also N. B. Ho, arXiv:1506.06961.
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
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (Or.inl (by omega)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    | (rcases Nat.lt_or_ge t k with hkt | hkt <;> rcases Nat.lt_or_ge s k with hks | hks <;>
      first
          | exact Or.inl (by omega)
          | exact Or.inr (Or.inl (by omega))
          | exact Or.inr (Or.inr (Or.inl (by omega)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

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

namespace SharingLocal
open OMA.S_oeis_a271620 OMA.P_oeis_a271620_R1_H2

/-- The absolute deviations of the three piles, after multiplying by three,
are a, b and a+b.  The smaller adjacent gap is (b-a)/3. -/
def Shape (s t a b : ℕ) : Prop :=
  (t = s + a ∧ b = 3*s + a) ∨ (s = t + a ∧ b = 3*t + a)

def Fits (p : Position) (a b : ℕ) : Prop :=
  Shape (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2)) a b

def Valid (a b : ℕ) : Prop := a ≤ b ∧ a % 3 = b % 3

def Earlier (a b u v : ℕ) : Prop := v < b ∨ (v = b ∧ u < a)

def Uses (x a b : ℕ) : Prop := x = a ∨ x = b ∨ x = a + b

def Touch (a b u v : ℕ) : Prop := Uses a u v ∨ Uses b u v ∨ Uses (a+b) u v

theorem valid_shape {s t a b : ℕ} (h : Shape s t a b) : Valid a b := by
  unfold Valid
  unfold Shape at h
  omega

theorem fit_some (p : Position) : ∃ a b, Fits p a b := by
  unfold Fits Shape
  generalize S3 (p 0) (p 1) (p 2) = s
  generalize T3 (p 0) (p 1) (p 2) = t
  by_cases e : s ≤ t
  · exact ⟨t-s,2*s+t,Or.inl ⟨by omega,by omega⟩⟩
  · exact ⟨s-t,s+2*t,Or.inr ⟨by omega,by omega⟩⟩

theorem fit_uniq {p : Position} {a b u v : ℕ} (h : Fits p a b) (k : Fits p u v) :
    a = u ∧ b = v := by
  unfold Fits Shape at h k
  omega

set_option maxHeartbeats 4000000 in
theorem earlier_touch {p q : Position} {a b u v : ℕ} (hp : Fits p a b)
    (hq : Fits q u v) (move : IsMove p q) : Earlier a b u v ∧ Touch a b u v := by
  obtain ⟨k,hk,h⟩ := gap_move move
  unfold Rel HLres at h
  unfold Fits Shape at hp hq
  unfold Earlier Touch Uses
  constructor
  · omega
  · rcases h with h | h | h | h | h <;> rcases hp with h₁ | h₁ <;>
      rcases hq with h₂ | h₂ <;> omega

set_option maxHeartbeats 1000000 in
theorem reverse_rel {s t k s' t' : ℕ} (h : Rel s t k s' t') :
    Rel t s k t' s' := by
  unfold Rel HLres at *
  omega

theorem move_rel {p : Position} {s t k s' t' : ℕ} (hs : S3 (p 0) (p 1) (p 2) = s)
    (ht : T3 (p 0) (p 1) (p 2) = t) (hk : 0 < k) (h : Rel s t k s' t') :
    ∃ q, IsMove p q ∧ S3 (q 0) (q 1) (q 2) = s' ∧ T3 (q 0) (q 1) (q 2) = t' := by
  obtain ⟨big,bm,ms⟩ := realize hs ht hk
  rcases h with h|h|h
  · obtain ⟨q,m,h₁,h₂⟩ := ms (by omega)
    exact ⟨q,m,by omega,by omega⟩
  · obtain ⟨q,m,h₁,h₂⟩ := bm (by omega)
    exact ⟨q,m,by omega,by omega⟩
  · have hc : 2*k ≤ s+t := by unfold HLres at h; omega
    obtain ⟨q,m,hr⟩ := big hc
    unfold HLres at h hr
    exact ⟨q,m,by omega,by omega⟩

set_option maxHeartbeats 1000000 in
theorem rel_sorted {s t a b u v : ℕ} (ht : t=s+a) (hb : b=3*s+a)
    (valid : Valid u v) (earlier : Earlier a b u v) (touch : Touch a b u v) :
    ∃ k s' t', 0 < k ∧ Rel s t k s' t' ∧ Shape s' t' u v := by
  let j := (v-u)/3
  have hv : v = 3*j+u := by unfold Valid at valid; dsimp [j]; omega
  unfold Earlier at earlier
  have straight : Shape j (j+u) u v := Or.inl ⟨rfl,hv⟩
  have reflected : Shape (j+u) j u v := Or.inr ⟨rfl,hv⟩
  unfold Touch Uses at touch
  rcases touch with (h | h | h) | (h | h | h) | (h | h | h)
  · exact ⟨s-j,j,j+u,by omega, Or.inr (Or.inr (Or.inl (by omega))),straight⟩
  · refine ⟨s+j,j,j+u,by omega,Or.inr (Or.inr ?_),straight⟩
    unfold HLres
    omega
  · refine ⟨s+j+u,j+u,j,by omega,Or.inr (Or.inr ?_),reflected⟩
    unfold HLres
    omega
  · omega
  · exact ⟨j-s,j,j+u,by omega,Or.inr (Or.inl (by omega)),straight⟩
  · exact ⟨j+u-s,j+u,j,by omega,Or.inr (Or.inl (by omega)),reflected⟩
  · omega
  · omega
  · exact ⟨(s-j)/2,j,j+u,by omega,Or.inl (by omega),straight⟩

theorem realize_touch {p : Position} {a b u v : ℕ} (hp : Fits p a b)
    (valid : Valid u v) (earlier : Earlier a b u v) (touch : Touch a b u v) :
    ∃ q, IsMove p q ∧ Fits q u v := by
  unfold Fits Shape at hp
  rcases hp with ⟨ht,hb⟩ | ⟨ht,hb⟩
  · obtain ⟨k,s,t,pos,step,h⟩ := rel_sorted ht hb valid earlier touch
    obtain ⟨q,m,hs,ht'⟩ := move_rel (p:=p) rfl rfl pos step
    refine ⟨q,m,?_⟩
    unfold Fits
    rw [hs,ht']
    exact h
  · obtain ⟨k,s,t,pos,step,h⟩ := rel_sorted ht hb valid earlier touch
    obtain ⟨q,m,hs,ht'⟩ := move_rel (p:=p) rfl rfl pos (reverse_rel step)
    refine ⟨q,m,?_⟩
    unfold Fits
    rw [hs,ht']
    exact h.symm

end SharingLocal

namespace SharingLocal
open OMA.S_oeis_a271620 OMA.P_oeis_a271620_R1_H2

theorem same_color {g : Position → ℕ} (hg : IsGrundy g) (n : ℕ) :
    ∀ (p q : Position) (a b : ℕ), Fits p a b → Fits q a b →
      S3 (p 0) (p 1) (p 2) + T3 (p 0) (p 1) (p 2) = n → g p = g q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have le : ∀ (p q : Position) (a b : ℕ), Fits p a b → Fits q a b →
        S3 (p 0) (p 1) (p 2) + T3 (p 0) (p 1) (p 2) = n → g p ≤ g q := by
      intro p q a b fp fq es
      apply (hg p).2
      intro r mr he
      obtain ⟨u,v,fr⟩ := fit_some r
      obtain ⟨hearly,htouch⟩ := earlier_touch fp fr mr
      obtain ⟨r',mr',fr'⟩ := realize_touch fq (valid_shape fr) hearly htouch
      obtain ⟨k,hk,hr⟩ := gap_move mr
      have lt := spread_lt hk hr
      rw [es] at lt
      have same := ih _ lt r r' u v fr fr' rfl
      exact (hg q).1 r' mr' (same.symm.trans he)
    intro p q a b fp fq es
    apply le_antisymm (le p q a b fp fq es)
    refine le q p a b fq fp ?_
    unfold Fits Shape at fp fq
    omega

def rep (a b : ℕ) : Position := ![0, (b-a)/3, a+2*((b-a)/3)]

theorem fit_rep {a b : ℕ} (v : Valid a b) : Fits (rep a b) a b := by
  let j := (b-a)/3
  have ⟨h₁,h₂⟩ := gaps_of_perm (a:=0) (b:=j) (c:=a+2*j) (x:=0) (s:=j)
    (t:=j+a) (Or.inl ⟨rfl,by omega,by omega⟩)
  change Shape (S3 0 j (a+2*j)) (T3 0 j (a+2*j)) a b
  rw [h₁,h₂]
  refine Or.inl ⟨rfl,?_⟩
  dsimp [j]
  unfold Valid at v
  omega

/-- The matching and greedy-coloring properties needed in the counting argument. -/
structure Rules (f : ℕ → ℕ → ℕ) where
  unique : ∀ {a b u v x}, Valid a b → Valid u v → Uses x a b → Uses x u v →
    f a b = f u v → a = u ∧ b = v
  greedy : ∀ {a b c}, Valid a b → c < f a b →
    ∃ u v, Valid u v ∧ f u v = c ∧ Earlier a b u v ∧ Touch a b u v
  positive : ∀ {a b}, Valid a b → a < b → 0 < f a b
  loop : ∀ {a}, 2 ≤ f a a → a % 8 = 0

theorem rules_of_grundy {g : Position → ℕ} (hg : IsGrundy g) :
    Rules (fun a b => g (rep a b)) := by
  have diff {a b u v : ℕ} (h : Valid a b) (h' : Valid u v) (he : Earlier a b u v)
      (touch : Touch a b u v) : g (rep a b) ≠ g (rep u v) := by
    obtain ⟨q,move,fq⟩ := realize_touch (fit_rep h) h' he touch
    intro eq
    exact (hg _).1 q move ((same_color hg _ q _ u v fq (fit_rep h') rfl).trans eq.symm)
  constructor
  · intro a b u v x h h' use use' same
    by_cases early : Earlier a b u v
    · have touch : Touch a b u v := by
        unfold Touch
        rcases use with rfl|rfl|rfl
        · exact Or.inl use'
        · exact Or.inr (Or.inl use')
        · exact Or.inr (Or.inr use')
      exact (diff h h' early touch same).elim
    by_cases early' : Earlier u v a b
    · have touch : Touch u v a b := by
        unfold Touch
        rcases use' with rfl|rfl|rfl
        · exact Or.inl use
        · exact Or.inr (Or.inl use)
        · exact Or.inr (Or.inr use)
      exact (diff h' h early' touch same.symm).elim
    unfold Earlier at early early'
    omega
  · intro a b c h hc
    have ex : ∃ q, IsMove (rep a b) q ∧ g q = c := by
      by_contra no
      exact (Nat.not_le_of_lt hc) ((hg _).2 (fun q m eq => no ⟨q,m,eq⟩))
    obtain ⟨q,m,eq⟩ := ex
    obtain ⟨u,v,fq⟩ := fit_some q
    have v' := valid_shape fq
    exact ⟨u,v,v',(same_color hg _ _ q u v (fit_rep v') fq rfl).trans eq,
      earlier_touch (fit_rep h) fq m⟩
  · intro a b h hab
    have hf := fit_rep h
    have pos := (char g hg _ (rep a b) rfl).1
    change 0 < g (rep a b)
    apply Nat.pos_of_ne_zero
    intro zero
    have z := (pos.mp zero).1
    unfold Fits Shape at hf
    omega
  · intro a h
    change 2 ≤ g (rep a a) at h
    have ch := char g hg _ (rep a a) rfl
    have hf := fit_rep (a:=a) (b:=a) ⟨le_rfl,rfl⟩
    have prod : S3 (rep a a 0) (rep a a 1) (rep a a 2) +
        T3 (rep a a 0) (rep a a 1) (rep a a 2) = a := by
      unfold Fits Shape at hf
      omega
    have z : ¬ Zd a := by
      intro yes
      have := ch.1.mpr ⟨by unfold Fits Shape at hf; omega,prod.symm ▸ yes⟩
      omega
    have w : a % 4 ≠ 2 := by
      intro ha
      have := ch.2.mpr (by unfold Fits Shape at hf; unfold WG; omega)
      omega
    obtain ⟨u,hu,nu,zu⟩ := zd_split z
    by_contra bad
    have ue : u = 2 * (u / 2) := by omega
    have zo := zd_odd (d:=u/2) (by omega)
    rw [ue] at zu
    exact (zd_two_mul (by omega)).mp zu zo

end SharingLocal

namespace SharingLocal
open Finset
open scoped Classical

theorem count_rel {s t : Finset ℕ} (R : ℕ → ℕ → Prop)
    (ex : ∀ x ∈ s, ∃ y ∈ t, R x y)
    (inj : ∀ ⦃x x' y⦄, R x y → R x' y → x = x') : s.card ≤ t.card := by
  let f : s → t := fun x => ⟨(ex x x.2).choose,(ex x x.2).choose_spec.1⟩
  have hf (x : s) : R x (f x) := (ex x x.2).choose_spec.2
  apply card_le_card_of_injective (f:=f)
  intro x x' e
  have h := hf x
  rw [e] at h
  exact Subtype.ext (inj h (hf x'))

theorem card_cut (s t : Finset ℕ) : s.card ≤ (s \ t).card + t.card := by
  rw [card_sdiff_add_card]
  exact card_le_card subset_union_left

theorem card_partition {s t : Finset ℕ} (h : t ⊆ s) :
    (s \ t).card + t.card = s.card := card_sdiff_add_card_eq_card h

def band (x t : ℕ) : Finset ℕ := (Ioc x t).filter fun y => y % 3 = x % 3

theorem band_spec {x t y : ℕ} (h : y ∈ band x t) : x < y ∧ y ≤ t ∧ y % 3 = x % 3 := by
  simpa only [band,mem_filter,mem_Ioc,and_assoc] using h

theorem band_intro {x t y : ℕ} (lo : x < y) (hi : y ≤ t) (m : y % 3 = x % 3) :
    y ∈ band x t := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,m⟩

variable {f : ℕ → ℕ → ℕ} {c x t : ℕ}

def Chosen (f : ℕ → ℕ → ℕ) (c a b : ℕ) : Prop := Valid a b ∧ f a b = c

def Free (f : ℕ → ℕ → ℕ) (c t z : ℕ) : Prop :=
  ∀ a b, Chosen f c a b → b ≤ t → ¬ Uses z a b

noncomputable def available (f : ℕ → ℕ → ℕ) (c t r : ℕ) : Finset ℕ :=
  (range (t+1)).filter fun z => z % 3 = r % 3 ∧ Free f c t z

/-- A visible vertex is free or occurs as an endpoint of a pair inside the band. -/
noncomputable def visible (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  (band x t).filter fun y =>
    ∀ u v, Chosen f c u v → v ≤ t → Uses y u v → x < u ∧ (y=u ∨ y=v)

noncomputable def starts (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  (visible f c x t).filter fun u => ∃ v, Chosen f c u v ∧ v ≤ t

noncomputable def smaller (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  (band x t).filter fun y => f x y < c

theorem match_unique (r : Rules f) {a b u v z : ℕ} (h : Chosen f c a b)
    (h' : Chosen f c u v) (l : Uses z a b) (l' : Uses z u v) :
    a = u ∧ b = v := r.unique h.1 h'.1 l l' (h.2.trans h'.2.symm)

theorem vis_end (r : Rules f) {a b z : ℕ} (h : Chosen f c a b)
    (lo : x < a) (hi : b ≤ t) (m : a % 3 = x % 3) (zab : z=a ∨ z=b) :
    z ∈ visible f c x t := by
  obtain ⟨ab,mod⟩ := h.1
  refine mem_filter.mpr ⟨band_intro (by omega) (by omega) (by omega),?_⟩
  intro u v h' _ hit
  obtain ⟨rfl,rfl⟩ := match_unique r h h' (z:=z) (by unfold Uses; omega) hit
  exact ⟨lo,zab⟩

theorem small_bound (r : Rules f) (pc : 0 < c) : (smaller f c x t).card + 1 ≤ c := by
  have bd : (smaller f c x t).card ≤ (Ico 1 c).card := by
    apply card_le_card_of_injOn (f x)
    · intro y hy
      obtain ⟨m,h⟩ := mem_filter.mp hy
      obtain ⟨lo,_,mod⟩ := band_spec m
      exact mem_Ico.mpr ⟨r.positive ⟨lo.le,mod.symm⟩ lo,h⟩
    · intro y hy z hz e
      obtain ⟨ly,_,my⟩ := band_spec (mem_filter.mp hy).1
      obtain ⟨lz,_,mz⟩ := band_spec (mem_filter.mp hz).1
      exact (r.unique ⟨ly.le,my.symm⟩ ⟨lz.le,mz.symm⟩ (x:=x)
        (Or.inl rfl) (Or.inl rfl) e).2
  rw [Nat.card_Ico] at bd
  omega

/-- With x free, a visible y of larger color must be blocked at x+y by an
earlier pair whose endpoints are both strictly between x and y. -/
theorem blocker (r : Rules f) (free : Free f c t x) {y : ℕ}
    (hy : y ∈ visible f c x t \ smaller f c x t) :
    ∃ u ∈ starts f c x t, ∃ v, Chosen f c u v ∧ x+y=u+v := by
  obtain ⟨vis,ns⟩ := mem_sdiff.mp hy
  obtain ⟨m,ok⟩ := mem_filter.mp vis
  obtain ⟨xy,yt,mod⟩ := band_spec m
  have vxy : Valid x y := ⟨xy.le,mod.symm⟩
  have gt : c < f x y := by
    have ne : f x y ≠ c := fun eq => free x y ⟨vxy,eq⟩ yt (Or.inl rfl)
    have nlt : ¬ f x y < c := fun lt => ns (mem_filter.mpr ⟨m,lt⟩)
    omega
  obtain ⟨u,v,valid,eq,early,touch⟩ := r.greedy vxy gt
  have sel : Chosen f c u v := ⟨valid,eq⟩
  unfold Earlier at early
  obtain ⟨uv,mm⟩ := valid
  have vt : v ≤ t := by omega
  have plus : x+y=u+v := by
    rcases touch with hx|h|h
    · exact (free _ _ sel vt hx).elim
    · have := ok u v sel vt h
      omega
    · unfold Uses at h
      omega
  have lo : x < u := by omega
  have mo : u % 3 = x % 3 := by omega
  have start := vis_end r sel lo vt mo (Or.inl rfl)
  exact ⟨u,mem_filter.mpr ⟨start,v,sel,vt⟩,v,sel,plus⟩

theorem exposed_bound (r : Rules f) (free : Free f c t x) (pc : 0 < c) :
    (visible f c x t \ starts f c x t).card + 1 ≤ c := by
  have bd : (visible f c x t \ smaller f c x t).card ≤ (starts f c x t).card := by
    apply count_rel (fun y u => ∃ v, Chosen f c u v ∧ x+y=u+v) (fun _ => blocker r free)
    rintro y z u ⟨v,h,ey⟩ ⟨w,h',ez⟩
    have := (match_unique r h h' (z:=u) (Or.inl rfl) (Or.inl rfl)).2
    omega
  have sm := small_bound (x:=x) (t:=t) r pc
  have part := card_partition (s:=visible f c x t) (t:=starts f c x t) (filter_subset _ _)
  have := card_cut (visible f c x t) (smaller f c x t)
  omega

theorem available_bound (r : Rules f) (pc : 0 < c) (t a : ℕ) :
    (available f c t a).card ≤ c := by
  let s := available f c t a
  by_cases hs : s.Nonempty
  · let x := s.min' hs
    have hx : x ∈ s := min'_mem s hs
    obtain ⟨_,mx,fx⟩ := mem_filter.mp hx
    have sub : s.erase x ⊆ visible f c x t \ starts f c x t := by
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have le : x ≤ y := min'_le s y hy
      obtain ⟨lim,my,fy⟩ := mem_filter.mp hy
      have lt := mem_range.mp lim
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨band_intro (by omega) (by omega)
        (my.trans mx.symm),fun u v sel vt hit => (fy u v sel vt hit).elim⟩,?_⟩
      intro st
      obtain ⟨v,sel,vt⟩ := (mem_filter.mp st).2
      exact fy y v sel vt (Or.inl rfl)
    have card := card_le_card sub
    have pos := card_pos.mpr hs
    rw [card_erase_of_mem hx] at card
    have := exposed_bound r fx pc
    change s.card ≤ c
    omega
  · change s.card ≤ c
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    omega

end SharingLocal

namespace SharingLocal
open Finset
open scoped Classical

variable {f : ℕ → ℕ → ℕ} {c x t d : ℕ}

theorem band_size (x d : ℕ) : d ≤ (band x (x+3*d)).card := by
  have card : (range d).card ≤ (band x (x+3*d)).card := by
    apply card_le_card_of_injOn (fun i => x+3*(i+1))
    · intro i hi
      have := mem_range.mp hi
      exact band_intro (y:=x+3*(i+1)) (by omega) (by omega) (by omega)
    · intro i _ j _ e
      dsimp only at e
      omega
  rwa [card_range] at card

theorem gap24 {y z : ℕ} (a : y % 3 = z % 3) (b : y % 8 = 0) (c : z % 8 = 0)
    (d : y < z+24) (e : z < y+24) : y = z := by
  have h : (y / 8) % 3 = (z / 8) % 3 := by omega
  omega

theorem thin_loops (x d : ℕ) :
    8 * ((band x (x+3*d)).filter (fun y => y%8 = 0)).card ≤ d+8 := by
  have bd : ((band x (x+3*d)).filter (fun y => y%8 = 0)).card ≤
      (range (d/8+1)).card := by
    apply card_le_card_of_injOn (fun y => (y-x)/24)
    · intro y hy
      obtain ⟨lo,hi,_⟩ := band_spec (mem_filter.mp hy).1
      exact mem_range.mpr (show (y-x)/24 < d/8+1 by omega)
    · intro y hy z hz e
      obtain ⟨my,ey⟩ := mem_filter.mp hy
      obtain ⟨mz,ez⟩ := mem_filter.mp hz
      obtain ⟨ly,_,cy⟩ := band_spec my
      obtain ⟨lz,_,cz⟩ := band_spec mz
      dsimp only at e
      exact gap24 (cy.trans cz.symm) ey ez (by omega) (by omega)
  rw [card_range] at bd
  omega

theorem endpoint_free (r : Rules f) {u v : ℕ} (h : Chosen f c u v) (vt : t < v) :
    Free f c t u := by
  intro a b sel bt hit
  have := (match_unique r h sel (z:=u) (Or.inl rfl) hit).2
  omega

theorem available_intro {u a : ℕ} (h : Free f c t u) (hu : u ≤ t)
    (m : u%3=a%3) : u ∈ available f c t a :=
  mem_filter.mpr ⟨mem_range.mpr (by omega),m,h⟩

theorem visible_bound (r : Rules f) (free : Free f c (x+3*d) x) (pc : 2 ≤ c) :
    8 * (visible f c x (x+3*d)).card + 8 ≤ 16*c+d := by
  let t := x+3*d
  let s := starts f c x t
  let v := visible f c x t
  let l := (band x t).filter (fun y => y%8 = 0)
  have step : (s \ l).card ≤ (v \ s).card := by
    apply count_rel (Chosen f c)
    · intro a ha
      obtain ⟨start,nloop⟩ := mem_sdiff.mp ha
      obtain ⟨vis,b,hb,hi⟩ := mem_filter.mp start
      have mem := (mem_filter.mp vis).1
      obtain ⟨lo,_,mod⟩ := band_spec mem
      have ne : a ≠ b := by
        rintro rfl
        have := hb.2
        exact nloop (mem_filter.mpr ⟨mem,r.loop (by omega)⟩)
      refine ⟨b,mem_sdiff.mpr ⟨vis_end r hb lo hi mod (Or.inr rfl),?_⟩,hb⟩
      intro h
      obtain ⟨u,sel,_⟩ := (mem_filter.mp h).2
      exact ne (match_unique r hb sel (z:=b) (Or.inr (Or.inl rfl)) (Or.inl rfl)).1
    · intro a b u ha hb
      exact (match_unique r ha hb (z:=u) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).1
  have cap : (v \ s).card + 1 ≤ c := exposed_bound r free (by omega)
  have thin : 8*l.card ≤ d+8 := thin_loops x d
  have part := card_cut s l
  have part' := card_cut v s
  change 8*v.card + 8 ≤ 16*c+d
  omega

noncomputable def sums (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  (band x t).filter fun y => ∃ u v, Chosen f c u v ∧ y=u+v

theorem crossing_bound (r : Rules f) (pc : 0 < c) :
    ((band x t \ visible f c x t) \ sums f c x t).card ≤ c := by
  apply le_trans _ (available_bound r pc x x)
  apply count_rel (fun y u => Chosen f c u y)
  · intro y hy
    obtain ⟨ho,ns⟩ := mem_sdiff.mp hy
    obtain ⟨m,nv⟩ := mem_sdiff.mp ho
    obtain ⟨lo,_,mod⟩ := band_spec m
    by_contra nope
    apply nv
    refine mem_filter.mpr ⟨m,?_⟩
    intro u v sel vt hit
    rcases hit with rfl | rfl | eq
    · exact ⟨lo,Or.inl rfl⟩
    · refine ⟨?_,Or.inr rfl⟩
      by_contra nlo
      have mu := sel.1.2.trans mod
      exact nope ⟨u,available_intro (endpoint_free r sel lo) (by omega) mu,sel⟩
    · exact (ns (mem_filter.mpr ⟨m,u,v,sel,eq⟩)).elim
  · intro y z u h h'
    exact (match_unique r h h' (z:=u) (Or.inl rfl) (Or.inl rfl)).2

end SharingLocal

namespace SharingLocal
open Finset
open scoped Classical

variable {f : ℕ → ℕ → ℕ} {c x t d : ℕ}

def Sedge (f : ℕ → ℕ → ℕ) (c x t u v : ℕ) : Prop :=
  Chosen f c u v ∧ u+v ∈ band x t

noncomputable def lefts (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  (range (t+1)).filter fun u => ∃ v, Sedge f c x t u v

noncomputable def rights (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  (range (t+1)).filter fun v => ∃ u, Sedge f c x t u v

noncomputable def ends (f : ℕ → ℕ → ℕ) (c x t : ℕ) : Finset ℕ :=
  lefts f c x t ∪ rights f c x t

theorem end_spec {z : ℕ} (h : z ∈ ends f c x t) :
    ∃ u v, Sedge f c x t u v ∧ (z=u ∨ z=v) := by
  rcases mem_union.mp h with l | r
  · obtain ⟨v,hv⟩ := (mem_filter.mp l).2
    exact ⟨z,v,hv,Or.inl rfl⟩
  · obtain ⟨u,hu⟩ := (mem_filter.mp r).2
    exact ⟨u,z,hu,Or.inr rfl⟩

theorem end_mod {u v : ℕ} (h : Sedge f c x t u v) :
    u % 3 = (2*x) % 3 ∧ v % 3 = (2*x) % 3 := by
  have mm := h.1.1.2
  have ms := (band_spec h.2).2.2
  omega

theorem endpoint_mod {z : ℕ} (h : z ∈ ends f c x t) : z%3 = (2*x)%3 := by
  obtain ⟨u,v,e,hz⟩ := end_spec h
  obtain ⟨mu,mv⟩ := end_mod e
  omega

theorem both_ends (r : Rules f) (c x t : ℕ) :
    2*(sums f c x t).card ≤ (ends f c x t).card + (lefts f c x t ∩ rights f c x t).card := by
  have l : (sums f c x t).card ≤ (lefts f c x t).card := by
    apply count_rel (fun y u => ∃ v, Chosen f c u v ∧ y=u+v)
    · intro y hy
      obtain ⟨m,u,v,h,rfl⟩ := mem_filter.mp hy
      have hi := (band_spec m).2.1
      exact ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),v,h,m⟩,v,h,rfl⟩
    · rintro y z u ⟨v,h,rfl⟩ ⟨w,h',rfl⟩
      have := (match_unique r h h' (z:=u) (Or.inl rfl) (Or.inl rfl)).2
      omega
  have r' : (sums f c x t).card ≤ (rights f c x t).card := by
    apply count_rel (fun y v => ∃ u, Chosen f c u v ∧ y=u+v)
    · intro y hy
      obtain ⟨m,u,v,h,rfl⟩ := mem_filter.mp hy
      have hi := (band_spec m).2.1
      exact ⟨v,mem_filter.mpr ⟨mem_range.mpr (by omega),u,h,m⟩,u,h,rfl⟩
    · rintro y z v ⟨u,h,rfl⟩ ⟨w,h',rfl⟩
      have := (match_unique r h h' (z:=v)
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).1
      omega
  unfold ends
  rw [card_union_add_card_inter]
  omega

theorem repeated_spec (r : Rules f) (pc : 2 ≤ c) {z : ℕ}
    (h : z ∈ lefts f c x t ∩ rights f c x t) :
    x < 2*z ∧ 2*z ≤ t ∧ z%3=(2*x)%3 ∧ z%8=0 := by
  obtain ⟨l,r'⟩ := mem_inter.mp h
  obtain ⟨v,sel,mem⟩ := (mem_filter.mp l).2
  obtain ⟨u,sel',_⟩ := (mem_filter.mp r').2
  have ev := (match_unique r sel sel' (z:=z) (Or.inl rfl) (Or.inr (Or.inl rfl))).2
  subst v
  obtain ⟨lo,hi,_⟩ := band_spec mem
  have eq := sel.2
  exact ⟨by omega,by omega,(end_mod (u:=z) (v:=z) ⟨sel,mem⟩).1,r.loop (by omega)⟩

theorem repeated_bound (r : Rules f) (pc : 2 ≤ c) (x d : ℕ) :
    16*(lefts f c x (x+3*d) ∩ rights f c x (x+3*d)).card ≤ d+16 := by
  have bd : (lefts f c x (x+3*d) ∩ rights f c x (x+3*d)).card ≤
      (range (d/16+1)).card := by
    apply card_le_card_of_injOn (fun z => (2*z-x)/48)
    · intro z hz
      obtain ⟨lo,hi,_⟩ := repeated_spec r pc hz
      exact mem_range.mpr (show (2*z-x)/48 < d/16+1 by omega)
    · intro y hy z hz e
      obtain ⟨ly,_,my,ey⟩ := repeated_spec r pc hy
      obtain ⟨lz,_,mz,ez⟩ := repeated_spec r pc hz
      dsimp only at e
      exact gap24 (my.trans mz.symm) ey ez (by omega) (by omega)
  rw [card_range] at bd
  omega

theorem ends_bound (r : Rules f) (pc : 0 < c) (x d : ℕ) :
    2*(ends f c x (x+3*d)).card ≤ 4*c+d+2 := by
  let t := x+3*d
  let e := ends f c x t
  let lo := e.filter (fun z => 2*z ≤ x)
  let hi := e.filter (fun z => t < 2*z)
  let mid := (e \ lo) \ hi
  have low : lo.card ≤ c := by
    apply le_trans _ (available_bound r pc (x/2) (2*x))
    apply card_le_card
    intro z hz
    obtain ⟨mem,hz'⟩ := mem_filter.mp hz
    obtain ⟨u,v,edge,ez⟩ := end_spec mem
    have xv := (band_spec edge.2).1
    have uv := edge.1.1.1
    have zu : z=u := by omega
    subst z
    exact available_intro (endpoint_free r edge.1 (by omega)) (by omega) (end_mod edge).1
  have high : hi.card ≤ c := by
    apply le_trans _ (available_bound r pc (t/2) (2*x))
    apply count_rel (fun z u => Chosen f c u z)
    · intro z hz
      obtain ⟨mem,hz'⟩ := mem_filter.mp hz
      obtain ⟨u,v,edge,ez⟩ := end_spec mem
      have vt := (band_spec edge.2).2.1
      have uv := edge.1.1.1
      have zv : z=v := by omega
      subst z
      exact ⟨u,available_intro (endpoint_free r edge.1 (by omega)) (by omega)
        (end_mod edge).1,edge.1⟩
    · intro y z u h h'
      exact (match_unique r h h' (z:=u) (Or.inl rfl) (Or.inl rfl)).2
  have spec (z : ℕ) (hz : z ∈ mid) :
      x < 2*z ∧ 2*z ≤ x+3*d ∧ z%3=(2*x)%3 := by
    obtain ⟨m,nhi⟩ := mem_sdiff.mp hz
    obtain ⟨mem,nlo⟩ := mem_sdiff.mp m
    have lt : ¬ 2*z ≤ x := fun h => nlo (mem_filter.mpr ⟨mem,h⟩)
    have le : ¬ t < 2*z := fun h => nhi (mem_filter.mpr ⟨mem,h⟩)
    exact ⟨Nat.lt_of_not_ge lt,Nat.le_of_not_gt le,endpoint_mod mem⟩
  have middle : mid.card ≤ (range (d/2+1)).card := by
    apply card_le_card_of_injOn (fun z => (2*z-x)/6)
    · intro z hz
      obtain ⟨_,h,_⟩ := spec z hz
      exact mem_range.mpr (show (2*z-x)/6 < d/2+1 by omega)
    · intro y hy z hz eq
      obtain ⟨ly,_,my⟩ := spec y hy
      obtain ⟨lz,_,mz⟩ := spec z hz
      dsimp only at eq
      omega
  rw [card_range] at middle
  have part : (e \ lo).card ≤ mid.card + hi.card := card_cut _ _
  have := card_cut e lo
  change 2*e.card ≤ _
  omega

theorem sums_bound (r : Rules f) (pc : 2 ≤ c) (x d : ℕ) :
    32*(sums f c x (x+3*d)).card ≤ 32*c+9*d+32 := by
  have h := both_ends r c x (x+3*d)
  have l := repeated_bound r pc x d
  have k := ends_bound (c:=c) r (by omega) x d
  omega

end SharingLocal

namespace SharingLocal
open Finset
open OMA.S_oeis_a271620 OMA.P_oeis_a271620_R1_H2

/-- Count every point of the band, using a weaker crossing estimate than in
the original argument. The resulting coefficient 128/19 is still below 7. -/
theorem cut_inequality {f : ℕ → ℕ → ℕ} {c x d : ℕ} (r : Rules f)
    (free : Free f c (x+3*d) x) (pc : 2 ≤ c) : 19*d ≤ 128*c := by
  have b := band_size x d
  have vis := visible_bound r free pc
  have su := sums_bound r pc x d
  have cross := crossing_bound (c:=c) (x:=x) (t:=x+3*d) r (by omega)
  have one := card_cut (band x (x+3*d)) (visible f c x (x+3*d))
  have two := card_cut (band x (x+3*d) \ visible f c x (x+3*d)) (sums f c x (x+3*d))
  omega

theorem distance_bound {f : ℕ → ℕ → ℕ} {x y : ℕ} (r : Rules f) (h : Valid x y)
    (pc : 2 ≤ f x y) : (y-x)/3 ≤ 7*f x y := by
  by_cases eq : x=y
  · omega
  let d := (y-x)/3-1
  have gap : y=x+3*d+3 := by dsimp [d]; unfold Valid at h; omega
  have free : Free f (f x y) (x+3*d) x := by
    intro u v sel hi hit
    have := (match_unique r (a:=x) (b:=y) ⟨h,rfl⟩ sel (z:=x) (Or.inl rfl) hit).2
    omega
  have := cut_inequality r free pc
  omega

theorem at_position {g : Position → ℕ} (hg : IsGrundy g) (p : Position) :
    min (S3 (p 0) (p 1) (p 2)) (T3 (p 0) (p 1) (p 2)) ≤ 7*g p := by
  obtain ⟨a,b,fit⟩ := fit_some p
  have valid := valid_shape fit
  obtain ⟨zero,one⟩ := char g hg _ p rfl
  by_cases hz : g p = 0
  · have := (zero.mp hz).1
    omega
  by_cases ho : g p = 1
  · have := one.mp ho
    unfold WG at this
    omega
  have e := same_color hg _ p (rep a b) a b fit (fit_rep valid) rfl
  have h := distance_bound (rules_of_grundy hg) valid (by omega)
  change (b-a)/3 ≤ 7*g (rep a b) at h
  unfold Fits Shape at fit
  omega

end SharingLocal

open SharingLocal OMA.P_oeis_a271620_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a271620_R1_H3_R1.H2 := by
  intro g hg a b ab
  have h := at_position hg ![0,a,b]
  change min (S3 0 a b) (T3 0 a b) ≤ 7*g ![0,a,b] at h
  obtain ⟨ha,hb⟩ := gaps_of_perm (a:=0) (b:=a) (c:=b) (x:=0) (s:=a) (t:=b-a)
    (Or.inl ⟨rfl,by omega,by omega⟩)
  rwa [ha,hb] at h
