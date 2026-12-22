import OMAStatements.S_mo_319299

open OMA.S_mo_319299

namespace MO319

theorem state_succ (n : ℕ) : state (n+1) =
    (Nat.sqrt (nextTerm (state n).1 (state n).2 + (state n).1),
      insert (nextTerm (state n).1 (state n).2) (state n).2) := by
  rfl

theorem a_succ (n : ℕ) : a (n+1) = nextTerm (state n).1 (state n).2 := rfl

theorem nextTerm_eq {x y : ℕ} {V : Finset ℕ} (h1 : x < y*y) (h2 : y*y - x ∉ V)
    (h3 : ∀ z < y, z*z ≤ x ∨ z*z - x ∈ V) : nextTerm x V = y*y - x := by
  unfold nextTerm
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by omega, h2, ⟨y, by omega⟩⟩
  · have hne : ({k : ℕ | 0 < k ∧ k ∉ V ∧ IsSquare (k + x)} : Set ℕ).Nonempty :=
      ⟨y*y - x, by omega, h2, ⟨y, by omega⟩⟩
    have hm := Nat.sInf_mem hne
    obtain ⟨hk0, hkV, z, hz⟩ := hm
    set k := sInf {k : ℕ | 0 < k ∧ k ∉ V ∧ IsSquare (k + x)}
    by_contra hlt
    rw [not_le] at hlt
    have hzz : z*z < y*y := by omega
    have hzy : z < y := by nlinarith
    rcases h3 z hzy with h | h
    · omega
    · have : z*z - x = k := by omega
      rw [this] at h; exact hkV h

/-- one greedy step -/
theorem step {n x y : ℕ} (hx : (state n).1 = x) (h1 : x < y*y) (h2 : y*y - x ∉ (state n).2)
    (h3 : ∀ z < y, z*z ≤ x ∨ z*z - x ∈ (state n).2) :
    (state (n+1)).1 = y ∧ (∀ v, v ∈ (state (n+1)).2 ↔ v = y*y - x ∨ v ∈ (state n).2)
      ∧ a (n+1) = y*y - x := by
  subst hx
  have hk := nextTerm_eq h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [state_succ, hk]
    simp only
    have : y*y - (state n).1 + (state n).1 = y*y := by omega
    rw [this, Nat.sqrt_eq]
  · intro v; rw [state_succ, hk]; simp
  · rw [a_succ, hk]

theorem step_lit {n x y : ℕ} {V : Finset ℕ} (h : state n = (x, V)) (h1 : x < y*y) (h2 : y*y - x ∉ V)
    (h3 : ∀ z < y, z*z ≤ x ∨ z*z - x ∈ V) : state (n+1) = (y, insert (y*y - x) V) := by
  have hx : (state n).1 = x := by rw [h]
  have hV : (state n).2 = V := by rw [h]
  rw [← hV] at h2 h3
  obtain ⟨e1, e2, -⟩ := step hx h1 h2 h3
  rw [Prod.ext_iff]; refine ⟨e1, ?_⟩
  ext v; rw [e2, hV]; simp


theorem state0 : state 0 = (0, ∅) := rfl

theorem state1 : state 1 = (1, ({1} : Finset ℕ)) := by
  have := step_lit (y := 1) state0 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state2 : state 2 = (2, ({1, 3} : Finset ℕ)) := by
  have := step_lit (y := 2) state1 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state3 : state 3 = (2, ({1, 3, 2} : Finset ℕ)) := by
  have := step_lit (y := 2) state2 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state4 : state 4 = (3, ({1, 3, 2, 7} : Finset ℕ)) := by
  have := step_lit (y := 3) state3 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state5 : state 5 = (3, ({1, 3, 2, 7, 6} : Finset ℕ)) := by
  have := step_lit (y := 3) state4 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state6 : state 6 = (4, ({1, 3, 2, 7, 6, 13} : Finset ℕ)) := by
  have := step_lit (y := 4) state5 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state7 : state 7 = (3, ({1, 3, 2, 7, 6, 13, 5} : Finset ℕ)) := by
  have := step_lit (y := 3) state6 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state8 : state 8 = (5, ({1, 3, 2, 7, 6, 13, 5, 22} : Finset ℕ)) := by
  have := step_lit (y := 5) state7 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state9 : state 9 = (3, ({1, 3, 2, 7, 6, 13, 5, 22, 4} : Finset ℕ)) := by
  have := step_lit (y := 3) state8 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state10 : state 10 = (6, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33} : Finset ℕ)) := by
  have := step_lit (y := 6) state9 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state11 : state 11 = (4, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10} : Finset ℕ)) := by
  have := step_lit (y := 4) state10 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state12 : state 12 = (4, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12} : Finset ℕ)) := by
  have := step_lit (y := 4) state11 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state13 : state 13 = (5, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21} : Finset ℕ)) := by
  have := step_lit (y := 5) state12 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state14 : state 14 = (4, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21, 11} : Finset ℕ)) := by
  have := step_lit (y := 4) state13 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state15 : state 15 = (6, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21, 11, 32} : Finset ℕ)) := by
  have := step_lit (y := 6) state14 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state16 : state 16 = (5, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21, 11, 32, 19} : Finset ℕ)) := by
  have := step_lit (y := 5) state15 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state17 : state 17 = (5, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21, 11, 32, 19, 20} : Finset ℕ)) := by
  have := step_lit (y := 5) state16 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state18 : state 18 = (6, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21, 11, 32, 19, 20, 31} : Finset ℕ)) := by
  have := step_lit (y := 6) state17 (by norm_num) (by decide) (by decide)
  rw [this]; decide

theorem state19 : state 19 = (6, ({1, 3, 2, 7, 6, 13, 5, 22, 4, 33, 10, 12, 21, 11, 32, 19, 20, 31, 30} : Finset ℕ)) := by
  have := step_lit (y := 6) state18 (by norm_num) (by decide) (by decide)
  rw [this]; decide


theorem a_lit {n x y : ℕ} {V : Finset ℕ} (h : state n = (x, V)) (h1 : x < y*y) (h2 : y*y - x ∉ V)
    (h3 : ∀ z < y, z*z ≤ x ∨ z*z - x ∈ V) : a (n+1) = y*y - x := by
  have hx : (state n).1 = x := by rw [h]
  have hV : (state n).2 = V := by rw [h]
  rw [← hV] at h2 h3
  exact (step hx h1 h2 h3).2.2

theorem aval1 : a 1 = 1 := by
  have := a_lit (y := 1) state0 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval2 : a 2 = 3 := by
  have := a_lit (y := 2) state1 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval3 : a 3 = 2 := by
  have := a_lit (y := 2) state2 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval4 : a 4 = 7 := by
  have := a_lit (y := 3) state3 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval5 : a 5 = 6 := by
  have := a_lit (y := 3) state4 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval6 : a 6 = 13 := by
  have := a_lit (y := 4) state5 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval7 : a 7 = 5 := by
  have := a_lit (y := 3) state6 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval8 : a 8 = 22 := by
  have := a_lit (y := 5) state7 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval9 : a 9 = 4 := by
  have := a_lit (y := 3) state8 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval10 : a 10 = 33 := by
  have := a_lit (y := 6) state9 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval11 : a 11 = 10 := by
  have := a_lit (y := 4) state10 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval12 : a 12 = 12 := by
  have := a_lit (y := 4) state11 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval13 : a 13 = 21 := by
  have := a_lit (y := 5) state12 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval14 : a 14 = 11 := by
  have := a_lit (y := 4) state13 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval15 : a 15 = 32 := by
  have := a_lit (y := 6) state14 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval16 : a 16 = 19 := by
  have := a_lit (y := 5) state15 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval17 : a 17 = 20 := by
  have := a_lit (y := 5) state16 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval18 : a 18 = 31 := by
  have := a_lit (y := 6) state17 (by norm_num) (by decide) (by decide)
  rw [this]

theorem aval19 : a 19 = 30 := by
  have := a_lit (y := 6) state18 (by norm_num) (by decide) (by decide)
  rw [this]

theorem sqs {a b : ℕ} (h : a < b) : a*a + 2*a + 1 ≤ b*b := by nlinarith
theorem sqm {a b : ℕ} (h : a ≤ b) : a*a ≤ b*b := Nat.mul_le_mul h h
theorem sqs2 {a b : ℕ} (h : a < b) : a*a + 2*b ≤ b*b + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  nlinarith

/-- conditions on the gap-length function -/
structure WI (p r : ℕ) (w : ℕ → ℕ) : Prop where
  hp : 1 ≤ p
  hpr : p + 2 ≤ r
  mono : ∀ t, p < t → t < r → w t < w (t+1)
  wr : w r + 2 = r + p
  wle : ∀ t, p < t → t ≤ r → w t + r + 2 ≤ 2*t + p
  w1 : 1 ≤ w (p+1)

def BaseOK (p r : ℕ) (w : ℕ → ℕ) (h τ v : ℕ) : Prop :=
  1 ≤ v ∧ v + p ≤ r*r ∧ ∀ t j, p < t → t ≤ r → 1 ≤ j → j ≤ w t → v + r + j = t*t →
    (j < h ∨ (j = h ∧ t < τ))

def HighSet (p r : ℕ) (w : ℕ → ℕ) (h τ v : ℕ) : Prop :=
  ∃ h' t, 1 ≤ h' ∧ h' ≤ h ∧ p < t ∧ t ≤ r ∧ h' ≤ w t ∧ (h' < h ∨ t = r ∨ t < τ) ∧
    v + t = (r+h')*(r+h')

def St (p r : ℕ) (w : ℕ → ℕ) (i h x τL τH : ℕ) : Prop :=
  (state i).1 = x ∧ ∀ v, v ∈ (state i).2 ↔ BaseOK p r w h τL v ∨ HighSet p r w h τH v

section partA
variable {p r : ℕ} {w : ℕ → ℕ}

theorem WI.wlt (hw : WI p r w) {t : ℕ} (h1 : p < t) (h2 : t ≤ r) : w t + 3 ≤ 2*t := by
  have := hw.wle t h1 h2; have := hw.hpr; omega

/-- a hole value is at least one above the root bound -/
theorem WI.hole_pos (hw : WI p r w) {t j : ℕ} (h1 : p < t) (h2 : t ≤ r) (hj : j ≤ w t) :
    r + j < t*t := by
  have := hw.wle t h1 h2
  have := hw.hp
  nlinarith

/-- uniqueness of representations a² - k = b² - j with small j,k -/
theorem sq_eq_of {a b j k : ℕ} (h : a*a + j = b*b + k) (hj : j + 2 ≤ 2*b) (hk : k + 2 ≤ 2*a) :
    a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have := sqs2 hab; omega
  · exact hab
  · have := sqs2 hab; omega

theorem WI.no_hole_sq (hw : WI p r w) {z t j : ℕ} (h1 : p < t) (h2 : t ≤ r) (hj : 1 ≤ j)
    (hj2 : j ≤ w t) (e : z*z + j = t*t) : False := by
  have := hw.wlt h1 h2
  rcases lt_trichotomy z t with hab | hab | hab
  · have := sqs2 hab; omega
  · subst hab; omega
  · have := sqs hab; omega

end partA

section partA2
variable {p r : ℕ} {w : ℕ → ℕ}

theorem BaseOK_shift {h v : ℕ} : BaseOK p r w h (r+1) v ↔ BaseOK p r w (h+1) 0 v := by
  unfold BaseOK
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, fun t j h1 h2 h3 h4 h5 => ?_⟩
    have := c t j h1 h2 h3 h4 h5; omega
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, fun t j h1 h2 h3 h4 h5 => ?_⟩
    have := c t j h1 h2 h3 h4 h5; omega

theorem stepA1 (hw : WI p r w) {i h : ℕ} (hh : h + 1 ≤ w r)
    (hx : (state i).1 = r)
    (hU : ∀ v, v ∈ (state i).2 ↔ BaseOK p r w h (r+1) v ∨ HighSet p r w h r v) :
    St p r w (i+1) (h+1) (r+h+1) 0 0 ∧ a (i+1) = (r+h+1)*(r+h+1) - r := by
  have hr1 : r*r + 2*r + 1 ≤ (r+h+1)*(r+h+1) := sqs (by omega)
  have hpr := hw.hpr
  have key := step (y := r+h+1) hx (by nlinarith) ?_ ?_
  · refine ⟨⟨key.1, fun v => ?_⟩, key.2.2⟩
    rw [key.2.1, hU, BaseOK_shift]
    constructor
    · rintro (e | hb | ⟨h', t, a1, a2, a3, a4, a5, a6, e⟩)
      · right; exact ⟨h+1, r, by omega, le_rfl, by omega, le_rfl, hh, Or.inr (Or.inl rfl),
          by rw [show r + (h+1) = r+h+1 by ring]; omega⟩
      · left; exact hb
      · right; exact ⟨h', t, a1, by omega, a3, a4, a5, by omega, e⟩
    · rintro (hb | ⟨h', t, a1, a2, a3, a4, a5, a6, e⟩)
      · right; left; exact hb
      · by_cases hh' : h' ≤ h
        · right; right; exact ⟨h', t, a1, hh', a3, a4, a5, by omega, e⟩
        · have : h' = h+1 := by omega
          subst this
          have : t = r := by omega
          rw [this] at e
          left; rw [show r + (h+1) = r+h+1 by ring] at e; omega
  · intro hm; rw [hU] at hm
    rcases hm with ⟨_, hb, _⟩ | ⟨h', t, _, hh', hpt, htr, _, _, e⟩
    · omega
    · have : (r+h')*(r+h') + 2*(r+h') + 1 ≤ (r+h+1)*(r+h+1) := sqs (by omega)
      omega
  · intro z hz
    by_cases hzr : z ≤ r
    · by_cases hzz : z*z ≤ r
      · left; exact hzz
      · right; rw [hU]; left
        have := sqm hzr
        refine ⟨by omega, by omega, fun t j h1 h2 h3 h4 h5 => ?_⟩
        exact (hw.no_hole_sq (z := z) h1 h2 h3 h4 (by omega)).elim
    · right; rw [hU]; right
      have hz2 : r*r ≤ z*z := sqm (by omega)
      have hzh : z < r + h + 1 := hz
      have hpr' : p < r := by omega
      refine ⟨z - r, r, by omega, by omega, hpr', le_rfl, by omega, Or.inr (Or.inl rfl), ?_⟩
      have := Nat.le_mul_self r
      rw [show r + (z - r) = z by omega]; omega

end partA2

section partA3
variable {p r : ℕ} {w : ℕ → ℕ}

theorem stepA2 (hw : WI p r w) {i h t : ℕ} (hh1 : 1 ≤ h) (hpt : p < t) (htr : t ≤ r)
    (hht : h ≤ w t) (hS : St p r w i h (r+h) t t) :
    St p r w (i+1) h t (t+1) t ∧ a (i+1) = t*t - (r+h) := by
  obtain ⟨hx, hU⟩ := hS
  have hpos := hw.hole_pos hpt htr hht
  have htt := sqm htr
  have hr1 : r*r + 2*r + 1 ≤ (r+1)*(r+1) := sqs (by omega)
  have key := step (y := t) hx (by omega) ?_ ?_
  · refine ⟨⟨key.1, fun v => ?_⟩, key.2.2⟩
    rw [key.2.1, hU]
    constructor
    · rintro (e | ⟨b1, b2, b3⟩ | hs)
      · left
        refine ⟨by omega, by omega, fun t'' j a1 a2 a3 a4 a5 => ?_⟩
        have := hw.wlt a1 a2
        have := hw.wlt hpt htr
        have := sq_eq_of (a := t) (b := t'') (j := j) (k := h) (by omega) (by omega) (by omega)
        subst this; right; omega
      · left
        refine ⟨b1, b2, fun t'' j a1 a2 a3 a4 a5 => ?_⟩
        have := b3 t'' j a1 a2 a3 a4 a5; omega
      · right; exact hs
    · rintro (⟨b1, b2, b3⟩ | hs)
      · by_cases hv : v + r + h = t*t
        · left; omega
        · right; left
          refine ⟨b1, b2, fun t'' j a1 a2 a3 a4 a5 => ?_⟩
          have := b3 t'' j a1 a2 a3 a4 a5
          rcases this with h1 | ⟨h1, h2⟩
          · left; exact h1
          · by_cases ht : t'' = t
            · subst ht; subst h1; exact absurd a5 hv
            · right; omega
      · right; right; exact hs
  · intro hm; rw [hU] at hm
    rcases hm with ⟨_, _, c⟩ | ⟨h', t', a1, _, _, a4, _, _, e⟩
    · have := c t h hpt htr hh1 hht (by omega); omega
    · have : (r+1)*(r+1) ≤ (r+h')*(r+h') := sqm (by omega)
      omega
  · intro z hz
    by_cases hzz : z*z ≤ r + h
    · left; exact hzz
    · right; rw [hU]; left
      have : z*z ≤ r*r := sqm (by omega)
      refine ⟨by omega, by omega, fun t'' j a1 a2 a3 a4 e => ?_⟩
      have := hw.wlt a1 a2
      rcases lt_trichotomy z t'' with h1 | h1 | h1
      · have := sqs2 h1; omega
      · subst h1; right; omega
      · have := sqs h1; left; omega

theorem stepA3 (hw : WI p r w) {i h t : ℕ} (hh1 : 1 ≤ h) (hpt : p < t) (htr : t < r)
    (hht : h ≤ w t) (hS : St p r w i h t (t+1) t) :
    St p r w (i+1) h (r+h) (t+1) (t+1) ∧ a (i+1) = (r+h)*(r+h) - t := by
  obtain ⟨hx, hU⟩ := hS
  have hr1 : r*r + 2*r + 1 ≤ (r+h)*(r+h) := sqs (by omega)
  have hpr := hw.hpr
  have key := step (y := r+h) hx (by omega) ?_ ?_
  · refine ⟨⟨key.1, fun v => ?_⟩, key.2.2⟩
    rw [key.2.1, hU]
    constructor
    · rintro (e | hb | ⟨h', t', a1, a2, a3, a4, a5, a6, e⟩)
      · right; exact ⟨h, t, hh1, le_rfl, hpt, htr.le, hht, Or.inr (Or.inr (by omega)), by omega⟩
      · left; exact hb
      · right; exact ⟨h', t', a1, a2, a3, a4, a5, by omega, e⟩
    · rintro (hb | ⟨h', t', a1, a2, a3, a4, a5, a6, e⟩)
      · right; left; exact hb
      · by_cases hc : h' < h ∨ t' = r ∨ t' < t
        · right; right; exact ⟨h', t', a1, a2, a3, a4, a5, hc, e⟩
        · have : h' = h := by omega
          subst this
          have : t' = t := by omega
          subst this
          left; omega
  · intro hm; rw [hU] at hm
    rcases hm with ⟨_, hb, _⟩ | ⟨h', t', a1, a2, _, a4, _, a6, e⟩
    · omega
    · by_cases hlt : h' < h
      · have : (r+h')*(r+h') + 2*(r+h') + 1 ≤ (r+h)*(r+h) := sqs (by omega)
        omega
      · have : h' = h := by omega
        subst this
        omega
  · intro z hz
    by_cases hzr : z ≤ r
    · by_cases hzz : z*z ≤ t
      · left; exact hzz
      · right; rw [hU]; left
        have := sqm hzr
        refine ⟨by omega, by omega, fun t'' j a1 a2 a3 a4 e => ?_⟩
        have := hw.wle t'' a1 a2
        rcases lt_or_ge z t'' with h1 | h1
        · have := sqs2 h1; omega
        · have := sqm h1; omega
    · right; rw [hU]; right
      have hz2 : r*r ≤ z*z := sqm (by omega)
      have hzh : z < r + h := hz
      have := Nat.le_mul_self r
      refine ⟨z - r, t, by omega, by omega, hpt, htr.le, by omega, Or.inl (by omega), ?_⟩
      rw [show r + (z - r) = z by omega]; omega

theorem St_congr (hw : WI p r w) {i h x τ τ' τL τH : ℕ}
    (hgap : ∀ t, τ ≤ t → t < τ' → p < t → t ≤ r → w t < h)
    (hS : St p r w i h x τ τ) (hL : τL = τ') (hH : τH = τ') (hle : τ ≤ τ') :
    St p r w i h x τL τH := by
  subst hL hH
  obtain ⟨hx, hU⟩ := hS
  refine ⟨hx, fun v => ?_⟩
  rw [hU]
  have _ := hw
  constructor
  · rintro (⟨b1, b2, b3⟩ | ⟨h', t, a1, a2, a3, a4, a5, a6, e⟩)
    · left; refine ⟨b1, b2, fun t j c1 c2 c3 c4 c5 => ?_⟩
      have := b3 t j c1 c2 c3 c4 c5; omega
    · right; exact ⟨h', t, a1, a2, a3, a4, a5, by omega, e⟩
  · rintro (⟨b1, b2, b3⟩ | ⟨h', t, a1, a2, a3, a4, a5, a6, e⟩)
    · left; refine ⟨b1, b2, fun t j c1 c2 c3 c4 c5 => ?_⟩
      have := b3 t j c1 c2 c3 c4 c5
      rcases this with h1 | ⟨h1, h2⟩
      · left; exact h1
      · by_cases ht : t < τ
        · right; exact ⟨h1, ht⟩
        · have := hgap t (by omega) h2 c1 c2; omega
    · right; refine ⟨h', t, a1, a2, a3, a4, a5, ?_, e⟩
      rcases a6 with h1 | h1 | h1
      · left; exact h1
      · right; left; exact h1
      · by_cases ht : t < τ
        · right; right; exact ht
        · by_cases hh : h' < h
          · left; exact hh
          · have := hgap t (by omega) h1 a3 a4; omega

end partA3

def ND (c i : ℕ) : Prop := ∀ j, c < j → j ≤ i → a (j-1) ≠ a j + 1

theorem ND.succ {c i : ℕ} (h : ND c i) (h2 : a i ≠ a (i+1) + 1) : ND c (i+1) := by
  intro j h1 h3
  rcases Nat.lt_or_ge j (i+1) with hj | hj
  · exact h j h1 (by omega)
  · have : j = i+1 := by omega
    subst this; simpa using h2

def MX (B i : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ i → a j ≤ B

theorem MX.succ {B i : ℕ} (h : MX B i) (h2 : a (i+1) ≤ B) : MX B (i+1) := by
  intro j h1 h3
  rcases Nat.lt_or_ge j (i+1) with hj | hj
  · exact h j h1 (by omega)
  · have : j = i+1 := by omega
    subst this; exact h2

noncomputable def mf (p : ℕ) (w : ℕ → ℕ) (h : ℕ) : ℕ := sInf {t | p < t ∧ h ≤ w t}

def RS (c p r : ℕ) (w : ℕ → ℕ) (i h : ℕ) : Prop :=
  (state i).1 = r ∧ (∀ v, v ∈ (state i).2 ↔ BaseOK p r w h (r+1) v ∨ HighSet p r w h r v) ∧
    a i ≤ r*r ∧ ND c i

section partA4
variable {p r : ℕ} {w : ℕ → ℕ}

theorem WI.mono' (hw : WI p r w) {t1 t2 : ℕ} (h1 : p < t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ r) :
    w t1 + (t2 - t1) ≤ w t2 := by
  induction t2, h12 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := hw.mono n (by omega) (by omega)
    have := ih (by omega)
    omega

theorem WI.mf_spec (hw : WI p r w) {h : ℕ} (hh : h ≤ w r) :
    p < mf p w h ∧ mf p w h ≤ r ∧ ∀ t, p < t → t ≤ r → (h ≤ w t ↔ mf p w h ≤ t) := by
  have hpr := hw.hpr
  have hne : ({t | p < t ∧ h ≤ w t} : Set ℕ).Nonempty := ⟨r, by omega, hh⟩
  have hm := Nat.sInf_mem hne
  have hle : mf p w h ≤ r := Nat.sInf_le ⟨by omega, hh⟩
  refine ⟨hm.1, hle, fun t h1 h2 => ⟨fun ht => Nat.sInf_le ⟨h1, ht⟩, fun ht => ?_⟩⟩
  have := hw.mono' hm.1 ht h2
  have := hm.2
  unfold mf at *
  omega

theorem round_step (hw : WI p r w) {c i h B : ℕ} (hh : h + 1 ≤ w r) (hR : RS c p r w i h)
    (hB : (r + w r)*(r + w r) ≤ B) (hM : MX B i) :
    RS c p r w (i + 2*(r + 1 - mf p w (h+1))) (h+1) ∧ MX B (i + 2*(r + 1 - mf p w (h+1))) := by
  obtain ⟨hx, hU, ha, hnd⟩ := hR
  have hBB : (r+h+1)*(r+h+1) ≤ B := le_trans (sqm (by omega)) hB
  obtain ⟨m1, m2, m3⟩ := hw.mf_spec hh
  set m := mf p w (h+1) with hm
  obtain ⟨hS1, ha1⟩ := stepA1 hw hh hx hU
  have hr1 : r*r + 2*r + 1 ≤ (r+h+1)*(r+h+1) := sqs (by omega)
  have hpr := hw.hpr
  -- inner loop invariant
  have inner : ∀ d, m + d ≤ r → St p r w (i + 1 + 2*d) (h+1) (r+(h+1)) (m+d) (m+d) ∧
      r*r + 2 ≤ a (i + 1 + 2*d) ∧ ND c (i + 1 + 2*d) ∧ MX B (i + 1 + 2*d) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine St_congr hw (τ := 0) (τ' := m) ?_ ?_ (by simp) (by simp) (by omega)
        · intro t _ h2 h3 h4
          by_contra hc
          have := (m3 t h3 h4).1 (by omega); omega
        · rw [show r + (h+1) = r+h+1 by ring]; exact hS1
      · simp only [Nat.mul_zero, Nat.add_zero]; omega
      · simp only [Nat.mul_zero, Nat.add_zero]
        exact hnd.succ (by omega)
      · simp only [Nat.mul_zero, Nat.add_zero]
        exact hM.succ (by omega)
    | succ d ih =>
      intro hd
      obtain ⟨hS, ha2, hnd2, hM2⟩ := ih (by omega)
      have ht := (m3 (m+d) (by omega) (by omega)).2 (by omega)
      obtain ⟨hS3, ha3⟩ := stepA2 hw (by omega) (by omega) (by omega) ht hS
      have htt : (m+d)*(m+d) ≤ r*r := sqm (by omega)
      obtain ⟨hS4, ha4⟩ := stepA3 hw (by omega) (by omega) (by omega) ht hS3
      have hrr : r*r + 2*r + 1 ≤ (r+(h+1))*(r+(h+1)) := sqs (by omega)
      have e : i + 1 + 2*(d+1) = i + 1 + 2*d + 1 + 1 := by ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e, show m + (d+1) = m + d + 1 by ring]; exact hS4
      · rw [e, ha4]; omega
      · rw [e]
        refine (hnd2.succ ?_).succ ?_
        · rw [ha3]; omega
        · rw [ha3, ha4]; omega
      · rw [e]
        refine (hM2.succ ?_).succ ?_
        · rw [ha3]; omega
        · rw [ha4]; have : (r+(h+1))*(r+(h+1)) ≤ B := by
            rw [show r + (h+1) = r+h+1 by ring]; exact hBB
          omega
  obtain ⟨hS, ha2, hnd2, hM2⟩ := inner (r - m) (by omega)
  have hrm : m + (r - m) = r := by omega
  rw [hrm] at hS
  obtain ⟨hS5, ha5⟩ := stepA2 hw (t := r) (by omega) (by omega) le_rfl ((m3 r (by omega) le_rfl).2 m2) hS
  have e : i + 2*(r + 1 - m) = i + 1 + 2*(r-m) + 1 := by omega
  rw [e]
  refine ⟨⟨hS5.1, ?_, ?_, ?_⟩, ?_⟩
  · intro v; rw [hS5.2]
  · rw [ha5]; omega
  · refine hnd2.succ ?_
    rw [ha5]; have := sqm (show r ≤ r by rfl); omega
  · refine hM2.succ ?_
    rw [ha5]; have := sqm (show r ≤ r by rfl); have := sqm (show r ≤ r + w r by omega); omega

end partA4


section euler
variable {p r : ℕ} {w : ℕ → ℕ}

def U0 (p r : ℕ) (w : ℕ → ℕ) (v : ℕ) : Prop :=
  (1 ≤ v ∧ v + p ≤ r*r) ∨ ∃ h t, 1 ≤ h ∧ p < t ∧ t ≤ r ∧ h ≤ w t ∧ v + t = (r+h)*(r+h)

def EU (p r : ℕ) (w : ℕ → ℕ) (R : ℕ) (P : ℕ → ℕ → Prop) (i : ℕ) : Prop :=
  ∀ v, v ∈ (state i).2 ↔ U0 p r w v ∨ v + r = R*R ∨
    ∃ x y, r < x ∧ x ≤ R ∧ r < y ∧ y ≤ R ∧ P x y ∧ v + x = y*y

theorem EU_congr {R : ℕ} {P Q : ℕ → ℕ → Prop} {i : ℕ}
    (hPQ : ∀ x y, r < x → x ≤ R → r < y → y ≤ R → (P x y ↔ Q x y)) (h : EU p r w R P i) :
    EU p r w R Q i := by
  intro v; rw [h]
  constructor
  · rintro (h | h | ⟨x, y, a1, a2, a3, a4, a5, a6⟩)
    · left; exact h
    · right; left; exact h
    · right; right; exact ⟨x, y, a1, a2, a3, a4, (hPQ x y a1 a2 a3 a4).1 a5, a6⟩
  · rintro (h | h | ⟨x, y, a1, a2, a3, a4, a5, a6⟩)
    · left; exact h
    · right; left; exact h
    · right; right; exact ⟨x, y, a1, a2, a3, a4, (hPQ x y a1 a2 a3 a4).2 a5, a6⟩

theorem gen_step (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {P : ℕ → ℕ → Prop} {i x y : ℕ}
    (hx : (state i).1 = x) (hU : EU p r w R P i) (hx1 : r < x) (hx2 : x ≤ R) (hy1 : r < y)
    (hy2 : y ≤ R) (hP : ¬ P x y) (hmin : ∀ z, r < z → z < y → P x z) :
    (state (i+1)).1 = y ∧ EU p r w R (fun x' y' => P x' y' ∨ (x' = x ∧ y' = y)) (i+1) ∧
      a (i+1) = y*y - x := by
  have hpr := hw.hpr
  have hwr := hw.wr
  have hrr := Nat.le_mul_self r
  have hr1 : r*r + 2*r + 1 ≤ (r+1)*(r+1) := sqs (by omega)
  have hyy : (r+1)*(r+1) ≤ y*y := sqm (by omega)
  have key := step (y := y) hx (by omega) ?_ ?_
  · refine ⟨key.1, fun v => ?_, key.2.2⟩
    rw [key.2.1, hU]
    constructor
    · rintro (e | h | h | ⟨x', y', a1, a2, a3, a4, a5, a6⟩)
      · right; right; exact ⟨x, y, hx1, hx2, hy1, hy2, Or.inr ⟨rfl, rfl⟩, by omega⟩
      · left; exact h
      · right; left; exact h
      · right; right; exact ⟨x', y', a1, a2, a3, a4, Or.inl a5, a6⟩
    · rintro (h | h | ⟨x', y', a1, a2, a3, a4, a5 | ⟨b1, b2⟩, a6⟩)
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right; exact ⟨x', y', a1, a2, a3, a4, a5, a6⟩
      · left; rw [b1, b2] at a6; omega
  · intro hm
    rw [hU] at hm
    rcases hm with hm | e | ⟨x', y', a1, a2, a3, a4, a5, e⟩
    rcases hm with ⟨_, h2⟩ | ⟨h, t, a1, a2, a3, a4, e⟩
    · omega
    · have hwt : w t ≤ w r := by have := hw.mono' a2 a3 le_rfl; omega
      rcases lt_trichotomy y (r+h) with hl | hl | hl
      · have := sqs hl; omega
      · rw [← hl] at e; omega
      · have := sqs hl; omega
    · rcases Nat.lt_or_ge y R with hl | hl
      · have := sqs hl; omega
      · have : y = R := by omega
        rw [this] at e hyy; omega
    · rcases lt_trichotomy y y' with hl | hl | hl
      · have := sqs hl; omega
      · rw [← hl] at e a5
        have : x' = x := by omega
        rw [this] at a5; exact hP a5
      · have := sqs hl; omega
  · intro z hz
    by_cases hzr : z ≤ r
    · by_cases hzz : z*z ≤ x
      · left; exact hzz
      · right; rw [hU]; left; left
        have := sqm hzr
        constructor <;> omega
    · right; rw [hU]; right; right
      have : (r+1)*(r+1) ≤ z*z := sqm (by omega)
      exact ⟨x, z, hx1, hx2, by omega, by omega, hmin z (by omega) hz, by omega⟩

end euler


section euler2
variable {p r : ℕ} {w : ℕ → ℕ}

theorem MX.mono {B B' i : ℕ} (h : MX B i) (hB : B ≤ B') : MX B' i :=
  fun j h1 h2 => le_trans (h j h1 h2) hB

theorem sq_pred {m : ℕ} (h : 1 ≤ m) : (m-1)*(m-1) + 2*m = m*m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

def Pin (R b e x y : ℕ) : Prop :=
  x < b ∨ y < b ∨ (x = R ∧ y = b) ∨ (x = b ∧ y < e) ∨ (y = b ∧ b < x ∧ x < e)

theorem block (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {c i b : ℕ} (hb1 : r < b)
    (hb2 : b < R) (hx : (state i).1 = R) (hU : EU p r w R (fun x y => x < b ∨ y < b) i)
    (hnd : ND c i) (hval : a i + (b - 1) = R*R) (hM : MX (R*R - r) i) :
    (state (i + 2*(R-b) + 1)).1 = R ∧
      EU p r w R (fun x y => x < b+1 ∨ y < b+1) (i + 2*(R-b) + 1) ∧
      ND c (i + 2*(R-b) + 1) ∧ a (i + 2*(R-b) + 1) + b = R*R ∧
      MX (R*R - r) (i + 2*(R-b) + 1) := by
  have hpr := hw.hpr
  have hwr := hw.wr
  have hrr := Nat.le_mul_self r
  have hr1 : r*r + 2*r + 1 ≤ (r+1)*(r+1) := sqs (by omega)
  have hbb : (r+1)*(r+1) ≤ b*b := sqm (by omega)
  have hbR : b*b + 2*b + 1 ≤ R*R := sqs hb2
  obtain ⟨s1, U1, v1⟩ := gen_step hw hR hx hU (by omega) le_rfl hb1 hb2.le
    (by omega) (fun z _ h2 => Or.inr h2)
  obtain ⟨s2, U2, v2⟩ := gen_step hw hR s1 U1 hb1 hb2.le hb1 hb2.le
    (by omega) (fun z _ h2 => Or.inl (Or.inr h2))
  have nd1 : ND c (i+1) := hnd.succ (by rw [v1]; omega)
  have nd2 : ND c (i+1+1) := nd1.succ (by rw [v1, v2]; omega)
  have m2 : MX (R*R - r) (i+1+1) := (hM.succ (by rw [v1]; omega)).succ (by rw [v2]; omega)
  have inner : ∀ d, b + 1 + d ≤ R → (state (i+2+2*d)).1 = b ∧
      EU p r w R (Pin R b (b+1+d)) (i+2+2*d) ∧ ND c (i+2+2*d) ∧
      a (i+2+2*d) + (b + d) = b*b ∧ MX (R*R - r) (i+2+2*d) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨s2, ?_, nd2, ?_, m2⟩
      · refine EU_congr (fun x y _ _ _ _ => ?_) U2
        unfold Pin; omega
      · simp only [Nat.mul_zero, Nat.add_zero]; rw [show i + 2 = i+1+1 by ring, v2]
        have := Nat.le_mul_self b; omega
    | succ d ih =>
      intro hd
      obtain ⟨t1, T1, n1, w1, M1⟩ := ih (by omega)
      set e := b + 1 + d with he
      have hee : b*b + 2*b + 1 ≤ e*e := sqs (by omega)
      have heR : e*e + 2*e + 1 ≤ R*R := sqs (by omega)
      obtain ⟨t2, T2, w2⟩ := gen_step (y := e) hw hR t1 T1 hb1 hb2.le (by omega) (by omega)
        (by unfold Pin; omega) (fun z _ h2 => by unfold Pin; omega)
      obtain ⟨t3, T3, w3⟩ := gen_step (y := b) hw hR t2 T2 (by omega) (by omega) hb1 hb2.le
        (by unfold Pin; omega) (fun z _ h2 => Or.inl (Or.inr (Or.inl h2)))
      have ei : i + 2 + 2*(d+1) = i + 2 + 2*d + 1 + 1 := by ring
      rw [ei]
      refine ⟨t3, ?_, ?_, ?_, ?_⟩
      · refine EU_congr (fun x y _ _ _ _ => ?_) T3
        unfold Pin; omega
      · exact (n1.succ (by rw [w2]; omega)).succ (by rw [w2, w3]; omega)
      · rw [w3]; omega
      · exact (M1.succ (by rw [w2]; omega)).succ (by rw [w3]; omega)
  obtain ⟨t1, T1, n1, w1, M1⟩ := inner (R - b - 1) (by omega)
  have hR' : b + 1 + (R - b - 1) = R := by omega
  rw [hR'] at T1
  obtain ⟨t2, T2, w2⟩ := gen_step (y := R) hw hR t1 T1 hb1 hb2.le (by omega) le_rfl
    (by unfold Pin; omega) (fun z _ h2 => by unfold Pin; omega)
  have ei : i + 2*(R-b) + 1 = i + 2 + 2*(R - b - 1) + 1 := by omega
  rw [ei]
  refine ⟨t2, ?_, ?_, ?_, ?_⟩
  · refine EU_congr (fun x y _ _ _ _ => ?_) T2
    unfold Pin; omega
  · exact n1.succ (by rw [w2]; omega)
  · rw [w2]; omega
  · exact M1.succ (by rw [w2]; omega)

end euler2


section euler3
variable {p r : ℕ} {w : ℕ → ℕ}

theorem blocks (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {c i0 : ℕ}
    (hx : (state i0).1 = R) (hU : EU p r w R (fun x y => x < r+1 ∨ y < r+1) i0)
    (hnd : ND c i0) (hval : a i0 + r = R*R) (hM : MX (R*R - r) i0) :
    ∀ d, r + 1 + d ≤ R → ∃ j, j + (R - r - d)*(R - r - d) = i0 + (R-r)*(R-r) ∧
      (state j).1 = R ∧ EU p r w R (fun x y => x < r+1+d ∨ y < r+1+d) j ∧ ND c j ∧
      a j + (r + d) = R*R ∧ MX (R*R - r) j := by
  intro d
  induction d with
  | zero => intro _; exact ⟨i0, by simp, hx, hU, hnd, by simpa using hval, hM⟩
  | succ d ih =>
    intro hd
    obtain ⟨j, hj, s1, U1, n1, v1, M1⟩ := ih (by omega)
    have hpr := hw.hpr
    obtain ⟨s2, U2, n2, v2, M2⟩ := block (b := r+1+d) hw hR (by omega) (by omega) s1 U1 n1
      (by rw [show r + 1 + d - 1 = r + d by omega]; exact v1) M1
    refine ⟨j + 2*(R - (r+1+d)) + 1, ?_, s2, ?_, n2, ?_, M2⟩
    · have := sq_pred (m := R - r - d) (by omega)
      rw [show R - r - (d+1) = R - r - d - 1 by omega]
      omega
    · refine EU_congr (fun x y _ _ _ _ => ?_) U2
      omega
    · rw [show r + (d+1) = r + 1 + d by ring]; exact v2

theorem toU0 (hw : WI p r w) {v : ℕ} :
    (BaseOK p r w (w r) (r+1) v ∨ HighSet p r w (w r) r v) ↔ U0 p r w v := by
  unfold BaseOK HighSet U0
  constructor
  · rintro (⟨a1, a2, _⟩ | ⟨h', t, a1, _, a3, a4, a5, _, e⟩)
    · left; exact ⟨a1, a2⟩
    · right; exact ⟨h', t, a1, a3, a4, a5, e⟩
  · rintro (⟨a1, a2⟩ | ⟨h, t, a1, a3, a4, a5, e⟩)
    · left; refine ⟨a1, a2, fun t j h1 h2 _ h4 _ => ?_⟩
      have := hw.mono' h1 h2 le_rfl; omega
    · right
      have := hw.mono' a3 a4 le_rfl
      exact ⟨h, t, a1, by omega, a3, a4, a5, by omega, e⟩

theorem first_step (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {c i : ℕ}
    (hRS : RS c p r w i (w r)) (hM : MX ((r + w r)*(r + w r)) i) :
    (state (i+1)).1 = R ∧ EU p r w R (fun x y => x < r+1 ∨ y < r+1) (i+1) ∧ ND c (i+1) ∧
      a (i+1) + r = R*R ∧ MX (R*R - r) (i+1) := by
  obtain ⟨hx, hU, ha, hnd⟩ := hRS
  have hU' : ∀ v, v ∈ (state i).2 ↔ U0 p r w v := fun v => by rw [hU, toU0 hw]
  have hpr := hw.hpr
  have hwr := hw.wr
  have hrr := Nat.le_mul_self r
  have hRR : (r + w r)*(r + w r) + 2*(r + w r) + 1 ≤ R*R := sqs (by omega)
  have hr2 : r*r ≤ (r + w r)*(r + w r) := sqm (by omega)
  have key := step (y := R) hx (by omega) ?_ ?_
  · refine ⟨key.1, fun v => ?_, ?_, ?_, ?_⟩
    · rw [key.2.1, hU']
      constructor
      · rintro (e | h)
        · right; left; omega
        · left; exact h
      · rintro (h | h | ⟨x, y, a1, _, a3, _, a5, _⟩)
        · right; exact h
        · left; omega
        · exfalso; omega
    · exact hnd.succ (by rw [key.2.2]; omega)
    · rw [key.2.2]; omega
    · exact (hM.mono (by omega)).succ (by rw [key.2.2])
  · rw [hU']
    rintro (⟨_, h2⟩ | ⟨h, t, a1, a2, a3, a4, e⟩)
    · omega
    · have := hw.mono' a2 a3 le_rfl
      have : (r+h)*(r+h) ≤ (r + w r)*(r + w r) := sqm (by omega)
      omega
  · intro z hz
    by_cases hzr : z ≤ r
    · by_cases hzz : z*z ≤ r
      · left; exact hzz
      · right; rw [hU']; left
        have := sqm hzr
        constructor <;> omega
    · right; rw [hU']; right
      refine ⟨z - r, r, by omega, by omega, le_rfl, by omega, ?_⟩
      rw [show r + (z - r) = z by omega]
      have : r*r ≤ z*z := sqm (by omega)
      omega

theorem euler_phase (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {c i : ℕ}
    (hRS : RS c p r w i (w r)) (hM : MX ((r + w r)*(r + w r)) i) :
    (state (i + 1 + (R-r)*(R-r))).1 = R ∧
      EU p r w R (fun _ _ => True) (i + 1 + (R-r)*(R-r)) ∧
      ND c (i + (R-r)*(R-r)) ∧ a (i + (R-r)*(R-r)) = a (i + 1 + (R-r)*(R-r)) + 1 ∧
      a (i+1) + r = R*R ∧ a (i + 1 + (R-r)*(R-r)) + R = R*R ∧
      MX (R*R - r) (i + 1 + (R-r)*(R-r)) := by
  have hpr := hw.hpr
  have hwr := hw.wr
  obtain ⟨s1, U1, n1, v1, M1⟩ := first_step hw hR hRS hM
  obtain ⟨j, hj, s2, U2, n2, v2, M2⟩ := blocks hw hR s1 U1 n1 v1 M1 (R - r - 1) (by omega)
  have h1 : R - r - (R - r - 1) = 1 := by omega
  rw [h1] at hj
  have hj' : j = i + (R-r)*(R-r) := by omega
  subst hj'
  have e1 : r + 1 + (R - r - 1) = R := by omega
  rw [e1] at U2
  have hRR := Nat.le_mul_self R
  obtain ⟨s3, U3, v3⟩ := gen_step (y := R) hw hR s2 U2 (by omega) le_rfl (by omega) le_rfl
    (by omega) (fun z _ h2 => Or.inr h2)
  have e2 : i + 1 + (R-r)*(R-r) = i + (R-r)*(R-r) + 1 := by ring
  rw [e2]
  refine ⟨s3, EU_congr (fun x y _ h2 _ h4 => ?_) U3, n2, ?_, v1, ?_, ?_⟩
  · simp only [iff_true]; omega
  · rw [v3]; omega
  · rw [v3]; omega
  · exact M2.succ (by rw [v3]; omega)

end euler3


section conv
variable {p r : ℕ} {w : ℕ → ℕ}

noncomputable def newW (p r : ℕ) (w : ℕ → ℕ) (R t : ℕ) : ℕ :=
  if t ≤ r + 1 then 1 else 2*(t-1) + mf p w (t-1-r) - R

theorem sq_gap2 {a b : ℕ} (h : a + 2 ≤ b) : a*a + 2*a + 2*b ≤ b*b := by nlinarith

theorem holeW (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {t : ℕ} (h1 : r < t) (h2 : t ≤ R) :
    (t = r + 1 ∧ newW p r w R t = 1) ∨
    (r + 2 ≤ t ∧ newW p r w R t + R = 2*(t-1) + mf p w (t-1-r) ∧ p < mf p w (t-1-r) ∧
      mf p w (t-1-r) ≤ r ∧ ∀ s, p < s → s ≤ r → (t-1-r ≤ w s ↔ mf p w (t-1-r) ≤ s)) := by
  have hpr := hw.hpr
  have hwr := hw.wr
  unfold newW
  by_cases ht : t ≤ r + 1
  · left; rw [if_pos ht]; omega
  · right; rw [if_neg ht]
    obtain ⟨m1, m2, m3⟩ := hw.mf_spec (h := t-1-r) (by omega)
    refine ⟨by omega, by omega, m1, m2, m3⟩

theorem mf_wr (hw : WI p r w) : mf p w (w r) = r := by
  have hpr := hw.hpr
  obtain ⟨m1, m2, m3⟩ := hw.mf_spec (h := w r) le_rfl
  have := hw.mono (r-1) (by omega) (by omega)
  rw [show r - 1 + 1 = r by omega] at this
  have h := m3 (r-1) (by omega) (by omega)
  by_contra hc
  have : mf p w (w r) ≤ r - 1 := by omega
  have := h.2 this
  omega

theorem mf_mono (hw : WI p r w) {h1 h2 : ℕ} (h12 : h1 ≤ h2) (h2r : h2 ≤ w r) :
    mf p w h1 ≤ mf p w h2 := by
  obtain ⟨m1, m2, m3⟩ := hw.mf_spec h2r
  obtain ⟨n1, n2, n3⟩ := hw.mf_spec (le_trans h12 h2r)
  have := (m3 _ m1 m2).2 le_rfl
  exact (n3 _ m1 m2).1 (by omega)

theorem newW_WI (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) : WI r R (newW p r w R) := by
  have hpr := hw.hpr
  have hwr := hw.wr
  have hp := hw.hp
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro t h1 h2
    rcases holeW hw hR h1 h2.le with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, _⟩ <;>
    rcases holeW hw hR (t := t+1) (by omega) (by omega) with ⟨f1, f2⟩ | ⟨f1, f2, f3, f4, _⟩
    · omega
    · rw [show t + 1 - 1 - r = 1 by omega] at f2 f3; omega
    · omega
    · have := mf_mono hw (h1 := t-1-r) (h2 := t+1-1-r) (by omega) (by omega)
      omega
  · rcases holeW hw hR (t := R) (by omega) le_rfl with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, _⟩
    · omega
    · rw [show R - 1 - r = w r by omega, mf_wr hw] at e2; omega
  · intro t h1 h2
    rcases holeW hw hR h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, _⟩ <;> omega
  · rcases holeW hw hR (t := r+1) (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, _⟩ <;> omega

theorem conv_end (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) {v : ℕ} :
    (U0 p r w v ∨ v + r = R*R ∨ ∃ x y, r < x ∧ x ≤ R ∧ r < y ∧ y ≤ R ∧ True ∧ v + x = y*y) ↔
      BaseOK r R (newW p r w R) 0 (R+1) v ∨ HighSet r R (newW p r w R) 0 R v := by
  have hpr := hw.hpr
  have hwr := hw.wr
  have hrr := Nat.le_mul_self r
  have hRR := Nat.le_mul_self R
  have hr1 : (r+1)*(r+1) = r*r + 2*r + 1 := by ring
  have hrR : (r+1)*(r+1) ≤ R*R := sqm (by omega)
  constructor
  · intro hv
    left
    unfold BaseOK
    rcases hv with (⟨a1, a2⟩ | ⟨h, t0, a1, a2, a3, a4, e⟩) | e | ⟨x, y, a1, a2, a3, a4, _, e⟩
    · refine ⟨a1, by omega, fun t j h1 h2 h3 h4 h5 => ?_⟩
      exfalso
      rcases holeW hw hR h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, _⟩
      · subst e1; omega
      · have := sqs2 (show r + 1 < t by omega); omega
    · have hwt := hw.mono' a2 a3 le_rfl
      have hy0 : (r+h)*(r+h) + 2*(r+h) + 1 ≤ R*R := sqs (by omega)
      have := Nat.le_mul_self (r+h)
      refine ⟨by omega, by omega, fun t j h1 h2 h3 h4 h5 => ?_⟩
      exfalso
      rcases lt_trichotomy t (r+h) with hl | hl | hl
      · have := sqs hl; omega
      · rw [hl] at h5; omega
      · rcases holeW hw hR h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, e5⟩
        · omega
        · by_cases ht : t = r + h + 1
          · subst ht
            rw [show r + h + 1 - 1 - r = h by omega] at e2 e5
            have := (e5 t0 a2 a3).1 a4
            have : (r+h+1)*(r+h+1) = (r+h)*(r+h) + 2*(r+h) + 1 := by ring
            omega
          · have := sq_gap2 (show r + h + 2 ≤ t by omega); omega
    · refine ⟨by omega, by omega, fun t j h1 h2 h3 h4 h5 => ?_⟩
      exfalso
      have := sqm h2; omega
    · have hyy : (r+1)*(r+1) ≤ y*y := sqm (by omega)
      have hyR : y*y ≤ R*R := sqm a4
      refine ⟨by omega, by omega, fun t j h1 h2 h3 h4 h5 => ?_⟩
      exfalso
      rcases lt_trichotomy t y with hl | hl | hl
      · have := sqs hl; omega
      · rw [hl] at h5; omega
      · rcases holeW hw hR h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4, e5⟩
        · omega
        · by_cases ht : t = y + 1
          · subst ht
            have : (y+1)*(y+1) = y*y + 2*y + 1 := by ring
            omega
          · have := sq_gap2 (show y + 2 ≤ t by omega); omega
  · rintro (⟨b1, b2, b3⟩ | ⟨h', t, a1, a2, _⟩)
    swap
    · omega
    have noh : ∀ t j, r < t → t ≤ R → 1 ≤ j → j ≤ newW p r w R t → v + R + j = t*t → False :=
      fun t j h1 h2 h3 h4 h5 => by have := b3 t j h1 h2 h3 h4 h5; omega
    by_cases hv1 : v + p ≤ r*r
    · left; left; exact ⟨b1, hv1⟩
    by_cases hv2 : R*R < v + R
    · by_cases hx : R*R - v = r
      · right; left; omega
      · right; right; exact ⟨R*R - v, R, by omega, by omega, by omega, le_rfl, trivial, by omega⟩
    have hex : ∃ y, v + R ≤ y*y := ⟨R, by omega⟩
    classical
    obtain ⟨y, hys, hyR, hymin⟩ : ∃ y, v + R ≤ y*y ∧ y ≤ R ∧ ∀ z, z < y → z*z < v + R :=
      ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (by omega), fun z hz => by
        have := Nat.find_min hex hz; omega⟩
    have hyr : r < y := by
      by_contra hc
      have := sqm (show y ≤ r by omega); omega
    by_cases hve : v + R = y*y
    · right; right; exact ⟨R, y, by omega, le_rfl, hyr, hyR, trivial, hve⟩
    by_cases hy1 : y = r + 1
    · exfalso
      rw [hy1] at hys hve
      exact noh (r+1) 1 (by omega) (by omega) le_rfl
        (by rcases holeW hw hR (t := r+1) (by omega) (by omega) with ⟨_, e2⟩ | ⟨e1, _⟩ <;> omega)
        (by omega)
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    have hzz := hymin z (by omega)
    have hsq : (z+1)*(z+1) = z*z + 2*z + 1 := by ring
    rcases holeW hw hR (t := z+1) (by omega) hyR with ⟨e1, _⟩ | ⟨e1, e2, e3, e4, e5⟩
    · omega
    rw [show z + 1 - 1 - r = z - r by omega] at e2 e3 e4 e5
    by_cases hc : v + mf p w (z - r) ≤ z*z
    · by_cases hxr : r < z*z - v
      · right; right; exact ⟨z*z - v, z, hxr, by omega, by omega, by omega, trivial, by omega⟩
      · left; right
        refine ⟨z - r, z*z - v, by omega, by omega, by omega, ?_, ?_⟩
        · exact (e5 _ (by omega) (by omega)).2 (by omega)
        · rw [show r + (z - r) = z by omega]; omega
    · exfalso
      exact noh (z+1) ((z+1)*(z+1) - R - v) (by omega) hyR (by omega) (by omega) (by omega)

end conv



section phaseS
variable {p r : ℕ} {w : ℕ → ℕ}

def HS (p r : ℕ) (w : ℕ → ℕ) : ℕ := ∑ k ∈ Finset.range (r - p), w (p + 1 + k)

theorem dc (hw : WI p r w) :
    ∑ h ∈ Finset.range (w r), (r + 1 - mf p w (h+1)) = HS p r w := by
  have hpr := hw.hpr
  have hcard : ∀ h ∈ Finset.range (w r), r + 1 - mf p w (h+1) =
      ∑ k ∈ Finset.range (r - p), if h < w (p+1+k) then 1 else 0 := by
    intro h hh
    rw [Finset.mem_range] at hh
    rw [← Finset.card_filter]
    obtain ⟨m1, m2, m3⟩ := hw.mf_spec (h := h+1) (by omega)
    have : (Finset.range (r - p)).filter (fun k => h < w (p+1+k)) =
        Finset.Ico (mf p w (h+1) - p - 1) (r - p) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨k1, k2⟩
        have := (m3 (p+1+k) (by omega) (by omega)).1 (by omega)
        omega
      · rintro ⟨k1, k2⟩
        have := (m3 (p+1+k) (by omega) (by omega)).2 (by omega)
        omega
    rw [this, Nat.card_Ico]; omega
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  unfold HS
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Finset.card_filter]
  have hle : w (p+1+k) ≤ w r := by
    have := hw.mono' (t1 := p+1+k) (t2 := r) (by omega) (by omega) le_rfl; omega
  have : (Finset.range (w r)).filter (fun h => h < w (p+1+k)) = Finset.range (w (p+1+k)) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem rounds (hw : WI p r w) {c B : ℕ} (hB : (r + w r)*(r + w r) ≤ B)
    (h0 : RS c p r w c 0) (hM : MX B c) :
    ∀ h, h ≤ w r → RS c p r w (c + 2 * ∑ k ∈ Finset.range h, (r + 1 - mf p w (k+1))) h ∧
      MX B (c + 2 * ∑ k ∈ Finset.range h, (r + 1 - mf p w (k+1))) := by
  intro h
  induction h with
  | zero => intro _; simpa using ⟨h0, hM⟩
  | succ h ih =>
    intro hh
    obtain ⟨i1, i2⟩ := ih (by omega)
    have := round_step hw (h := h) (by omega) i1 hB i2
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    exact this

theorem newW_sum (hw : WI p r w) {R : ℕ} (hR : R = r + w r + 1) :
    HS r R (newW p r w R) + w r * R + HS p r w = 1 + 3 * (w r) * (r + 1) + w r * (w r - 1) := by
  have hpr := hw.hpr
  have hwr := hw.wr
  rw [← dc hw]
  unfold HS
  rw [show R - r = w r + 1 by omega, Finset.sum_range_succ']
  have h0 : newW p r w R (r + 1 + 0) = 1 := by
    rcases holeW hw hR (t := r+1+0) (by omega) (by omega) with ⟨_, e⟩ | ⟨e1, _⟩
    · exact e
    · omega
  rw [h0]
  have h1 : ∀ k ∈ Finset.range (w r), newW p r w R (r + 1 + (k+1)) + R =
      2*(r+1) + 2*k + mf p w (k+1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases holeW hw hR (t := r+1+(k+1)) (by omega) (by omega) with ⟨e1, _⟩ | ⟨_, e2, _⟩
    · omega
    · rw [show r + 1 + (k + 1) - 1 - r = k + 1 by omega] at e2; omega
  have h2 : ∀ k ∈ Finset.range (w r), mf p w (k+1) + (r + 1 - mf p w (k+1)) = r + 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨m1, m2, _⟩ := hw.mf_spec (h := k+1) (by omega)
    omega
  have s1 := Finset.sum_congr rfl h1
  have s2 := Finset.sum_congr rfl h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at s1 s2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum] at s1
  have s3 := Finset.sum_range_id_mul_two (w r)
  nlinarith


theorem phase (hw : WI p r w) {R c : ℕ} (hR : R = r + w r + 1) (hH : HS p r w + c + p = r*r)
    (h0 : RS c p r w c 0) (hM : MX (r*r - p) c) :
    WI r R (newW p r w R) ∧
    HS r R (newW p r w R) + (c + 2 * HS p r w + 1 + (R-r)*(R-r)) + r = R*R ∧
    RS (c + 2 * HS p r w + 1 + (R-r)*(R-r)) r R (newW p r w R)
      (c + 2 * HS p r w + 1 + (R-r)*(R-r)) 0 ∧
    MX (R*R - r) (c + 2 * HS p r w + 1 + (R-r)*(R-r)) ∧
    ND c (c + 2 * HS p r w + (R-r)*(R-r)) ∧
    a (c + 2 * HS p r w + (R-r)*(R-r)) = a (c + 2 * HS p r w + 1 + (R-r)*(R-r)) + 1 ∧
    a (c + 2 * HS p r w + 1) + r = R*R ∧
    a (c + 2 * HS p r w + 1 + (R-r)*(R-r)) + R = R*R := by
  have hpr := hw.hpr
  have hwr := hw.wr
  have hB : r*r - p ≤ (r + w r)*(r + w r) := by
    have := sqm (show r ≤ r + w r by omega); omega
  obtain ⟨q1, q2⟩ := rounds hw (B := (r + w r)*(r + w r)) le_rfl h0 (hM.mono hB) (w r) le_rfl
  rw [dc hw] at q1 q2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := euler_phase hw hR q1 q2
  have hsum := newW_sum hw hR
  refine ⟨newW_WI hw hR, ?_, ⟨e1, fun v => (e2 v).trans (conv_end hw hR), by omega,
    fun j h1 h2 => by omega⟩, e7, e3, e4, e5, e6⟩
  subst hR
  have hw1 : 1 ≤ w r := by have := hw.wr; have := hw.hp; have := hw.hpr; omega
  obtain ⟨m, hm⟩ : ∃ m, w r = m + 1 := ⟨w r - 1, by omega⟩
  rw [hm] at hsum hwr ⊢
  simp only [Nat.add_sub_cancel] at hsum
  rw [show r + (m + 1) + 1 - r = m + 2 by omega]
  nlinarith
end phaseS
section anal
open Filter Topology

theorem q_lim (R P : ℕ → ℝ) (hR : ∀ n, R (n+1) = 2*R n + P n - 1) (hP : ∀ n, P (n+1) = R n)
    (hP1 : ∀ n, 1 ≤ P n) (hPinf : Tendsto P atTop atTop)
    (hE : (2*R 0-1)^2 - 2*(2*R 0-1)*(2*P 0-1) - (2*P 0-1)^2 = -14) :
    Tendsto (fun n => R n / P n) atTop (𝓝 (1 + Real.sqrt 2)) := by
  have hE2 : ∀ n, ((2*R n-1)^2 - 2*(2*R n-1)*(2*P n-1) - (2*P n-1)^2)^2 = 196 := by
    intro n
    induction n with
    | zero => rw [hE]; norm_num
    | succ n ih =>
      rw [hR, hP, ← ih]; ring
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs1 : (1.4:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have bound : ∀ n, ‖R n / P n - (1 + Real.sqrt 2)‖ ≤ 24 / P n := by
    intro n
    have p1 := hP1 n
    have r1 : 1 ≤ R n := by rw [← hP]; exact hP1 _
    have e := hE2 n
    have hD : |R n ^2 - 2 * R n * P n - P n ^2| ≤ 8 * P n := by
      rw [abs_le]; constructor <;> nlinarith
    set q := R n / P n with hq
    have hqP : q * P n = R n := by rw [hq]; field_simp
    have hq0 : 0 ≤ q := by positivity
    have key : (q - (1 + Real.sqrt 2)) * (q - (1 - Real.sqrt 2)) * P n ^ 2
        = R n ^2 - 2 * R n * P n - P n ^2 := by
      rw [← hqP]; ring_nf; rw [hs]; ring
    rw [Real.norm_eq_abs, le_div_iff₀ (by linarith)]
    have hy : (1:ℝ)/3 ≤ q - (1 - Real.sqrt 2) := by linarith
    have h1 : |q - (1 + Real.sqrt 2)| * (q - (1 - Real.sqrt 2)) * P n ^ 2 ≤ 8 * P n := by
      rw [← key, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < q - (1 - Real.sqrt 2)),
        abs_of_pos (by positivity : (0:ℝ) < P n ^ 2)] at hD
      exact hD
    have ha := abs_nonneg (q - (1 + Real.sqrt 2))
    have h2 : |q - (1 + Real.sqrt 2)| * P n ^ 2 ≤ 24 * P n := by
      nlinarith [mul_nonneg (mul_nonneg ha (sq_nonneg (P n))) (sub_nonneg.2 hy)]
    nlinarith
  have hlim : Tendsto (fun n => 24 / P n) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hPinf
  have := squeeze_zero_norm bound hlim
  simpa using this.add_const (1 + Real.sqrt 2)

theorem ratio_lim (R P X : ℕ → ℝ) (L : ℝ) (hP : ∀ n, P (n+1) = R n)
    (hP1 : ∀ n, 1 ≤ P n) (hPinf : Tendsto P atTop atTop)
    (hq : Tendsto (fun n => R n / P n) atTop (𝓝 L)) (a b c d e f : ℝ)
    (hX : ∀ n, X n = a*R n^2 + b*R n*P n + c*P n^2 + d*R n + e*P n + f)
    (hK : a*L^2 + b*L + c ≠ 0) :
    Tendsto (fun n => X (n+1) / X n) atTop (𝓝 (L^2)) := by
  have hinv : Tendsto (fun n => (P n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hPinf
  have hYe : ∀ n, X n / P n ^ 2 = a*(R n/P n)^2 + b*(R n/P n) + c + d*(R n/P n)*(P n)⁻¹
      + e*(P n)⁻¹ + f*((P n)⁻¹)^2 := by
    intro n
    have := hP1 n
    rw [hX]; field_simp
  have hY : Tendsto (fun n => X n / P n ^ 2) atTop (𝓝 (a*L^2 + b*L + c)) := by
    simp_rw [hYe]
    have := ((((((hq.pow 2).const_mul a).add (hq.const_mul b)).add_const c).add
      ((hq.const_mul d).mul hinv)).add (hinv.const_mul e)).add ((hinv.pow 2).const_mul f)
    simpa using this
  have hY1 : Tendsto (fun n => X (n+1) / P (n+1) ^ 2) atTop (𝓝 (a*L^2 + b*L + c)) :=
    hY.comp (tendsto_add_atTop_nat 1)
  have heq : ∀ n, X (n+1) / X n = (X (n+1) / P (n+1) ^ 2) / (X n / P n ^ 2) * (R n / P n)^2 := by
    intro n
    have := hP1 n
    have := hP1 (n+1)
    rw [hP] at this ⊢
    rw [div_pow, div_div_div_eq, div_mul_div_comm]
    have hR0 : 0 < R n := by linarith
    have hP0 : 0 < P n := by linarith
    rw [show X (n + 1) * P n ^ 2 * R n ^ 2 = X (n+1) * (P n ^ 2 * R n ^ 2) by ring,
      show R n ^ 2 * X n * P n ^ 2 = X n * (P n ^ 2 * R n ^ 2) by ring,
      mul_div_mul_right _ _ (by positivity)]
  simp_rw [heq]
  have := (hY1.div hY hK).mul (hq.pow 2)
  rwa [div_self hK, one_mul] at this

end anal


section glob

def w0 (t : ℕ) : ℕ := if t = 4 then 2 else if t = 5 then 5 else 7

theorem WI0 : WI 3 6 w0 :=
  ⟨by norm_num, by norm_num, fun t h1 h2 => by interval_cases t <;> decide, by decide,
    fun t h1 h2 => by interval_cases t <;> decide, by decide⟩

theorem HS0 : HS 3 6 w0 = 14 := by decide

theorem base_set (v : ℕ) : (BaseOK 3 6 w0 0 7 v ∨ HighSet 3 6 w0 0 6 v) ↔
    (1 ≤ v ∧ v ≤ 33 ∧ v ∉ ({8,9,14,15,16,17,18,23,24,25,26,27,28,29} : Finset ℕ)) := by
  constructor
  · rintro (⟨b1, b2, b3⟩ | ⟨h', t, a1, a2, _⟩)
    · have nh : ∀ t j, 3 < t → t ≤ 6 → 1 ≤ j → j ≤ w0 t → v + 6 + j = t*t → False :=
        fun t j c1 c2 c3 c4 c5 => by have := b3 t j c1 c2 c3 c4 c5; omega
      refine ⟨b1, by omega, fun hv => ?_⟩
      have hv' : (8 ≤ v ∧ v ≤ 9) ∨ (14 ≤ v ∧ v ≤ 18) ∨ (23 ≤ v ∧ v ≤ 29) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
      rcases hv' with h | h | h
      · exact nh 4 (10 - v) (by norm_num) (by norm_num) (by omega) (by simp [w0]; omega) (by omega)
      · exact nh 5 (19 - v) (by norm_num) (by norm_num) (by omega) (by simp [w0]; omega) (by omega)
      · exact nh 6 (30 - v) (by norm_num) (by norm_num) (by omega) (by simp [w0]; omega) (by omega)
    · omega
  · rintro ⟨h1, h2, h3⟩
    left
    refine ⟨h1, by omega, fun t j a1 a2 a3 a4 a5 => ?_⟩
    exfalso; apply h3
    interval_cases t <;> simp [w0] at a4 <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
      omega

theorem RS0 : RS 19 3 6 w0 19 0 := by
  refine ⟨by rw [state19], fun v => ?_, by rw [aval19]; norm_num, fun j h1 h2 => by omega⟩
  rw [base_set, state19]
  by_cases hv : v ≤ 33
  · interval_cases v <;> decide
  · constructor
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · intro h; omega

theorem MX0 : MX (6*6 - 3) 19 := by
  intro j h1 h2
  interval_cases j <;> simp [aval1, aval2, aval3, aval4, aval5, aval6, aval7, aval8, aval9,
    aval10, aval11, aval12, aval13, aval14, aval15, aval16, aval17, aval18, aval19]

def T : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 6, 19)
  | n+1 => ((T n).2.1, 2*(T n).2.1 + (T n).1 - 1,
      (T n).2.2 + 2*((T n).2.1*(T n).2.1 - (T n).1 - (T n).2.2) + 1 +
        ((T n).2.1 + (T n).1 - 1)*((T n).2.1 + (T n).1 - 1))

def pp (n : ℕ) : ℕ := (T n).1
def rr (n : ℕ) : ℕ := (T n).2.1
def cc (n : ℕ) : ℕ := (T n).2.2
def pk (n : ℕ) : ℕ := cc n + 2*(rr n * rr n - pp n - cc n) + 1

theorem pp_succ (n : ℕ) : pp (n+1) = rr n := rfl
theorem rr_succ (n : ℕ) : rr (n+1) = 2 * rr n + pp n - 1 := rfl
theorem cc_succ (n : ℕ) : cc (n+1) = pk n + (rr n + pp n - 1)*(rr n + pp n - 1) := rfl

def Inv (n : ℕ) : Prop := ∃ w, WI (pp n) (rr n) w ∧ HS (pp n) (rr n) w + cc n + pp n = rr n * rr n ∧
  RS (cc n) (pp n) (rr n) w (cc n) 0 ∧ MX (rr n * rr n - pp n) (cc n)

theorem Inv0 : Inv 0 := ⟨w0, WI0, by show HS 3 6 w0 + 19 + 3 = 6 * 6; rw [HS0], RS0, MX0⟩

theorem phaseT (n : ℕ) (hI : Inv n) : Inv (n+1) ∧ ND (cc n) (cc (n+1) - 1) ∧
    a (cc (n+1) - 1) = a (cc (n+1)) + 1 ∧ a (pk n) + rr n = rr (n+1) * rr (n+1) ∧
    a (cc (n+1)) + rr (n+1) = rr (n+1) * rr (n+1) ∧
    MX (rr (n+1) * rr (n+1) - rr n) (cc (n+1)) ∧ pk n < cc (n+1) ∧ cc n + pp n ≤ rr n * rr n := by
  obtain ⟨w, hw, hH, h0, hM⟩ := hI
  have hwr := hw.wr
  have hpr := hw.hpr
  have hR : rr (n+1) = rr n + w (rr n) + 1 := by rw [rr_succ]; omega
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := phase hw hR hH h0 hM
  have e1 : rr (n+1) - rr n = rr n + pp n - 1 := by rw [rr_succ]; omega
  have e2 : HS (pp n) (rr n) w = rr n * rr n - pp n - cc n := by omega
  have ep : cc n + 2 * HS (pp n) (rr n) w + 1 = pk n := by rw [e2]; rfl
  have ec : cc n + 2 * HS (pp n) (rr n) w + 1 + (rr (n+1) - rr n)*(rr (n+1) - rr n) = cc (n+1) := by
    rw [ep, e1, cc_succ]
  have ec' : cc n + 2 * HS (pp n) (rr n) w + (rr (n+1) - rr n)*(rr (n+1) - rr n) = cc (n+1) - 1 := by
    omega
  rw [ec] at f2 f3 f4 f6 f8
  rw [ep] at f7
  rw [ec'] at f5 f6
  refine ⟨⟨newW (pp n) (rr n) w (rr (n+1)), f1, f2, f3, f4⟩, f5, f6, f7, f8, f4, ?_, by omega⟩
  rw [← ec, ← ep]; have := Nat.zero_le ((rr (n+1) - rr n)*(rr (n+1) - rr n))
  have : 1 ≤ rr (n+1) - rr n := by omega
  have := Nat.mul_le_mul this this
  omega

theorem allInv (n : ℕ) : Inv n := by
  induction n with
  | zero => exact Inv0
  | succ n ih => exact (phaseT n ih).1

theorem bounds (n : ℕ) : 3 + n ≤ pp n ∧ pp n + 2 ≤ rr n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pp_succ, rr_succ]; omega

theorem cc_lt (n : ℕ) : cc n < cc (n+1) := by
  rw [cc_succ]; unfold pk; omega

theorem cc_ge (n : ℕ) : 19 + n ≤ cc n := by
  induction n with
  | zero => decide
  | succ n ih => have := cc_lt n; omega

end glob

section fin
open Filter Topology

def chg : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | n+2 => cc n

def pkk : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 10
  | n+3 => pk n

theorem acc (n : ℕ) : a (cc n) + rr n = rr n * rr n := by
  cases n with
  | zero => show a 19 + 6 = 6 * 6; rw [aval19]
  | succ n => exact (phaseT n (allInv n)).2.2.2.2.1

theorem rcast (n : ℕ) : (rr (n+1) : ℝ) = 2 * rr n + pp n - 1 := by
  have := bounds n
  rw [rr_succ, Nat.cast_sub (by omega)]; push_cast; ring

theorem pcast (n : ℕ) : (pp (n+1) : ℝ) = rr n := by rw [pp_succ]

theorem pkcast (n : ℕ) : (pk n : ℝ) = 2 * (rr n : ℝ)^2 - 2 * pp n - cc n + 1 := by
  have h0 := (phaseT n (allInv n)).2.2.2.2.2.2.2
  have h : pk n + cc n + 2 * pp n = 2 * (rr n * rr n) + 1 := by unfold pk; omega
  have := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at this; linarith

theorem ccast (n : ℕ) : (cc n : ℝ) =
    (9 * (rr n:ℝ)^2 - 4 * rr n * pp n + 5 * (pp n:ℝ)^2 + 21 * rr n - 59 * pp n + 20) / 14 := by
  induction n with
  | zero => norm_num [cc, rr, pp, T]
  | succ n ih =>
    have := bounds n
    rw [rcast, pcast, cc_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), pkcast, ih]
    push_cast; ring

theorem acast (n : ℕ) : (a (cc n) : ℝ) = (rr n : ℝ)^2 - rr n := by
  have := congrArg (Nat.cast : ℕ → ℝ) (acc n)
  push_cast at this; linarith

theorem apcast (n : ℕ) : (a (pk n) : ℝ) = (2 * (rr n:ℝ) + pp n - 1)^2 - rr n := by
  have := congrArg (Nat.cast : ℕ → ℝ) (phaseT n (allInv n)).2.2.2.1
  push_cast at this; rw [← rcast]; linarith

theorem main' : ∃ change peak : ℕ → ℕ,
      StrictMono change ∧
      Set.range change = {i : ℕ | 2 ≤ i ∧ a (i - 1) = a i + 1} ∧
      (∀ n, 1 ≤ peak n ∧ peak n < change n ∧
        ∀ i, 1 ≤ i → i < change n → a i ≤ a (peak n)) ∧
      hasPhaseRatio change ∧ hasPhaseRatio (a ∘ change) ∧
      hasPhaseRatio peak ∧ hasPhaseRatio (a ∘ peak) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hP1 : ∀ n, (1:ℝ) ≤ pp n := fun n => by
    have := bounds n; exact_mod_cast (by omega : 1 ≤ pp n)
  have hPinf : Tendsto (fun n => (pp n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by have := bounds n; exact_mod_cast (by omega : n ≤ pp n))
      tendsto_natCast_atTop_atTop
  have hE : (2 * (rr 0:ℝ) - 1)^2 - 2*(2*(rr 0:ℝ)-1)*(2*(pp 0:ℝ)-1) - (2*(pp 0:ℝ)-1)^2 = -14 := by
    norm_num [rr, pp, T]
  have hq := q_lim (fun n => (rr n:ℝ)) (fun n => (pp n:ℝ)) rcast pcast hP1 hPinf hE
  refine ⟨chg, pkk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    match n with
    | 0 => decide
    | 1 => show 5 < cc 0; decide
    | n+2 => exact cc_lt n
  · ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      match n with
      | 0 => simp [chg, aval2, aval3]
      | 1 => simp [chg, aval4, aval5]
      | 2 => show 2 ≤ 19 ∧ a (19 - 1) = a 19 + 1; simp [aval18, aval19]
      | m+3 =>
        show 2 ≤ cc (m+1) ∧ a (cc (m+1) - 1) = a (cc (m+1)) + 1
        have := cc_ge (m+1)
        exact ⟨by omega, (phaseT m (allInv m)).2.2.1⟩
    · rintro ⟨h2, hd⟩
      by_cases hi : i ≤ 19
      · interval_cases i <;> simp [aval1, aval2, aval3, aval4, aval5, aval6, aval7, aval8, aval9,
          aval10, aval11, aval12, aval13, aval14, aval15, aval16, aval17, aval18, aval19] at hd
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · classical
        have hex : ∃ m, i ≤ cc m := ⟨i, by have := cc_ge i; omega⟩
        have hm := Nat.find_spec hex
        have hm0 : Nat.find hex ≠ 0 := by
          intro h; rw [h] at hm; have : cc 0 = 19 := rfl; omega
        obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
        rw [hk] at hm
        have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
        have hnd := (phaseT k (allInv k)).2.1
        by_cases he : i = cc (k+1)
        · exact ⟨k+3, he.symm⟩
        · exact absurd hd (hnd i (by omega) (by omega))
  · intro n
    match n with
    | 0 =>
      refine ⟨by decide, by decide, fun i h1 h2 => ?_⟩
      show a i ≤ a 2
      change i < 3 at h2
      interval_cases i <;> simp [aval1, aval2]
    | 1 =>
      refine ⟨by decide, by decide, fun i h1 h2 => ?_⟩
      show a i ≤ a 4
      change i < 5 at h2
      interval_cases i <;> simp [aval1, aval2, aval3, aval4]
    | 2 =>
      refine ⟨by decide, by decide, fun i h1 h2 => ?_⟩
      show a i ≤ a 10
      rw [aval10]
      exact MX0 i h1 (by change i < 19 at h2; omega)
    | m+3 =>
      have := phaseT m (allInv m)
      show 1 ≤ pk m ∧ pk m < cc (m+1) ∧ ∀ i, 1 ≤ i → i < cc (m+1) → a i ≤ a (pk m)
      refine ⟨by unfold pk; omega, this.2.2.2.2.2.2.1, fun i h1 h2 => ?_⟩
      have h3 := this.2.2.2.2.2.1 i h1 h2.le
      have h4 := this.2.2.2.1
      omega
  · refine (tendsto_add_atTop_iff_nat 2).1 ?_
    have := ratio_lim (fun n => (rr n:ℝ)) (fun n => (pp n:ℝ)) (fun n => (cc n : ℝ)) _ pcast hP1
      hPinf hq (9/14) (-4/14) (5/14) (21/14) (-59/14) (20/14)
      (fun n => by beta_reduce; rw [ccast]; ring) (by apply ne_of_gt; nlinarith)
    exact this
  · refine (tendsto_add_atTop_iff_nat 2).1 ?_
    have := ratio_lim (fun n => (rr n:ℝ)) (fun n => (pp n:ℝ)) (fun n => (a (cc n) : ℝ)) _ pcast
      hP1 hPinf hq 1 0 0 (-1) 0 0
      (fun n => by beta_reduce; rw [acast]; ring) (by apply ne_of_gt; nlinarith)
    exact this
  · refine (tendsto_add_atTop_iff_nat 3).1 ?_
    have := ratio_lim (fun n => (rr n:ℝ)) (fun n => (pp n:ℝ)) (fun n => (pk n : ℝ)) _ pcast hP1
      hPinf hq (19/14) (4/14) (-5/14) (-21/14) (31/14) (-6/14)
      (fun n => by beta_reduce; rw [pkcast, ccast]; ring) (by apply ne_of_gt; nlinarith)
    exact this
  · refine (tendsto_add_atTop_iff_nat 3).1 ?_
    have := ratio_lim (fun n => (rr n:ℝ)) (fun n => (pp n:ℝ)) (fun n => (a (pk n) : ℝ)) _ pcast
      hP1 hPinf hq 4 4 1 (-5) (-2) 1
      (fun n => by beta_reduce; rw [apcast]; ring) (by apply ne_of_gt; nlinarith)
    exact this

end fin
end MO319

theorem OMA.solution : type_of% @OMA.S_mo_319299.main := MO319.main'
