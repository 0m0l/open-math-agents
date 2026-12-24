import OMAReductions.R_oeis_a361534_R2
import Mathlib

-- Agent: codex
-- Model: gpt-6-luna

/-!
A new prime divisor is introduced through the product of two distinct primes.
It is larger than every earlier prime, and is the very next term of the sequence.
-/

open OMA.S_oeis_a361534

theorem OMA.solution : OMA.R_oeis_a361534_R2.H3 := by
  classical
  intro a ha0 ha1 ha2 recurrence
  let seen (n : ℕ) (P : ℕ → Prop) := ∃ i < n + 3, P (a i)
  let appears (n p : ℕ) := seen n (· = p)
  let divides (n p : ℕ) := seen n (p ∣ ·)
  let initial (n : ℕ) :=
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → appears n q → appears n p
  let ready (n : ℕ) :=
    ∀ p : ℕ, p.Prime → divides n p → appears n p
  let pending (n r : ℕ) :=
    r.Prime ∧ ¬ appears n r ∧ r ∣ a (n + 2) ∧
    (∀ i < n + 2, ¬ r ∣ a i) ∧
    (∀ q : ℕ, q.Prime → divides n q → q = r ∨ (appears n q ∧ q < r)) ∧
    (∀ q : ℕ, q.Prime → q < r → appears n q)
  have advance (n : ℕ) (P : ℕ → Prop) :
      seen (n + 1) P ↔ seen n P ∨ P (a (n + 3)) := by
    constructor
    · rintro ⟨i, hi, hp⟩
      by_cases h : i < n + 3
      · exact Or.inl ⟨i, h, hp⟩
      · obtain rfl : i = n + 3 := by omega
        exact Or.inr hp
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨n + 3, by omega, hp⟩
  have eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one
  have good (n : ℕ) : initial n ∧ (ready n ∨ ∃ r, pending n r) := by
    induction n with
    | zero =>
      have start (p : ℕ) (hp : p.Prime) (h : divides 0 p) : p = 2 ∨ p = 3 := by
        obtain ⟨i, hi, hd⟩ := h
        change i < 3 at hi
        interval_cases i
        · exact (hp.not_dvd_one (ha0 ▸ hd)).elim
        · exact Or.inl (eq_of_dvd hp (by decide) (ha1 ▸ hd))
        · exact Or.inr (eq_of_dvd hp (by decide) (ha2 ▸ hd))
      constructor
      · intro p q hp hq hpq hseen
        have hdiv : divides 0 q := by
          obtain ⟨i, hi, heq⟩ := hseen
          exact ⟨i, hi, heq.symm ▸ dvd_refl q⟩
        rcases start q hq hdiv with h | h
        · have := hp.two_le
          omega
        · have heq : p = 2 := by have := hp.two_le; omega
          exact ⟨1, by decide, ha1.trans heq.symm⟩
      · left
        intro p hp h
        rcases start p hp h with rfl | rfl
        · exact ⟨1, by decide, ha1⟩
        · exact ⟨2, by decide, ha2⟩
    | succ n ih =>
      obtain ⟨down, state⟩ := ih
      obtain ⟨p, chosen, least⟩ := recurrence n
      have hp := chosen.1
      have pDivides : divides n p := by
        by_cases h₀ : p ∣ a n
        · exact ⟨n, by omega, h₀⟩
        by_cases h₁ : p ∣ a (n + 1)
        · exact ⟨n + 1, by omega, h₁⟩
        by_cases h₂ : p ∣ a (n + 2)
        · exact ⟨n + 2, by omega, h₂⟩
        have := chosen.2.1
        simp [divisibilityCount, h₀, h₁, h₂] at this
      rcases state with old | ⟨r, hr, hrNew, hrLast, hrEarlier, hrMax, hrBelow⟩
      · have pOld := old p hp pDivides
        have composite : ¬ (a (n + 3)).Prime := by
          intro h
          have eq := eq_of_dvd hp h least.1.2.1
          obtain ⟨i, hi, he⟩ := pOld
          exact least.1.2.2 i hi (he.trans eq)
        have nextDown : initial (n + 1) := by
          intro s q hs hq hsq hqSeen
          rcases (advance n (· = q)).mp hqSeen with hqOld | hqNew
          · exact (advance n (· = s)).mpr (Or.inl (down s q hs hq hsq hqOld))
          · exact (composite (hqNew.symm ▸ hq)).elim
        refine ⟨nextDown, ?_⟩
        by_cases allOld : ∀ r : ℕ, r.Prime → r ∣ a (n + 3) → appears n r
        · left
          intro q hq hseen
          rcases (advance n (q ∣ ·)).mp hseen with hout | hdiv
          · exact (advance n (· = q)).mpr (Or.inl (old q hq hout))
          · exact (advance n (· = q)).mpr (Or.inl (allOld q hq hdiv))
        · push Not at allOld
          obtain ⟨r, hr, hrDiv, hrNew⟩ := allOld
          have noEarlier : ¬ divides n r := fun h => hrNew (old r hr h)
          have pNe : p ≠ r := fun he => hrNew (he ▸ pOld)
          have bound {q : ℕ} (hq : q.Prime) (hqNew : ¬ appears n q) :
              a (n + 3) ≤ p * q := by
            apply least.2
            refine ⟨Nat.mul_pos hp.pos hq.pos, dvd_mul_right _ _, ?_⟩
            intro i hi he
            apply hqNew (old q hq ⟨i, hi, ?_⟩)
            rw [he]
            exact dvd_mul_left _ _
          have newTerm : a (n + 3) = p * r :=
            le_antisymm (bound hr hrNew)
              (Nat.le_of_dvd least.1.1
                (hp.dvd_mul_of_dvd_ne pNe hr least.1.2.1 hrDiv))
          have smaller (q : ℕ) (hq : q.Prime) (hqr : q < r) : appears n q := by
            by_contra hqNew
            have hle := bound hq hqNew
            rw [newTerm] at hle
            exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hqr hp.pos)) hle
          have earlierLt (q : ℕ) (hq : q.Prime) (he : appears n q) : q < r := by
            by_contra! h
            rcases lt_or_eq_of_le h with lt | eq
            · exact hrNew (down r q hr hq lt he)
            · exact hrNew (eq.symm ▸ he)
          right
          refine ⟨r, hr, ?_, hrDiv, ?_, ?_, ?_⟩
          · intro h
            rcases (advance n (· = r)).mp h with h | h
            · exact hrNew h
            · exact composite (h.symm ▸ hr)
          · intro i hi hd
            exact noEarlier ⟨i, hi, hd⟩
          · intro q hq hseen
            rcases (advance n (q ∣ ·)).mp hseen with h | h
            · have hqOld := old q hq h
              exact Or.inr ⟨(advance n (· = q)).mpr (Or.inl hqOld), earlierLt q hq hqOld⟩
            · rw [newTerm] at h
              rcases hq.dvd_mul.mp h with hpdiv | hrdiv
              · rw [eq_of_dvd hq hp hpdiv]
                exact Or.inr ⟨(advance n (· = p)).mpr (Or.inl pOld), earlierLt p hp pOld⟩
              · exact Or.inl (eq_of_dvd hq hr hrdiv)
          · intro q hq hqr
            exact (advance n (· = q)).mpr (Or.inl (smaller q hq hqr))
      · have countOne : divisibilityCount (a n) (a (n + 1)) (a (n + 2)) r = 1 := by
          simp [divisibilityCount, hrEarlier n (by omega), hrEarlier (n + 1) (by omega), hrLast]
        have pEq : p = r := by
          rcases hrMax p hp pDivides with he | ⟨_, hlt⟩
          · exact he
          · have hpos := chosen.2.1
            have hmin := chosen.2.2 r hr (by omega)
            omega
        have newTerm : a (n + 3) = r := by
          have hd : r ∣ a (n + 3) := pEq ▸ least.1.2.1
          refine le_antisymm (least.2 ⟨hr.pos, pEq.symm ▸ dvd_refl r, ?_⟩)
            (Nat.le_of_dvd least.1.1 hd)
          intro i hi he
          exact hrNew ⟨i, hi, he⟩
        constructor
        · intro s q hs hq hsq he
          rcases (advance n (· = q)).mp he with h | h
          · exact (advance n (· = s)).mpr (Or.inl (down s q hs hq hsq h))
          · rw [newTerm] at h
            exact (advance n (· = s)).mpr (Or.inl (hrBelow s hs (h.symm ▸ hsq)))
        · left
          intro q hq he
          rcases (advance n (q ∣ ·)).mp he with h | h
          · rcases hrMax q hq h with heq | ⟨hqOld, _⟩
            · exact (advance n (· = q)).mpr (Or.inr (newTerm.trans heq.symm))
            · exact (advance n (· = q)).mpr (Or.inl hqOld)
          · rw [newTerm] at h
            exact (advance n (· = q)).mpr (Or.inr (newTerm.trans (eq_of_dvd hq hr h).symm))
  intro i j hij hi hj
  by_cases hsmall : j < 3
  · interval_cases j <;> interval_cases i <;> norm_num [ha0, ha1, ha2]
  · let n := j - 3
    have hjEq : n + 3 = j := by dsimp [n]; omega
    obtain ⟨p, _, least⟩ := recurrence n
    by_contra! h
    rcases lt_or_eq_of_le h with hlt | heq
    · have seenI : appears n (a i) := ⟨i, by omega, rfl⟩
      obtain ⟨t, ht, hsame⟩ := (good n).1 (a j) (a i) hj hi hlt seenI
      exact least.1.2.2 t ht (hsame.trans (congrArg a hjEq).symm)
    · exact least.1.2.2 i (by omega) (heq.symm.trans (congrArg a hjEq).symm)
