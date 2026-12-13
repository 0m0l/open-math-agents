import OMAStatements.S_mo_90923
import Mathlib

open OMA.S_mo_90923

theorem OMA.mo90923_append {G : Type*} [Group G] {S : Set G} {n k : ℕ} {x y z : G}
    (p : Walk S n x y) (q : Walk S k y z) : Walk S (n + k) x z := by
  induction q with
  | nil => simpa using p
  | step q hs ih => exact Walk.step (ih p) hs

theorem OMA.mo90923_proj {G : Type*} [Group G] {S : Set G} {m n : ℕ}
    {x y : G × Multiplicative (ZMod m)} (w : Walk (axes S m) n x y) :
    ∃ n1 n2 : ℕ, ∃ j : ℤ, n1 + n2 = n ∧ Walk S n1 x.1 y.1 ∧ j.natAbs ≤ n2 ∧
      y.2 = x.2 * Multiplicative.ofAdd (j : ZMod m) := by
  induction w with
  | nil z => exact ⟨0, 0, 0, rfl, Walk.nil _, le_refl _, by simp⟩
  | @step n x y w p hp ih =>
    obtain ⟨n1, n2, j, hs, hG, hj, hb⟩ := ih
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · refine ⟨n1 + 1, n2, j, by omega, ?_, hj, ?_⟩
      · exact Walk.step hG hp1
      · simp [hp2, hb]
    · rcases hp2 with hp2 | hp2
      · refine ⟨n1, n2 + 1, j + 1, by omega, ?_, by omega, ?_⟩
        · simpa [hp1] using hG
        · simp only [Prod.snd_mul, hp2, hb, Int.cast_add, Int.cast_one, ofAdd_add, mul_assoc]
      · refine ⟨n1, n2 + 1, j - 1, by omega, ?_, by omega, ?_⟩
        · simpa [hp1] using hG
        · rw [Prod.snd_mul, hp2, hb, mul_assoc, ← ofAdd_add]
          congr 2
          push_cast; ring

theorem OMA.mo90923_liftG {G : Type*} [Group G] {S : Set G} {m n : ℕ} {g h : G}
    (a : Multiplicative (ZMod m)) (w : Walk S n g h) : Walk (axes S m) n (g, a) (h, a) := by
  induction w with
  | nil z => exact Walk.nil _
  | @step n g' h' w s hs ih =>
    have : ((h' * s, a) : G × Multiplicative (ZMod m)) = (h', a) * (s, 1) := by simp
    rw [this]
    exact Walk.step ih (Or.inl ⟨hs, rfl⟩)

theorem OMA.mo90923_liftZnat {G : Type*} [Group G] {S : Set G} {m : ℕ} (h : G)
    (a : Multiplicative (ZMod m)) (k : ℕ) :
    Walk (axes S m) k (h, a) (h, a * Multiplicative.ofAdd (k : ZMod m)) ∧
    Walk (axes S m) k (h, a) (h, a * Multiplicative.ofAdd (-(k : ZMod m))) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, ofAdd_zero, mul_one]
    exact ⟨Walk.nil _, Walk.nil _⟩
  | succ k ih =>
    constructor
    · have : ((h, a * Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod m)) : G × Multiplicative (ZMod m)) =
          (h, a * Multiplicative.ofAdd (k : ZMod m)) * (1, Multiplicative.ofAdd 1) := by
        simp [mul_assoc, ← ofAdd_add]
      rw [this]
      exact Walk.step ih.1 (Or.inr ⟨rfl, Or.inl rfl⟩)
    · have : ((h, a * Multiplicative.ofAdd (-((k + 1 : ℕ) : ZMod m))) : G × Multiplicative (ZMod m)) =
          (h, a * Multiplicative.ofAdd (-(k : ZMod m))) * (1, Multiplicative.ofAdd (-1)) := by
        rw [Prod.mk_mul_mk, mul_one, mul_assoc, ← ofAdd_add]
        congr 3
        push_cast; ring
      rw [this]
      exact Walk.step ih.2 (Or.inr ⟨rfl, Or.inr rfl⟩)

theorem OMA.mo90923_liftZ {G : Type*} [Group G] {S : Set G} {m : ℕ} (h : G)
    (a : Multiplicative (ZMod m)) (j : ℤ) :
    Walk (axes S m) j.natAbs (h, a) (h, a * Multiplicative.ofAdd (j : ZMod m)) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have := (OMA.mo90923_liftZnat (S := S) h a k).1
    simpa using this
  · have := (OMA.mo90923_liftZnat (S := S) h a k).2
    simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_90923.main := by
  intro G _ _ S _ hgen m _ x r
  classical
  let dG : G → ℕ := fun h => Nat.find (hgen x.1 h)
  have key : ∀ y : Sphere (axes S m) x r,
      y.1.2 = x.2 * Multiplicative.ofAdd (((r - dG y.1.1 : ℕ)) : ZMod m) ∨
      y.1.2 = x.2 * Multiplicative.ofAdd (-((r - dG y.1.1 : ℕ) : ZMod m)) := by
    rintro ⟨⟨h, b⟩, hw, hmin⟩
    obtain ⟨n1, n2, j, hs, hG, hj, hb⟩ := OMA.mo90923_proj hw
    simp only at hG hb ⊢
    have h1 : dG h ≤ n1 := Nat.find_min' _ hG
    have h2 : j.natAbs = n2 := by
      by_contra hne
      have hw' := OMA.mo90923_append (OMA.mo90923_liftG x.2 hG) (OMA.mo90923_liftZ (S := S) h x.2 j)
      rw [← hb] at hw'
      exact hmin _ (by omega) hw'
    have h3 : n1 = dG h := by
      by_contra hne
      have h1' : Nat.find (hgen x.1 h) ≤ n1 := h1
      have hne' : n1 ≠ Nat.find (hgen x.1 h) := hne
      have hw' := OMA.mo90923_append (OMA.mo90923_liftG x.2 (Nat.find_spec (hgen x.1 h)))
        (OMA.mo90923_liftZ (S := S) h x.2 j)
      rw [← hb] at hw'
      exact hmin _ (by omega) hw'
    have hr : r - dG h = j.natAbs := by omega
    rw [hr, hb]
    rcases Int.natAbs_eq j with hj' | hj'
    · left; congr 2; conv_lhs => rw [hj']
      simp
    · right; congr 2; conv_lhs => rw [hj']
      simp
  let Φ : Sphere (axes S m) x r → G × Bool := fun y =>
    (y.1.1, decide (y.1.2 = x.2 * Multiplicative.ofAdd (((r - dG y.1.1 : ℕ)) : ZMod m)))
  have hΦ : Function.Injective Φ := by
    intro y y' hyy
    simp only [Φ, Prod.mk.injEq] at hyy
    obtain ⟨h1, h2⟩ := hyy
    have k1 := key y
    have k2 := key y'
    rw [← h1] at k2 h2
    apply Subtype.ext
    apply Prod.ext h1
    by_cases hA : y.1.2 = x.2 * Multiplicative.ofAdd (((r - dG y.1.1 : ℕ)) : ZMod m)
    · have hA' : y'.1.2 = x.2 * Multiplicative.ofAdd (((r - dG y.1.1 : ℕ)) : ZMod m) := by
        simpa [hA] using h2
      rw [hA, hA']
    · have hA' : ¬ y'.1.2 = x.2 * Multiplicative.ofAdd (((r - dG y.1.1 : ℕ)) : ZMod m) := by
        simpa [hA] using h2
      rw [k1.resolve_left hA, k2.resolve_left hA']
  calc Nat.card (Sphere (axes S m) x r) ≤ Nat.card (G × Bool) := Nat.card_le_card_of_injective Φ hΦ
    _ = 2 * Fintype.card G := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
