import OMAStatements.S_mo_347876
import Mathlib.Data.Nat.Find

open OMA.S_mo_347876

namespace OMA.P_mo_347876

theorem minimum {d} {f : HomogPoly d} {v} :
    IsFlagVal f v ↔ f.coeff v.1 v.2 ≠ 0 ∧
      ∀ i j, f.coeff i j ≠ 0 → lexLe v (i, j) := by
  unfold IsFlagVal lexLe
  constructor
  · rintro ⟨hx, hy, hn⟩
    refine ⟨hn, fun i j h => ?_⟩
    by_cases hi : i = v.1
    · subst i
      exact Or.inr ⟨rfl, Nat.le_of_not_gt (fun hj => h (hy j hj))⟩
    · have := Nat.le_of_not_gt (fun hj => h (hx i j hj))
      exact Or.inl (by omega)
  · rintro ⟨hn, h⟩
    refine ⟨fun i j hi => ?_, fun j hj => ?_, hn⟩
    · by_contra hz
      have := h i j hz
      simp only at this
      omega
    · by_contra hz
      have := h v.1 j hz
      simp only at this
      omega

theorem uniqueVal {d} {f : HomogPoly d} {v w} (hv : IsFlagVal f v)
    (hw : IsFlagVal f w) : w = v := by
  have h := (minimum.mp hv).2 _ _ (minimum.mp hw).1
  have h' := (minimum.mp hw).2 _ _ (minimum.mp hv).1
  unfold lexLe at h h'
  exact Prod.ext (by omega) (by omega)

theorem sumZero {n : ℕ} {f : ℕ → ℤ} (h : ∀ k ≤ n, f k = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [sumRange, ih (fun k hk => h k (by omega)), h _ (by omega)]
    rfl

theorem sumOne {n a : ℕ} {f : ℕ → ℤ} (ha : a ≤ n)
    (h : ∀ k ≤ n, k ≠ a → f k = 0) : sumRange n f = f a := by
  induction n with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ n ih =>
    rw [sumRange]
    by_cases he : a = n + 1
    · rw [sumZero (fun k hk => h k (by omega) (by omega)), he, zero_add]
    · rw [ih (by omega) (fun k hk => h k (by omega)), h (n + 1) (by omega) (by omega), add_zero]

theorem bounds {d e} {f : HomogPoly d} {g : HomogPoly e} {a b c z i j p q : ℕ}
    (hf : IsFlagVal f (a, b)) (hg : IsFlagVal g (c, z))
    (hp : p ≤ i) (hq : q ≤ j)
    (h : f.coeff p q * g.coeff (i - p) (j - q) ≠ 0) :
    a + c ≤ i ∧ (i = a + c → p = a ∧ b ≤ q ∧ z ≤ j - q) := by
  have hx := (minimum.mp hf).2 p q (fun he => h (by rw [he, zero_mul]))
  have hy := (minimum.mp hg).2 (i - p) (j - q) (fun he => h (by rw [he, mul_zero]))
  unfold lexLe at hx hy
  simp only at hx hy
  exact ⟨by omega, fun hi => ⟨by omega, by omega, by omega⟩⟩

theorem productVal {d e} {f : HomogPoly d} {g : HomogPoly e} {a b c z : ℕ}
    (hf : IsFlagVal f (a, b)) (hg : IsFlagVal g (c, z)) :
    IsFlagVal (polyMul f g) (a + c, b + z) := by
  have lower (i j : ℕ) (hi : i < a + c ∨ i = a + c ∧ j < b + z) :
      (polyMul f g).coeff i j = 0 := by
    apply sumZero
    intro p hp
    apply sumZero
    intro q hq
    by_contra hn
    obtain ⟨hx, hy⟩ := bounds hf hg hp hq hn
    rcases hi with hi | ⟨hi, hj⟩
    · omega
    · obtain ⟨_, _, _⟩ := hy hi
      omega
  refine ⟨fun i j hi => lower i j (Or.inl hi), fun j hj => lower _ _ (Or.inr ⟨rfl, hj⟩), ?_⟩
  change sumRange (a + c) (fun p => sumRange (b + z)
    (fun q => f.coeff p q * g.coeff (a + c - p) (b + z - q))) ≠ 0
  rw [sumOne (a := a) (by omega)]
  · rw [sumOne (a := b) (by omega)]
    · have hc : a + c - a = c := by omega
      have hz : b + z - b = z := by omega
      rw [hc, hz]
      exact mul_ne_zero hf.2.2 hg.2.2
    · intro q hq hqb
      by_contra hn
      obtain ⟨_, hy⟩ := bounds hf hg (show a ≤ a + c by omega) hq hn
      obtain ⟨_, _, _⟩ := hy rfl
      omega
  · intro p hp hpa
    apply sumZero
    intro q hq
    by_contra hn
    exact hpa (((bounds hf hg hp hq hn).2 rfl).1)

theorem firstPart : Part1 := by
  refine ⟨?_, fun _ _ _ => minimum, ?_, ?_⟩
  · classical
    intro d f hn
    have hx : ∃ i, ∃ j, f.coeff i j ≠ 0 := hn
    let a := Nat.find hx
    have hy : ∃ j, f.coeff a j ≠ 0 := Nat.find_spec hx
    let b := Nat.find hy
    have hb : f.coeff a b ≠ 0 := Nat.find_spec hy
    have hv : IsFlagVal f (a, b) :=
      ⟨fun i j hi => by_contra (fun h => Nat.find_min hx hi ⟨j, h⟩),
       fun j hj => by_contra (fun h => Nat.find_min hy hj h), hb⟩
    exact ⟨(a, b), hv, Nat.le_of_not_gt (fun h => hb (f.support a b h)),
      fun _ hw => uniqueVal hv hw⟩
  · rintro d e f g ⟨a, b⟩ ⟨c, z⟩ hf hg
    exact productVal hf hg
  · intro d f g v w u hf hg hu
    refine ⟨?_, fun h => ?_⟩
    · by_cases hz : f.coeff u.1 u.2 = 0
      · exact Or.inr ((minimum.mp hg).2 _ _ (by simpa [polyAdd, hz] using hu.2.2))
      · exact Or.inl ((minimum.mp hf).2 _ _ hz)
    · have hv : IsFlagVal (polyAdd f g) v := by
        unfold lexLt at h
        rcases h with h | ⟨h, h'⟩
        · exact ⟨fun i j hi => by simp [polyAdd, hf.1 i j hi, hg.1 i j (by omega)],
            fun j hj => by simp [polyAdd, hf.2.1 j hj, hg.1 _ _ h],
            by simpa [polyAdd, hg.1 _ _ h] using hf.2.2⟩
        · have hz : g.coeff v.1 v.2 = 0 := h ▸ hg.2.1 v.2 h'
          exact ⟨fun i j hi => by simp [polyAdd, hf.1 i j hi, hg.1 i j (by omega)],
            fun j hj => by simp [polyAdd, hf.2.1 j hj, h ▸ hg.2.1 j (by omega)],
            by simpa [polyAdd, hz] using hf.2.2⟩
      exact uniqueVal hv hu

theorem realizes (d a b : ℕ) : (∃ f : HomogPoly d, IsFlagVal f (a, b)) ↔ a + b ≤ d := by
  constructor
  · rintro ⟨f, h⟩
    exact Nat.le_of_not_gt (fun he => h.2.2 (f.support a b he))
  · intro h
    refine ⟨polyMonom d a b, ?_, ?_, by simp [polyMonom, h]⟩
    · intro i j hi
      simp [polyMonom, show i ≠ a by omega]
    · intro j hj
      simp [polyMonom, show j ≠ b by omega]

theorem secondPart : Part2 := by
  refine ⟨realizes, ?_, ?_, ?_, ?_⟩
  · intro d a b h
    exact ⟨d - (a + b), a, b, by omega, rfl, rfl⟩
  · intro k p q hk
    constructor
    · rintro ⟨m, hm, h⟩
      have h' := (realizes _ _ _).mp h
      rw [← Nat.mul_add] at h'
      exact Nat.le_of_mul_le_mul_left h' hm
    · intro h
      exact ⟨1, by omega, (realizes _ _ _).mpr (by simpa using h)⟩
  · intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [simplexCount, Nat.mul_add, ih]
      ring
  · refine ⟨?_, ?_, by decide⟩
    · intro i j h
      simp [moExamplePoly, polyAdd, polySmul, polyMonom, show i ≠ 3 by omega,
        show i ≠ 2 by omega]
    · intro j h
      simp [moExamplePoly, polyAdd, polySmul, polyMonom, show j ≠ 2 by omega,
        show j ≠ 1 by omega]

theorem thirdPart : Part3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨f.coeff 0 0 - f.coeff 1 0 - f.coeff 0 1, f.coeff 1 0, f.coeff 0 1, ?_, ?_⟩
    · intro i j
      by_cases h : 1 < i + j
      · rw [f.support i j h]
        exact ((polyAdd (polyAdd (polySmul _ badBasis0) (polySmul _ badBasis1))
          (polySmul _ badBasis2)).support i j h).symm
      · have ht : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [badBasis0, badBasis1, badBasis2, polyMonom, polyAdd, polySmul] <;> omega
    · intro x y z h
      have h0 := h 0 0
      have h1 := h 1 0
      have h2 := h 0 1
      simp [badBasis0, badBasis1, badBasis2, polyMonom, polyAdd, polySmul] at h0 h1 h2
      exact ⟨by omega, by omega, by omega⟩
  all_goals exact ⟨fun _ _ h => by omega, fun _ h => by omega, by decide⟩

theorem fourthPart : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l v w hv hw
    unfold ellipticValSet at *
    obtain ⟨hv, hv'⟩ := hv
    obtain ⟨hw, hw'⟩ := hw
    have hv'' : v = k ∨ v + 2 ≤ k := by omega
    have hw'' : w = l ∨ w + 2 ≤ l := by omega
    omega
  · intro v
    unfold ellipticValSet
    omega
  · intro q p hq
    constructor
    · rintro ⟨m, hm, h⟩
      exact Nat.le_of_mul_le_mul_left h.1 hm
    · intro hp
      refine ⟨2, by omega, ?_⟩
      unfold ellipticValSet
      omega

end OMA.P_mo_347876

theorem OMA.solution : type_of% @OMA.S_mo_347876.main :=
  ⟨OMA.P_mo_347876.firstPart, OMA.P_mo_347876.secondPart,
    OMA.P_mo_347876.thirdPart, OMA.P_mo_347876.fourthPart⟩
