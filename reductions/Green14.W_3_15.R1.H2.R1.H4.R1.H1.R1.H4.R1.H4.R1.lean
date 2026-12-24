import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @para1lel

/-!
Adjoin the blue endpoint 217. A red triple cannot use this new point,
and a blue 15-term progression through it supplies the requested difference.
Thus a counterexample gives a red set T in [0,216] meeting every 15-term
progression of [0,217]. In particular T meets [97,111].

Remove 112 and a witness p of this last intersection. On the remaining
set S, each removed red point b forbids pairs x,y that would complete a
triple with b, either as an endpoint or as a midpoint. Taking x or y
equal to the other removed point also excludes individual positions.
The four obstructions below ask for a triple in S itself or a progression
missed by both S and the removed pair. First exclude 102, then the two
even positions above it, then the two below it. This leaves only the four
odd candidates. Previously excluded positions are deleted at each stage.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1

private lemma exclude (T B C : Finset ℕ) (bound : ∀ x ∈ T, x < 217)
    (free : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = 2 * y → x = y)
    (hits : ∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ∃ t : Fin 15, a + t.val * d ∈ T)
    (anchor : 112 ∈ T) (avoid : ∀ x ∈ B, x ∉ T)
    (obstruction : ∀ p ∈ C, ∀ S : Finset ℕ,
    (∀ x ∈ S, x < 217 ∧ x ≠ p ∧ x ≠ 112 ∧ x ∉ B) →
    (∀ b ∈ ({p, 112} : Finset ℕ), ∀ x ∈ insert p (insert 112 S),
      ∀ y ∈ insert p (insert 112 S), x + b = 2 * y ∨ x + y = 2 * b → x = y) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + z = 2 * y ∧ x ≠ y) ∨
      ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 218 ∧
        ∀ t : Fin 15, a + t.val * d ∉ insert p (insert 112 S)) :
    ∀ p ∈ C, p ∉ T := by
  intro p hp hpt
  let S := (T.erase p).erase 112
  have sub : S ⊆ T := fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  have restore : insert p (insert 112 S) = T := by
    ext x
    by_cases h : x = p
    · simp [h, hpt]
    by_cases h' : x = 112
    · simp [h', anchor]
    simp [S, h, h']
  have domain : ∀ x ∈ S, x < 217 ∧ x ≠ p ∧ x ≠ 112 ∧ x ∉ B := by
    intro x hx
    obtain ⟨hn, hx'⟩ := Finset.mem_erase.mp hx
    exact ⟨bound x (sub hx), (Finset.mem_erase.mp hx').1, hn, fun hb => avoid x hb (sub hx)⟩
  have h := obstruction p hp S domain
  rw [restore] at h
  have compatible : ∀ b ∈ ({p, 112} : Finset ℕ), ∀ x ∈ T, ∀ y ∈ T,
      x + b = 2 * y ∨ x + y = 2 * b → x = y := by
    intro b hb x hx y hy hxy
    have hb' : b ∈ T := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hpt
      · exact anchor
    rcases hxy with he | he
    · exact free x hx y hy b hb' he
    · have := free x hx b hb' y hy he
      omega
  rcases h compatible with ⟨x, hx, y, hy, z, hz, he, hn⟩ | ⟨a, d, hd, he, ha⟩
  · exact hn (free x (sub hx) y (sub hy) z (sub hz) he)
  · obtain ⟨t, ht⟩ := hits a d hd he
    exact ha t ht

def H1 : Prop :=
  ∀ p ∈ ({102} : Finset ℕ), ∀ S : Finset ℕ,
    (∀ x ∈ S, x < 217 ∧ x ≠ p ∧ x ≠ 112 ∧
      x ∉ ({99, 105, 108, 109, 110, 111, 117} : Finset ℕ)) →
    (∀ b ∈ ({p, 112} : Finset ℕ), ∀ x ∈ insert p (insert 112 S),
      ∀ y ∈ insert p (insert 112 S), x + b = 2 * y ∨ x + y = 2 * b → x = y) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + z = 2 * y ∧ x ≠ y) ∨
      ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 218 ∧
        ∀ t : Fin 15, a + t.val * d ∉ insert p (insert 112 S)

def H2 : Prop :=
  ∀ p ∈ ({104, 106} : Finset ℕ), ∀ S : Finset ℕ,
    (∀ x ∈ S, x < 217 ∧ x ≠ p ∧ x ≠ 112 ∧
      x ∉ ({99, 105, 108, 109, 110, 111, 117} ∪ {102} : Finset ℕ)) →
    (∀ b ∈ ({p, 112} : Finset ℕ), ∀ x ∈ insert p (insert 112 S),
      ∀ y ∈ insert p (insert 112 S), x + b = 2 * y ∨ x + y = 2 * b → x = y) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + z = 2 * y ∧ x ≠ y) ∨
      ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 218 ∧
        ∀ t : Fin 15, a + t.val * d ∉ insert p (insert 112 S)

def H3 : Prop :=
  ∀ p ∈ ({98, 100} : Finset ℕ), ∀ S : Finset ℕ,
    (∀ x ∈ S, x < 217 ∧ x ≠ p ∧ x ≠ 112 ∧
      x ∉ ({99, 105, 108, 109, 110, 111, 117} ∪ {102} ∪ {104, 106} : Finset ℕ)) →
    (∀ b ∈ ({p, 112} : Finset ℕ), ∀ x ∈ insert p (insert 112 S),
      ∀ y ∈ insert p (insert 112 S), x + b = 2 * y ∨ x + y = 2 * b → x = y) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + z = 2 * y ∧ x ≠ y) ∨
      ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 218 ∧
        ∀ t : Fin 15, a + t.val * d ∉ insert p (insert 112 S)

def H4 : Prop :=
  ∀ p ∈ ({97, 101, 103, 107} : Finset ℕ), ∀ S : Finset ℕ,
    (∀ x ∈ S, x < 217 ∧ x ≠ p ∧ x ≠ 112 ∧
      x ∉ ({99, 105, 108, 109, 110, 111, 117} ∪ {102} ∪ {104, 106} ∪ {98, 100} : Finset ℕ)) →
    (∀ b ∈ ({p, 112} : Finset ℕ), ∀ x ∈ insert p (insert 112 S),
      ∀ y ∈ insert p (insert 112 S), x + b = 2 * y ∨ x + y = 2 * b → x = y) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + z = 2 * y ∧ x ≠ y) ∨
      ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 218 ∧
        ∀ t : Fin 15, a + t.val * d ∉ insert p (insert 112 S)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro one two three four r h108 h112 gap h99 h105 h117 noRed noBlue
  by_contra noEnd
  let T := (Finset.range 217).filter fun i => r (Fin.ofNat 217 i) = true
  have mem (i : ℕ) : i ∈ T ↔ i < 217 ∧ r (Fin.ofNat 217 i) = true := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
  have bound : ∀ i ∈ T, i < 217 := fun i hi => ((mem i).mp hi).1
  have rising : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → x + z = 2 * y → False := by
    intro x hx y hy z hz hxy he
    obtain ⟨bx, rx⟩ := (mem x).mp hx
    obtain ⟨by', ry⟩ := (mem y).mp hy
    obtain ⟨bz, rz⟩ := (mem z).mp hz
    apply noRed ⟨x, bx⟩ ⟨y - x, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    intro t
    change r (Fin.ofNat 217 (x + t.val * (y - x))) = true
    have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases ht with ht | ht | ht
    · rwa [ht, zero_mul, add_zero]
    · rw [ht, one_mul, Nat.add_sub_of_le hxy.le]
      exact ry
    · rw [ht, show x + 2 * (y - x) = z by omega]
      exact rz
  have free : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = 2 * y → x = y := by
    intro x hx y hy z hz he
    rcases lt_trichotomy x y with hl | h | hg
    · exact (rising x hx y hy z hz hl he).elim
    · exact h
    · exact (rising z hz y hy x hx (by omega) (by omega)).elim
  have hits : ∀ a d : ℕ, 0 < d → a + 14 * d < 218 →
      ∃ t : Fin 15, a + t.val * d ∈ T := by
    intro a d hd hb
    by_contra ha
    have blue (i : ℕ) (hi : i ≤ 14) (hi' : a + i * d < 217) :
        r (Fin.ofNat 217 (a + i * d)) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hr => ha ⟨⟨i, by omega⟩, (mem _).mpr ⟨hi', hr⟩⟩
    by_cases he : a + 14 * d = 217
    · apply noEnd
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      have hp := Nat.mul_lt_mul_of_pos_right t.isLt hd
      change r (Fin.ofNat 217 (217 - (14 - t.val) * d)) = false
      rw [Nat.sub_mul, show 217 - (14 * d - t.val * d) = a + t.val * d by omega]
      exact blue t.val t.isLt.le (by omega)
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by dsimp; omega)
      intro t
      have ht : t.val ≤ 14 := by omega
      have hl := Nat.mul_le_mul_right d ht
      exact blue t.val ht (by omega)
  have anchor : 112 ∈ T := (mem 112).mpr ⟨by decide, h112⟩
  have avoid : ∀ i ∈ ({99, 105, 108, 109, 110, 111, 117} : Finset ℕ), i ∉ T := by
    intro i hi
    have h109 := gap 109 (by decide) (by decide)
    have h110 := gap 110 (by decide) (by decide)
    have h111 := gap 111 (by decide) (by decide)
    have clear (x : ℕ) (h : r (Fin.ofNat 217 x) = false) : x ∉ T :=
      fun ht => Bool.false_ne_true (h.symm.trans ((mem x).mp ht).2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact clear 99 h99
    · exact clear 105 h105
    · exact clear 108 h108
    · exact clear 109 h109
    · exact clear 110 h110
    · exact clear 111 h111
    · exact clear 117 h117
  have more {A B : Finset ℕ} (ha : ∀ i ∈ A, i ∉ T) (hb : ∀ i ∈ B, i ∉ T) :
      ∀ i ∈ A ∪ B, i ∉ T := by
    intro i hi
    exact (Finset.mem_union.mp hi).elim (ha i) (hb i)
  have avoid1 := more avoid
    (exclude T _ {102} bound free hits anchor avoid one)
  have avoid2 := more avoid1
    (exclude T _ {104, 106} bound free hits anchor avoid1 two)
  have avoid3 := more avoid2
    (exclude T _ {98, 100} bound free hits anchor avoid2 three)
  have avoid4 := more avoid3
    (exclude T _ {97, 101, 103, 107} bound free hits anchor avoid3 four)
  obtain ⟨t, ht⟩ := hits 97 1 (by decide) (by decide)
  refine avoid4 _ ?_ ht
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mul_one]
  omega

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1
