import OMAReductions.R_Green14_W_3_16_R3
import Mathlib
/-!
Reflection split with a fixed orientation at the first unequal pair.
For an avoiding colouring, the reflection pairs that are blue at both ends
must meet every nine-term progression.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1

open Set

private abbrev Point := Icc (1 : ℕ) 238

private def reflect (x : Point) : Point :=
  ⟨239 - x.val, by have := x.property; simp only [mem_Icc] at *; omega⟩

theorem reflect_twice (x : Point) : reflect (reflect x) = x := by
  apply Subtype.ext
  change 239 - (239 - x.val) = x.val
  have := x.property.2
  omega

private def Mono (c : Point → Fin 2) (k : ℕ) (b : Fin 2) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ 238 ∧
    ∀ x : Point, (∃ i < k, x.val = a + i * d) → c x = b

private def Avoids (c : Point → Fin 2) : Prop := ¬ Mono c 3 0 ∧ ¬ Mono c 16 1

private def PairedBlueCover (c : Point → Fin 2) : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 8 * d ≤ 238 →
    ∃ x : Point, (∃ i < 9, x.val = a + i * d) ∧ c x = 1 ∧ c (reflect x) = 1

private def Anchors (c : Point → Fin 2) : Prop :=
  c ⟨114, by decide⟩ = 0 ∧ c ⟨119, by decide⟩ = 0

def H1 : Prop :=
  ∀ c : Point → Fin 2, (∀ x, c (reflect x) = c x) → Anchors c → ¬ Avoids c

def H2 : Prop :=
  ∀ c : Point → Fin 2,
    (∃ x : Point, x.val ≤ 119 ∧ c x = 0 ∧ c (reflect x) = 1 ∧
      ∀ y : Point, y.val < x.val → c (reflect y) = c y) → PairedBlueCover c → ¬ Avoids c

def H3 : Prop :=
  ∀ c : Point → Fin 2, ¬ PairedBlueCover c → Mono c 3 0

def H4 : Prop :=
  ∀ c : Point → Fin 2, (∀ x, c (reflect x) = c x) → ¬ Anchors c → ¬ Avoids c

theorem mono_reflect {c : Point → Fin 2} {k : ℕ} {b : Fin 2}
    (h : Mono (fun x => c (reflect x)) k b) : Mono c k b := by
  obtain ⟨a, d, ha, hd, hab, hc⟩ := h
  refine ⟨239 - (a + (k - 1) * d), d, by omega, hd, by omega, ?_⟩
  rintro x ⟨i, hi, hx⟩
  have hmul : (k - 1 - i) * d + i * d = (k - 1) * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : i ≤ k - 1)]
  have hindex : (reflect x).val = a + (k - 1 - i) * d := by
    change 239 - x.val = _
    omega
  simpa only [reflect_twice] using hc (reflect x) ⟨k - 1 - i, by omega, hindex⟩

theorem mono_finset {c : Point → Fin 2} {k : ℕ} {b : Fin 2} (h : Mono c k b) :
    ∃ s : Finset Point, ({(x : ℕ) | x ∈ s}).IsAPOfLength (k : ℕ∞) ∧
      ∀ x ∈ s, c x = b := by
  obtain ⟨a, d, ha, hd, hbound, hc⟩ := h
  have hb (i : Fin k) : a + i.val * d ∈ Icc (1 : ℕ) 238 := by
    refine ⟨by omega, ?_⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hbound
  exact OMA.R_Green14_W_3_16_R3.progression_finset hd hb c b
    (fun i => hc _ ⟨i.val, i.isLt, rfl⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3.H2 := by
  classical
  intro hpal hnon hcover hpalRest c _
  suffices havoid : ¬ Avoids c by
    by_contra h
    apply havoid
    exact ⟨fun hred => h (Or.inl (mono_finset hred)),
      fun hblue => h (Or.inr (mono_finset hblue))⟩
  by_cases hsym : ∀ x, c (reflect x) = c x
  · by_cases hanchor : Anchors c
    · exact hpal c hsym hanchor
    · exact hpalRest c hsym hanchor
  · push Not at hsym
    let P (n : ℕ) := ∃ x : Point, x.val = n ∧ c (reflect x) ≠ c x
    have he : ∃ n, P n := by
      obtain ⟨x, hx⟩ := hsym
      exact ⟨x.val, x, rfl, hx⟩
    obtain ⟨x, hx, hdiff⟩ := Nat.find_spec he
    have hfirst (y : Point) (hy : y.val < x.val) : c (reflect y) = c y := by
      by_contra hneq
      have hm := Nat.find_min' he (show P y.val from ⟨y, rfl, hneq⟩)
      omega
    have hleft : x.val ≤ 119 := by
      by_contra hn
      have hupper := x.property.2
      have hr : (reflect x).val < x.val := by
        change 239 - x.val < x.val
        omega
      have hh := hfirst (reflect x) hr
      rw [reflect_twice] at hh
      exact hdiff hh.symm
    have hp (b : Fin 2) : b = 0 ∨ b = 1 := by
      fin_cases b <;> simp
    rcases hp (c x) with hc | hc <;> rcases hp (c (reflect x)) with hr | hr
    · exact (hdiff (hr.trans hc.symm)).elim
    · intro ha
      by_cases hcv : PairedBlueCover c
      · exact hnon c ⟨x, hleft, hc, hr, hfirst⟩ hcv ha
      · exact ha.1 (hcover c hcv)
    · let cr : Point → Fin 2 := fun y => c (reflect y)
      have hnorm : cr x = 0 ∧ cr (reflect x) = 1 := by
        exact ⟨hr, by simpa only [cr, reflect_twice] using hc⟩
      have hsame (y : Point) (hy : y.val < x.val) : cr (reflect y) = cr y := by
        simpa only [cr, reflect_twice] using (hfirst y hy).symm
      intro ha
      by_cases hcv : PairedBlueCover cr
      · exact hnon cr ⟨x, hleft, hnorm.1, hnorm.2, hsame⟩ hcv
          ⟨fun hm => ha.1 (mono_reflect hm), fun hm => ha.2 (mono_reflect hm)⟩
      · exact ha.1 (mono_reflect (hcover cr hcv))
    · exact (hdiff (hr.trans hc.symm)).elim

end OMA.R_Green14_W_3_16_R3_H2_R1
