import OMAStatements.S_mo_72120
import Mathlib

-- Disproof: the fibres of quot are the GL_2(F_2)-orbits (a, b, a + b are the roots of
-- t^3 + D t + L in characteristic 2) and the branch locus is the line L = 0; on it the fibre
-- over (0, 0) is the single point (0, 0), while the fibre over (1, 0) contains (0, 1) and (1, 0).
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_72120
open OMA.S_mo_72120

noncomputable abbrev g1 : K × K → K × K := fun v => (v.2, v.1)
noncomputable abbrev g2 : K × K → K × K := fun v => (v.1, v.1 + v.2)
noncomputable abbrev g3 : K × K → K × K := fun v => (v.1 + v.2, v.2)
lemma g2m : g2 ∈ nontrivial := by simp [nontrivial]
lemma pz {a : K} : a ^ 2 = 0 → a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1

lemma mz {a b : K} : a * b = 0 → a = 0 ∨ b = 0 := mul_eq_zero.1

/-- Two is zero in K. -/
theorem tz : (2 : K) = 0 := by
  have h : (algebraMap (ZMod 2) K) 2 = 2 := map_ofNat _ 2
  rw [← h]
  have h0 : (2 : ZMod 2) = 0 := by decide
  rw [h0, map_zero]

/-- In characteristic 2 the forms a, b, a + b are the roots of t^3 + D t + L. -/
theorem cb (a b t : K) : (t - a) * (t - b) * (t - (a + b)) =
    t ^ 3 + (a ^ 2 + a * b + b ^ 2) * t + a * b * (a + b) := by
  linear_combination (-(a + b) * t ^ 2 + a * b * t - a * b * (a + b)) * tz

theorem rt {a b t : K} (h : (t - a) * (t - b) * (t - (a + b)) = 0) :
    t = a ∨ t = b ∨ t = a + b := by
  rcases mz h with h' | h'
  · rcases mz h' with h'' | h''
    · exact .inl (sub_eq_zero.1 h'')
    · exact .inr (.inl (sub_eq_zero.1 h''))
  · exact .inr (.inr (sub_eq_zero.1 h'))

/-- The fibres of quot are exactly the orbits of GL_2(F_2). -/
theorem ob (v w : K × K) : quot v = quot w ↔ (w = v ∨ ∃ g ∈ nontrivial, g v = w) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  simp only [quot, Prod.mk.injEq]
  have h2 := tz
  constructor
  · rintro ⟨hD, hL⟩
    have hc : (c - a) * (c - b) * (c - (a + b)) = 0 := by
      linear_combination cb a b c + c * hD + hL - cb c d c
    have hd : (d - a) * (d - b) * (d - (a + b)) = 0 := by
      linear_combination cb a b d + d * hD + hL - cb c d d
    rcases rt hc with h | h | h <;> subst c <;> rcases rt hd with h | h | h <;> subst d
    · have hb : b * (a + b) = 0 := by linear_combination hD + a ^ 2 * h2
      rcases mz hb with h | h
      · subst h
        exact .inr ⟨g2, g2m, by simp⟩
      · have hba : b = a := by linear_combination h - a * h2
        subst hba
        exact .inl ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨g2, by simp [nontrivial], rfl⟩
    · exact .inr ⟨g1, by simp [nontrivial], rfl⟩
    · have ha : a * (a + b) = 0 := by linear_combination hD + b ^ 2 * h2
      rcases mz ha with h | h
      · subst h
        exact .inr ⟨g3, by simp [nontrivial], by simp⟩
      · have hab : a = b := by linear_combination h - b * h2
        subst hab
        exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨fun v => (v.2, v.1 + v.2), by simp [nontrivial], rfl⟩
    · exact .inr ⟨fun v => (v.1 + v.2, v.1), by simp [nontrivial], rfl⟩
    · exact .inr ⟨g3, by simp [nontrivial], rfl⟩
    · have hab : a * b = 0 := by linear_combination hD + (a ^ 2 + 3 * a * b + b ^ 2) * h2
      rcases mz hab with h | h
      · subst h
        exact .inr ⟨g3, by simp [nontrivial], by simp⟩
      · subst h
        exact .inr ⟨g2, g2m, by simp⟩
  · rintro (⟨rfl,rfl⟩ | ⟨g, hg, hgw⟩)
    · exact ⟨rfl,rfl⟩
    simp only [nontrivial, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hgw <;>
      obtain ⟨rfl,rfl⟩ := hgw
    · exact ⟨by ring, by ring⟩
    · exact ⟨by linear_combination (-a ^ 2 - a * b) * h2,
        by linear_combination (-a ^ 3 - a ^ 2 * b) * h2⟩
    · exact ⟨by linear_combination (-a * b - b ^ 2) * h2,
        by linear_combination (-a * b ^ 2 - b ^ 3) * h2⟩
    · exact ⟨by linear_combination (-a * b - b ^ 2) * h2,
        by linear_combination (-a * b ^ 2 - b ^ 3) * h2⟩
    · exact ⟨by linear_combination (-a ^ 2 - a * b) * h2,
        by linear_combination (-a ^ 3 - a ^ 2 * b) * h2⟩

/-- The fibre over the origin is the origin alone. -/
theorem fz : quot ⁻¹' {((0 : K), (0 : K))} = {((0 : K), (0 : K))} := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, quot, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h3⟩
    rcases mz h3 with h4 | h4
    · rcases mz h4 with h5 | h5
      · subst h5
        have hb : b ^ 2 = 0 := by linear_combination h1
        exact ⟨rfl, pz hb⟩
      · subst h5
        have ha : a ^ 2 = 0 := by linear_combination h1
        exact ⟨pz ha, rfl⟩
    · have hb : b = -a := by linear_combination h4
      subst hb
      have ha : a ^ 2 = 0 := by linear_combination h1
      have ha0 : a = 0 := pz ha
      subst ha0
      simp
  · rintro ⟨rfl,rfl⟩
    simp

/-- The branch locus is the line where the second coordinate is 0. -/
theorem be : branchLocus = {P : K × K | P.2 = 0} := by
  ext ⟨D0, L0⟩
  simp only [branchLocus, Set.mem_image]
  show _ ↔ L0 = 0
  constructor
  · rintro ⟨⟨a, b⟩, ⟨g, hg, hfix⟩, hq⟩
    simp only [nontrivial, List.mem_cons, List.not_mem_nil, or_false] at hg
    simp only [quot, Prod.mk.injEq] at hq
    obtain ⟨-, rfl⟩ := hq
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hfix
    · obtain ⟨h1, -⟩ := hfix
      subst h1
      linear_combination b ^ 3 * tz
    · have ha : a = 0 := by linear_combination hfix.2
      subst ha
      ring
    · have hb : b = 0 := by linear_combination hfix.1
      subst hb
      ring
    · have ha : a = 0 := by linear_combination hfix.2
      subst ha
      have hb : b = 0 := hfix.1
      subst hb
      ring
    · have hb : b = 0 := by linear_combination hfix.1
      subst hb
      have ha : a = 0 := hfix.2
      subst ha
      ring
  · intro hL
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq D0 (n := 2) two_pos
    refine ⟨((0 : K), s), ⟨g2, g2m, by simp⟩, ?_⟩
    simp only [quot, Prod.mk.injEq]
    exact ⟨by rw [← hs]; ring, by rw [hL]; ring⟩

theorem nc : ¬ (∀ P ∈ branchLocus, ∀ Q ∈ branchLocus,
    Set.ncard (quot ⁻¹' {P}) = Set.ncard (quot ⁻¹' {Q})) := by
  intro h
  have hP : ((0 : K), (0 : K)) ∈ branchLocus :=
    ⟨((0 : K), (0 : K)), ⟨g1, by simp [nontrivial], by simp⟩, by simp [quot]⟩
  have hQ : ((1 : K), (0 : K)) ∈ branchLocus :=
    ⟨((0 : K), (1 : K)), ⟨g2, g2m, by simp⟩, by simp [quot]⟩
  have h1 := h _ hQ _ hP
  rw [fz, Set.ncard_singleton, Set.ncard_eq_one] at h1
  obtain ⟨x, hx⟩ := h1
  have m1 : ((0 : K), (1 : K)) ∈ quot ⁻¹' {((1 : K), (0 : K))} := by simp [quot]
  have m2 : ((1 : K), (0 : K)) ∈ quot ⁻¹' {((1 : K), (0 : K))} := by simp [quot]
  rw [hx, Set.mem_singleton_iff] at m1 m2
  have h01 := m1.trans m2.symm
  simp only [Prod.mk.injEq] at h01
  exact zero_ne_one h01.1

theorem sl : ¬ ((∀ v w : K × K, quot v = quot w ↔ (w = v ∨ ∃ g ∈ nontrivial, g v = w)) →
    branchLocus = {P : K × K | P.2 = 0} →
    ∀ P ∈ branchLocus, ∀ Q ∈ branchLocus,
      Set.ncard (quot ⁻¹' {P}) = Set.ncard (quot ⁻¹' {Q})) :=
  fun h => nc (h ob be)

end OMA.P_mo_72120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72120.main) := OMA.P_mo_72120.sl
