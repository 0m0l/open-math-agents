import OMAStatements.S_mo_326944
import Mathlib

-- Problem: mo-326944
-- Upstream: https://mathoverflow.net/questions/326944
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_326944.H

lemma circ_ext {a b : Circle} (h1 : a.c = b.c) (h2 : a.s = b.s) : a = b := by
  cases a; cases b; simp_all

def C1 : Circle := ⟨1, 0, by norm_num⟩
def Cm : Circle := ⟨-1, 0, by norm_num⟩

lemma unit_cases (a : Circle) (h : a.s = 0) : a = C1 ∨ a = Cm := by
  have := a.unit
  rw [h] at this
  have : (a.c - 1) * (a.c + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp this with h' | h'
  · left; exact circ_ext (by simp [C1]; linarith) (by simp [C1, h])
  · right; exact circ_ext (by simp [Cm]; linarith) (by simp [Cm, h])

def Six : Set Point :=
  {(C1, Cm, C1), (C1, Cm, Cm), (Cm, C1, C1), (Cm, C1, Cm), (Cm, Cm, C1), (Cm, Cm, Cm)}

lemma crit_iff (p : Point) : critical p ↔ p ∈ Six := by
  obtain ⟨x, y, t⟩ := p
  constructor
  · rintro (⟨-, h1, h2⟩ | ⟨hc, h1, h2, h3⟩)
    · have := t.unit; rw [h1, h2] at this; norm_num at this
    · have ht := unit_cases t h3
      have htc : t.c ≠ 0 := by rcases ht with rfl | rfl <;> simp [C1, Cm]
      have hx := unit_cases x (by simpa [htc] using h1)
      have hy := unit_cases y (by simpa [htc] using h2)
      simp only [central] at hc
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp_all [C1, Cm, Six]
  · intro h
    simp only [Six, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    right
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num [central, C1, Cm]

lemma C1_ne : C1 ≠ Cm := by
  intro h; have := congrArg Circle.c h; norm_num [C1, Cm] at this

lemma atI (n : ℕ) (S : Set Point)
    (h : ∀ p ∈ Six, index p = n ↔ p ∈ S) (hS : S ⊆ Six) : atIndex n = S := by
  ext p
  constructor
  · rintro ⟨hc, hi⟩; exact (h p ((crit_iff p).mp hc)).mp hi
  · intro hp; exact ⟨(crit_iff p).mpr (hS hp), (h p (hS hp)).mpr hp⟩

lemma obs : obstruction := by
  intro A B _ f g m₂ m₃ U W g0 hf hg h2 h3
  obtain ⟨a, ha⟩ := hf (1, 0, 0) (by simp [d])
  obtain ⟨c, hc⟩ := hf (0, 1, 0) (by simp [d])
  have e1 : m₂ a a = 0 := by
    apply hg _ (-(U a a))
    have := h2 a a
    rw [ha] at this
    simp only [wedge, d, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.snd_neg] at this ⊢
    norm_num at this ⊢
    refine ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2]⟩
  have e2 : m₂ a c = 0 := by
    apply hg _ ((0, 0, 1) - U a c)
    have := h2 a c
    rw [ha, hc] at this
    simp only [wedge, d, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.snd_sub] at this ⊢
    norm_num at this ⊢
    refine ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2]⟩
  refine ⟨a, c, fun h0 => ?_⟩
  have h := h3 a a c e1 e2
  rw [h0, g0, ha, hc] at h
  have q := h2 a c
  rw [e2, ha, hc, g0] at q
  simp only [wedge, d, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h q
  norm_num at h q
  linarith [h.2.1, q]

end OMA.S_mo_326944.H

theorem OMA.solution : type_of% @OMA.S_mo_326944.main := by
  have key : ∀ (n : ℕ) (S : Set OMA.S_mo_326944.Point),
      (∀ p ∈ OMA.S_mo_326944.H.Six, OMA.S_mo_326944.index p = n ↔ p ∈ S) →
      S ⊆ OMA.S_mo_326944.H.Six → OMA.S_mo_326944.atIndex n = S := OMA.S_mo_326944.H.atI
  have hne := OMA.S_mo_326944.H.C1_ne
  have h0 : OMA.S_mo_326944.atIndex 0 =
      {(OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.Cm)} := by
    apply key
    · intro p hp
      simp only [OMA.S_mo_326944.H.Six, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [OMA.S_mo_326944.index, OMA.S_mo_326944.negCount, OMA.S_mo_326944.H.C1,
          OMA.S_mo_326944.H.Cm, hne, hne.symm]
    · intro p hp; simp only [Set.mem_singleton_iff] at hp; subst hp
      simp [OMA.S_mo_326944.H.Six]
  have h1 : OMA.S_mo_326944.atIndex 1 =
      {(OMA.S_mo_326944.H.C1, OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.Cm),
       (OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.C1, OMA.S_mo_326944.H.Cm)} := by
    apply key
    · intro p hp
      simp only [OMA.S_mo_326944.H.Six, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [OMA.S_mo_326944.index, OMA.S_mo_326944.negCount, OMA.S_mo_326944.H.C1,
          OMA.S_mo_326944.H.Cm, hne, hne.symm]
    · intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> simp [OMA.S_mo_326944.H.Six]
  have h2 : OMA.S_mo_326944.atIndex 2 =
      {(OMA.S_mo_326944.H.C1, OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.C1),
       (OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.C1, OMA.S_mo_326944.H.C1)} := by
    apply key
    · intro p hp
      simp only [OMA.S_mo_326944.H.Six, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [OMA.S_mo_326944.index, OMA.S_mo_326944.negCount, OMA.S_mo_326944.H.C1,
          OMA.S_mo_326944.H.Cm, hne, hne.symm]
    · intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> simp [OMA.S_mo_326944.H.Six]
  have h3 : OMA.S_mo_326944.atIndex 3 =
      {(OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.Cm, OMA.S_mo_326944.H.C1)} := by
    apply key
    · intro p hp
      simp only [OMA.S_mo_326944.H.Six, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [OMA.S_mo_326944.index, OMA.S_mo_326944.negCount, OMA.S_mo_326944.H.C1,
          OMA.S_mo_326944.H.Cm, hne, hne.symm]
    · intro p hp; simp only [Set.mem_singleton_iff] at hp; subst hp
      simp [OMA.S_mo_326944.H.Six]
  have c0 : (OMA.S_mo_326944.atIndex 0).ncard = 1 := by rw [h0]; exact Set.ncard_singleton _
  have c1 : (OMA.S_mo_326944.atIndex 1).ncard = 2 := by
    rw [h1]; exact Set.ncard_pair (by simp [hne])
  have c2 : (OMA.S_mo_326944.atIndex 2).ncard = 2 := by
    rw [h2]; exact Set.ncard_pair (by simp [hne])
  have c3 : (OMA.S_mo_326944.atIndex 3).ncard = 1 := by rw [h3]; exact Set.ncard_singleton _
  refine ⟨?_, c0, c1, c2, c3, ?_, OMA.S_mo_326944.H.obs⟩
  · intro p hp
    have hs := (OMA.S_mo_326944.H.crit_iff p).mp hp
    simp only [OMA.S_mo_326944.H.Six, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [OMA.S_mo_326944.central, OMA.S_mo_326944.H.C1, OMA.S_mo_326944.H.Cm]
  · intro r s t a b c
    omega
