import OMAStatements.S_mo_386810

namespace Sol

open OMA.S_mo_386810

section Grp

variable {A : Type} [Lean.Grind.AddCommGroup A]

theorem ac (a b : A) : a + b = b + a := Lean.Grind.AddCommMonoid.add_comm a b

theorem aa (a b c : A) : a + b + c = a + (b + c) := Lean.Grind.AddCommMonoid.add_assoc a b c

theorem a0 (a : A) : a + 0 = a := Lean.Grind.AddCommMonoid.add_zero a

theorem z0 (a : A) : 0 + a = a := Lean.Grind.AddCommMonoid.zero_add a

theorem nac (a : A) : -a + a = 0 := Lean.Grind.AddCommGroup.neg_add_cancel a

theorem anc (a : A) : a + -a = 0 := Lean.Grind.AddCommGroup.add_neg_cancel a

end Grp

theorem clause1 {X I A : Type} [Lean.Grind.AddCommGroup A] (U : I → X → Prop)
    (c : I → I → I → A) (hN : Normal U c) :
    ∀ x i j, U i x → U j x → ∀ a, comp c i i j 0 a = a ∧ comp c i j j a 0 = a ∧
      ∃ b, comp c i j i a b = 0 ∧ comp c j i j b a = 0 := by
  intro x i j hi hj a
  obtain ⟨h1, h2⟩ := hN.1 x i j hi hj
  have h3 : c i j i + c i i j = c j i j + c i j j := hN.2 x i j i j hi hj hi hj
  rw [h1, h2, a0, a0] at h3
  refine ⟨?_, ?_, -a + -(c i j i), ?_, ?_⟩
  · show 0 + a + c i i j = a
    rw [h1, a0, z0]
  · show a + 0 + c i j j = a
    rw [h2, a0, a0]
  · show a + (-a + -(c i j i)) + c i j i = 0
    rw [← aa, anc, z0, nac]
  · show -a + -(c i j i) + a + c j i j = 0
    rw [← h3, aa (-a), ac (-(c i j i)) a, ← aa, nac, z0, nac]

theorem clause2 {X I A : Type} [Lean.Grind.AddCommGroup A] (U : I → X → Prop)
    (c : I → I → I → A) (hN : Normal U c) :
    ∀ x i j k l, U i x → U j x → U k x → U l x → ∀ a b d,
      comp c i k l (comp c i j k a b) d = comp c i j l a (comp c j k l b d) := by
  intro x i j k l hi hj hk hl a b d
  have h : c i j k + c i k l = c j k l + c i j l := hN.2 x i j k l hi hj hk hl
  have e1 : a + b + c i j k + d + c i k l = (a + b + d) + (c i j k + c i k l) := by
    rw [aa (a + b) (c i j k) d, ac (c i j k) d, ← aa (a + b) d (c i j k),
      aa (a + b + d) (c i j k) (c i k l)]
  have e2 : a + (b + d + c j k l) + c i j l = (a + b + d) + (c j k l + c i j l) := by
    rw [← aa a (b + d) (c j k l), ← aa a b d, aa (a + b + d) (c j k l) (c i j l)]
  show a + b + c i j k + d + c i k l = a + (b + d + c j k l) + c i j l
  rw [e1, e2, h]

theorem clause3 {I A : Type} [Lean.Grind.AddCommGroup A] (c : I → I → I → A) :
    ∀ i j k, comp c i j k 0 0 = c i j k := by
  intro i j k
  show 0 + 0 + c i j k = c i j k
  rw [a0, z0]

theorem clause4 {I A : Type} [Lean.Grind.AddCommGroup A] (c : I → I → I → A) :
    ∀ s : I → I → A, ∀ i j k, ∀ w : A,
      comp c i j k (s i j) (s j k) = w + s i k ↔
      w = (s i j + s j k + c i j k) - s i k := by
  intro s i j k w
  show s i j + s j k + c i j k = w + s i k ↔ w = (s i j + s j k + c i j k) - s i k
  constructor
  · intro h
    exact (Lean.Grind.AddCommGroup.sub_eq_iff.mpr h).symm
  · intro h
    exact Lean.Grind.AddCommGroup.sub_eq_iff.mp h.symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_386810.main := by
  intro X I A inst U c hN
  exact ⟨Sol.clause1 U c hN, Sol.clause2 U c hN, Sol.clause3 c, Sol.clause4 c⟩
