import Mathlib

/- Source: https://mathoverflow.net/questions/80532
   This is a planar reduction from Independent Set to Maximum Directed Cut.
   Orient the input edges arbitrarily. The construction adds only pendant
   arcs and isolated labels. The first two conclusions verify preservation
   of planarity and a linear bound on the number of arcs. The threshold
   equivalence gives the reduction, including the offset. For the complexity
   result, see also https://arxiv.org/abs/1810.12277. -/

namespace OMA.S_mo_80532

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Planar {V : Type} (A : Finset (V × V)) : Prop :=
  ∃ p : V ↪ Plane,
    (∀ a b c, (a,b) ∈ A → c ≠ a → c ≠ b → p c ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, (a,b) ∈ A → (c,d) ∈ A →
      (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      ∀ x, x ∈ segment ℝ (p a) (p b) → x ∈ segment ℝ (p c) (p d) →
        (x = p a ∨ x = p b) ∧ (x = p c ∨ x = p d)

def out {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (A.filter fun e => e.1 = v).card
abbrev LeafVertex (n : ℕ) := Fin n ⊕ (Fin n × Option (Fin n))

def gadget {n : ℕ} (A : Finset (Fin n × Fin n)) :
    Finset (LeafVertex n × LeafVertex n) :=
  (A.image fun e => (Sum.inl e.1, Sum.inl e.2)) ∪
  ((Finset.univ.filter fun v : Fin n => out A v = 0).image
    fun v => (Sum.inl v, Sum.inr (v, none))) ∪
  ((Finset.univ.filter fun vk : Fin n × Fin n => vk.2.val < out A vk.1 - 1).image
    fun vk => (Sum.inr (vk.1, some vk.2), Sum.inl vk.1))

def cut {n : ℕ} (A : Finset (LeafVertex n × LeafVertex n)) (t : Finset (LeafVertex n)) : ℕ :=
  (A.filter fun e => e.1 ∈ t ∧ e.2 ∉ t).card

def projects {n : ℕ} (s : Finset (Fin n)) (t : Finset (LeafVertex n)) : Prop :=
  ∀ v, Sum.inl v ∈ t ↔ v ∈ s

def compensated {n : ℕ} (A : Finset (Fin n × Fin n)) (s : Finset (Fin n)) : ℕ :=
  (A.filter fun e => e.1 ∈ s ∧ e.2 ∉ s).card +
  (∑ v ∈ s, (1 - out A v)) +
  (∑ v ∈ Finset.univ \ s, (out A v - 1))

theorem main :
    ∀ (n : ℕ) (A : Finset (Fin n × Fin n)),
  (∀ e ∈ A, e.1 ≠ e.2 ∧ e.swap ∉ A) →
  (Planar A → Planar (gadget A)) ∧
  (gadget A).card ≤ 2*A.card+n ∧
  let offset := ∑ v : Fin n, out A v - 1
  ∀ k : ℕ,
    ((∃ s : Finset (LeafVertex n), k + offset ≤ cut (gadget A) s) ↔
     (∃ s : Finset (Fin n), k ≤ s.card ∧ ∀ e ∈ A, e.1 ∉ s ∨ e.2 ∉ s)) ∧
    (∀ s : Finset (Fin n),
      (∃ t : Finset (LeafVertex n), projects s t ∧ cut (gadget A) t = compensated A s) ∧
      (∀ t : Finset (LeafVertex n), projects s t → cut (gadget A) t ≤ compensated A s)) := by
  sorry

end OMA.S_mo_80532
