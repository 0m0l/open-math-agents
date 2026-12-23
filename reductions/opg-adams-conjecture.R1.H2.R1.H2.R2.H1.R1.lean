import OMAReductions.R_opg_adams_conjecture_R1_H2_R1_H2_R2
import Mathlib

/-!
# A triangle criterion for Ádám's tournament conjecture

Credit: @TheBeems

Consider a directed triangle a → b → c → a. After reversing a → b, a new
cycle using b → a gives a simple path from a to b. H1 asks for a local
splice certificate. If c is absent, close the path through c. If c occurs,
split at c and close the two segments separately. The two original cycles
then intersect only at c. The encodings need only cover the new cycles.

H2 is a sufficient inequality on the original tournament with no reversals.
Each old cycle using one or two triangle arcs contributes exactly once to
the sum of the three drop counts. The triangle itself contributes three
strict units in the proof, so the integral slack allowed in H2 is two.
The existence of such a triangle is open and could be stronger than the
existence of a single improving arc.

Source: https://www.openproblemgarden.org/op/adams_conjecture
Related single-arc comparison: opg-adams-conjecture.R3.
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H1_R1

open OMA.S_opg_adams_conjecture

def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
  let pairs := fun a b c : Fin n =>
    {p : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) |
      p.1 ∈ cycles adj ∧ p.2 ∈ cycles adj ∧ (c, a) ∈ p.1 ∧ (b, c) ∈ p.2 ∧
        ∀ e ∈ p.1, ∀ d ∈ p.2, e.1 = d.1 → e.1 = c}
  ∀ a b c : Fin n, adj a b → adj b c → adj c a →
    (cycles (reverse adj a b) ∩ {C | (b, a) ∈ C}) ⊆
      (fun D : Finset (Fin n × Fin n) => insert (b, a) ((D.erase (b, c)).erase (c, a))) ''
        (((cycles adj ∩ {C | (b, c) ∈ C}) ∩ {C | (c, a) ∈ C}) \
          {[(a, b), (b, c), (c, a)].toFinset}) ∪
      (fun p : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) =>
        insert (b, a) (p.1.erase (c, a) ∪ p.2.erase (b, c))) '' (pairs a b c)

def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    (¬ ∃ (S : Finset (Fin n)) (a b : Fin n), a ∈ S ∧ b ∉ S ∧ adj a b ∧
      (∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b) ∧ ∃ C ∈ cycles adj, (a, b) ∈ C) →
    (∃ v, (∀ w ≠ v, adj v w) ∨ (∀ w ≠ v, adj w v)) →
  let useArc := fun a b : Fin n => cycles adj ∩ {C | (a, b) ∈ C}
  let pairs := fun a b c : Fin n =>
    {p : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) |
      p.1 ∈ cycles adj ∧ p.2 ∈ cycles adj ∧ (c, a) ∈ p.1 ∧ (b, c) ∈ p.2 ∧
        ∀ e ∈ p.1, ∀ d ∈ p.2, e.1 = d.1 → e.1 = c}
  let drop := fun a b c : Fin n => useArc a b \ {C | (b, c) ∈ C}
  ∃ a b c : Fin n, adj a b ∧ adj b c ∧ adj c a ∧
    (pairs a b c).ncard + (pairs b c a).ncard + (pairs c a b).ncard ≤
    (drop a b c).ncard + (drop b c a).ncard + (drop c a b).ncard + 2

lemma unaffected {n : ℕ} (adj : Fin n → Fin n → Prop)
    (a b : Fin n) (hne : a ≠ b) (hba : ¬ adj b a) :
    cycles (reverse adj a b) \ {C | (b, a) ∈ C} = cycles adj \ {C | (a, b) ∈ C} := by
  ext C
  constructor
  · rintro ⟨⟨l, hn, hl, harcs, rfl⟩, hno⟩
    change (b, a) ∉ (l.zip (l.rotate 1)).toFinset at hno
    constructor
    · refine ⟨l, hn, hl, ?_, rfl⟩
      intro p hp
      rcases harcs p hp with h | h
      · exact h.1
      · have he : p = (b, a) := Prod.ext h.1 h.2
        exact (hno (List.mem_toFinset.mpr (he ▸ hp))).elim
    · change (a, b) ∉ (l.zip (l.rotate 1)).toFinset
      intro h
      have hh : reverse adj a b a b := harcs (a, b) (List.mem_toFinset.mp h)
      simp [reverse, hne] at hh
  · rintro ⟨⟨l, hn, hl, harcs, rfl⟩, hno⟩
    change (a, b) ∉ (l.zip (l.rotate 1)).toFinset at hno
    constructor
    · refine ⟨l, hn, hl, ?_, rfl⟩
      intro p hp
      refine Or.inl ⟨harcs p hp, ?_⟩
      intro h
      have he : p = (a, b) := Prod.ext h.1 h.2
      exact hno (List.mem_toFinset.mpr (he ▸ hp))
    · change (b, a) ∉ (l.zip (l.rotate 1)).toFinset
      intro h
      exact hba (harcs (b, a) (List.mem_toFinset.mp h))

lemma splice_bound {α β : Type} [Finite α] [Finite β]
    (N D : Set α) (P : Set β) (t : α) (f : α → α) (g : β → α)
    (ht : t ∈ D) (h : N ⊆ f '' (D \ {t}) ∪ g '' P) :
    N.ncard + 1 ≤ D.ncard + P.ncard := by
  have h₁ := Set.ncard_le_ncard h (Set.toFinite _)
  have h₂ := Set.ncard_union_le (f '' (D \ {t})) (g '' P)
  have h₃ : (f '' (D \ {t})).ncard ≤ (D \ {t}).ncard :=
    Set.ncard_image_le (Set.toFinite _)
  have h₄ : (g '' P).ncard ≤ P.ncard := Set.ncard_image_le (Set.toFinite _)
  have h₅ := Set.ncard_sdiff_singleton_add_one ht (Set.toFinite _)
  omega

lemma triangle_cycle {n : ℕ} (adj : Fin n → Fin n → Prop) (a b c : Fin n)
    (hab : adj a b) (hbc : adj b c) (hca : adj c a)
    (hne : a ≠ b) (hnf : b ≠ c) (hng : c ≠ a) :
    [(a, b), (b, c), (c, a)].toFinset ∈ cycles adj := by
  refine ⟨[a, b, c], by simp [hne, hnf, Ne.symm hng], by simp, ?_, rfl⟩
  change ∀ p ∈ [(a, b), (b, c), (c, a)], adj p.1 p.2
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hab
  · exact hbc
  · exact hca

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2.H1 := by
  classical
  intro hsplice hsum n adj hn hl ht hnt hcut hdeg hex hv
  let useArc := fun a b : Fin n => cycles adj ∩ {C | (a, b) ∈ C}
  let pairs := fun a b c : Fin n =>
    {p : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) |
      p.1 ∈ cycles adj ∧ p.2 ∈ cycles adj ∧ (c, a) ∈ p.1 ∧ (b, c) ∈ p.2 ∧
        ∀ e ∈ p.1, ∀ d ∈ p.2, e.1 = d.1 → e.1 = c}
  let both := fun a b c : Fin n => useArc b c ∩ {C | (c, a) ∈ C}
  let drop := fun a b c : Fin n => useArc a b \ {C | (b, c) ∈ C}
  have ne (a b : Fin n) (hab : adj a b) : a ≠ b := by
    rintro rfl
    exact hl _ hab
  obtain ⟨a, b, c, hab, hbc, hca, hcount⟩ :=
    hsum n adj hn hl ht hnt hcut hdeg hex hv
  change (pairs a b c).ncard + (pairs b c a).ncard + (pairs c a b).ncard ≤
    (drop a b c).ncard + (drop b c a).ncard + (drop c a b).ncard + 2 at hcount
  by_contra hbad
  have step (x y z : Fin n) (hxy : adj x y) (hyz : adj y z) (hzx : adj z x) :
      (useArc x y).ncard + 1 ≤ (both x y z).ncard + (pairs x y z).ncard := by
    have hne := ne x y hxy
    have hyx := (ht x y hne).mp hxy
    have hle : (cycles adj).ncard ≤ (cycles (reverse adj x y)).ncard :=
      le_of_not_gt (fun hh => hbad ⟨x, y, hxy, hh⟩)
    let N := cycles (reverse adj x y) ∩ {C | (y, x) ∈ C}
    have hN : (useArc x y).ncard ≤ N.ncard := by
      have h₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles adj) {C | (x, y) ∈ C}
      have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard
        (cycles (reverse adj x y)) {C | (y, x) ∈ C}
      rw [unaffected adj x y hne hyx] at h₂
      dsimp only [useArc, N]
      omega
    have hmem : [(x, y), (y, z), (z, x)].toFinset ∈ both x y z :=
      ⟨⟨triangle_cycle adj x y z hxy hyz hzx hne (ne y z hyz) (ne z x hzx),
        show (y, z) ∈ [(x, y), (y, z), (z, x)].toFinset by simp⟩,
        show (z, x) ∈ [(x, y), (y, z), (z, x)].toFinset by simp⟩
    refine (Nat.add_le_add_right hN 1).trans ?_
    exact splice_bound N (both x y z) (pairs x y z) _ _ _ hmem
      (hsplice n adj hl ht x y z hxy hyz hzx)
  have partition (x y z : Fin n) :
      (both x y z).ncard + (drop y z x).ncard = (useArc y z).ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard (useArc y z) {C | (z, x) ∈ C}
  have s₁ := step a b c hab hbc hca
  have s₂ := step b c a hbc hca hab
  have s₃ := step c a b hca hab hbc
  have d₁ := partition a b c
  have d₂ := partition b c a
  have d₃ := partition c a b
  omega

end OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H1_R1
