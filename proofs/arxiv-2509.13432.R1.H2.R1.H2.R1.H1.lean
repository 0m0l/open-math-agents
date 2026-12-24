import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1
import Mathlib

-- Problem: arxiv-2509.13432.R1.H2.R1.H2.R1.H1
-- Credit: @mjkang-estrella
/-!
For a prime number of vertices the hypotheses are contradictory, because such a digraph is
always aligned. Consider the relation "two vertices share an out-neighbour" and the relation
"two vertices share an in-neighbour". The automorphisms supplied by vertex-transitivity
preserve both relations, so they preserve the equivalence classes of their equivalence
closures. Hence all classes of one closure have the same size, and that size divides the prime
number of vertices. Each closure relates two distinct vertices. For in-neighbours, take the two
out-neighbours of any vertex. For out-neighbours, otherwise the out-neighbour map from two
copies of the vertex set would be injective. So the class size is not one, and both closures
relate every pair of vertices. The two closures therefore agree, contradicting the
non-alignment hypothesis.
-/
namespace PrimeAligned
open Finset

theorem eqvGen_map {n : ℕ} {R : Fin n → Fin n → Prop} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ a b, R a b → R (σ a) (σ b)) {a b : Fin n} (h : Relation.EqvGen R a b) :
    Relation.EqvGen R (σ a) (σ b) := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (hσ x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- An equivalence relation preserved by a transitive family of permutations of a set of prime
size, with two distinct related points, relates every pair. -/
theorem total_of_prime {n : ℕ} (hp : n.Prime) (E : Fin n → Fin n → Prop)
    (R : Fin n → Fin n → Prop)
    (hvt : ∀ x y, ∃ σ : Equiv.Perm (Fin n), σ x = y ∧ ∀ u v, E (σ u) (σ v) ↔ E u v)
    (hR : ∀ σ : Equiv.Perm (Fin n), (∀ u v, E (σ u) (σ v) ↔ E u v) →
      ∀ a b, R a b → R (σ a) (σ b))
    {a b : Fin n} (hab : a ≠ b) (hRab : R a b) :
    ∀ x y, Relation.EqvGen R x y := by
  classical
  let C : Fin n → Finset (Fin n) := fun x => univ.filter (fun y => Relation.EqvGen R x y)
  have memC : ∀ x y, y ∈ C x ↔ Relation.EqvGen R x y := by
    intro x y; simp [C]
  have hle : ∀ x y, (C x).card ≤ (C y).card := by
    intro x y
    obtain ⟨σ, hσx, hσE⟩ := hvt x y
    rw [← Finset.card_map σ.toEmbedding]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [memC] at hw ⊢
    rw [← hσx]
    exact eqvGen_map σ (hR σ hσE) hw
  have hc : ∀ x, (C x).card = (C a).card := fun x => le_antisymm (hle x a) (hle a x)
  have hCeq : ∀ x y, C x = C y ↔ Relation.EqvGen R y x := by
    intro x y
    constructor
    · intro h
      have : y ∈ C x := by rw [h, memC]; exact Relation.EqvGen.refl _
      exact Relation.EqvGen.symm _ _ ((memC x y).mp this)
    · intro h
      ext z
      rw [memC, memC]
      constructor
      · intro hz; exact Relation.EqvGen.trans _ _ _ h hz
      · intro hz; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hz
  have hdvd : (C a).card ∣ n := by
    have hsum := Finset.card_eq_sum_card_image C (univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hterm : ∀ t ∈ univ.image C, (univ.filter (fun x => C x = t)).card = (C a).card := by
      intro t ht
      obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp ht
      have : univ.filter (fun x => C x = C x0) = C x0 := by
        ext z
        rw [Finset.mem_filter, hCeq, memC]
        simp
      rw [this, hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hsum
    exact ⟨_, hsum.trans (Nat.mul_comm _ _)⟩
  have htwo : 1 < (C a).card :=
    Finset.one_lt_card.mpr ⟨a, (memC a a).mpr (Relation.EqvGen.refl _), b,
      (memC a b).mpr (Relation.EqvGen.rel _ _ hRab), hab⟩
  have hn : (C a).card = n := by
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · omega
    · exact h
  intro x y
  have hfull : C x = univ := by
    apply Finset.eq_univ_of_card
    rw [hc, hn, Fintype.card_fin]
  exact (memC x y).mp (by rw [hfull]; exact Finset.mem_univ y)

/-- Out-degree two forces two distinct vertices with a common out-neighbour. -/
theorem common_out {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hdeg : ∀ v, {u | E v u}.ncard = 2) :
    ∃ a b, a ≠ b ∧ ∃ z, E a z ∧ E b z := by
  classical
  have h2 := fun v => Set.ncard_eq_two.mp (hdeg v)
  choose o1 o2 hne hset using h2
  have e1 : ∀ v, E v (o1 v) := by
    intro v
    have : o1 v ∈ {u | E v u} := by rw [hset v]; simp
    exact this
  have e2 : ∀ v, E v (o2 v) := by
    intro v
    have : o2 v ∈ {u | E v u} := by rw [hset v]; simp
    exact this
  by_contra hcon
  have key : ∀ a b z, E a z → E b z → a = b := by
    intro a b z ha hb
    by_contra h
    exact hcon ⟨a, b, h, z, ha, hb⟩
  let g : Fin n ⊕ Fin n → Fin n := fun s => Sum.elim o1 o2 s
  have hg : Function.Injective g := by
    intro s t hst
    rcases s with v | v <;> rcases t with w | w <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at hst
    · have := key v w _ (e1 v) (hst ▸ e1 w); rw [this]
    · have hvw := key v w _ (e1 v) (hst ▸ e2 w)
      subst hvw; exact absurd hst (hne v)
    · have hvw := key v w _ (e2 v) (hst ▸ e1 w)
      subst hvw; exact absurd hst.symm (hne v)
    · have := key v w _ (e2 v) (hst ▸ e2 w); rw [this]
  have := Fintype.card_le_of_injective g hg
  simp at this
  omega

/-- Out-degree two gives two distinct vertices with a common in-neighbour. -/
theorem common_in {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hdeg : ∀ v, {u | E v u}.ncard = 2) :
    ∃ a b, a ≠ b ∧ ∃ z, E z a ∧ E z b := by
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.mp (hdeg ⟨0, hn⟩)
  refine ⟨x, y, hxy, ⟨0, hn⟩, ?_, ?_⟩
  · have : x ∈ {u | E ⟨0, hn⟩ u} := by rw [hs]; simp
    exact this
  · have : y ∈ {u | E ⟨0, hn⟩ u} := by rw [hs]; simp
    exact this

theorem aligned_of_prime {n : ℕ} (hn : 0 < n) (hp : n.Prime) (E : Fin n → Fin n → Prop)
    (hvt : ∀ x y, ∃ σ : Equiv.Perm (Fin n), σ x = y ∧ ∀ u v, E (σ u) (σ v) ↔ E u v)
    (hdeg : ∀ v, {u | E v u}.ncard = 2) :
    ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y := by
  obtain ⟨a, b, hab, hR⟩ := common_out hn E hdeg
  obtain ⟨a', b', hab', hR'⟩ := common_in hn E hdeg
  have hout := total_of_prime hp E (fun a b => ∃ z, E a z ∧ E b z) hvt
    (fun σ hσ a b ⟨z, ha, hb⟩ => ⟨σ z, (hσ a z).mpr ha, (hσ b z).mpr hb⟩) hab hR
  have hin := total_of_prime hp E (fun a b => ∃ z, E z a ∧ E z b) hvt
    (fun σ hσ a b ⟨z, ha, hb⟩ => ⟨σ z, (hσ z a).mpr ha, (hσ z b).mpr hb⟩) hab' hR'
  intro x y
  exact ⟨fun _ => hin x y, fun _ => hout x y⟩

end PrimeAligned

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1.H1 := by
  intro n hn E _ _ hvt hdeg _ _ hnal hp _
  exact absurd (PrimeAligned.aligned_of_prime hn hp E hvt hdeg) hnal
