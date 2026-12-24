import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The quotient graph lives on the image of `f`. The vertices of a cycle of length `n` are indexed by
`ZMod n`, and each edge of the cycle is lifted to an edge of `K`. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329 Finset

/-- The graph on the image of `f`. -/
def Q {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (f : V → V) :
    SimpleGraph {w // w ∈ univ.image f} where
  Adj p q := q.1 ≠ p.1 ∧ ∃ a b, K.Adj a b ∧ f a = p.1 ∧ f b = q.1
  symm := ⟨by
    rintro p q ⟨h, a, b, hab, ha, hb⟩
    exact ⟨h.symm, b, a, hab.symm, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The degree of a class is at least the number of other classes joined to it. -/
theorem deg {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (f : V → V)
    (p : {w // w ∈ univ.image f}) [Fintype ((Q K f).neighborSet p)] (T : Finset V)
    (hT : ∀ t ∈ T, t ≠ p.1 ∧ ∃ a b, K.Adj a b ∧ f a = p.1 ∧ f b = t) :
    #T ≤ (Q K f).degree p := by
  have hs : T ⊆ ((Q K f).neighborFinset p).image Subtype.val := by
    intro t ht
    obtain ⟨h1, a, b, hab, ha, hb⟩ := hT t ht
    have htm : t ∈ univ.image f := hb ▸ mem_image_of_mem f (mem_univ b)
    have hadj : (Q K f).Adj p ⟨t, htm⟩ := ⟨h1, a, b, hab, ha, hb⟩
    exact mem_image.mpr ⟨⟨t, htm⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  exact (card_le_card hs).trans card_image_le

/-- A cycle of length `n` as an injective map on `ZMod n`. -/
theorem index {U : Type} {J : SimpleGraph U} {u : U} (p : J.Walk u u) (hp : p.IsCycle) (n : ℕ)
    (hn : p.length = n) :
    ∃ c : ZMod n → U, c.Injective ∧ ∀ i, J.Adj (c i) (c (i + 1)) := by
  have h3 := hp.three_le_length
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  refine ⟨fun i => p.getVert i.val, ?_, ?_⟩
  · intro i j hij
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    refine ZMod.val_injective n (hp.getVert_injOn' ?_ ?_ hij)
    · rw [Set.mem_ofPred_eq]; omega
    · rw [Set.mem_ofPred_eq]; omega
  · intro i
    have hi := ZMod.val_lt i
    have h := p.adj_getVert_succ (i := i.val) (by omega)
    have h1 : (1 : ZMod n).val = 1 := ZMod.val_one n
    by_cases hlt : i.val + 1 < n
    · have he : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add_of_lt (by rw [h1]; exact hlt), h1]
      show J.Adj (p.getVert i.val) (p.getVert (i + 1).val)
      rw [he]; exact h
    · have he : (i + 1).val = 0 := by
        rw [ZMod.val_add, h1, show i.val + 1 = n by omega, Nat.mod_self]
      show J.Adj (p.getVert i.val) (p.getVert (i + 1).val)
      rw [he, SimpleGraph.Walk.getVert_zero]
      rwa [show i.val + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ _ K _ f hf hdeg
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  refine ⟨{w // w ∈ Finset.univ.image f}, Finset.Subtype.fintype _,
    ⟨⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩⟩, Q K f,
    fun _ _ => Classical.propDecidable _, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe, ← Finset.card_univ]
    refine lt_of_le_of_ne Finset.card_image_le fun h => hf ?_
    exact fun a b hab => Finset.card_image_iff.mp h (by simp) (by simp) hab
  · rintro ⟨w, hw⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    refine (hdeg v).trans ?_
    have key := deg K f ⟨f v, hw⟩ {w | w ≠ f v ∧ ∃ a b, K.Adj a b ∧ f a = f v ∧ f b = w}
      fun t ht => (Finset.mem_filter.mp ht).2
    first
      | exact key
      | convert key
  · rintro ⟨u, p, k, hp, hk⟩
    obtain ⟨c, hc, hadj⟩ := index p hp _ hk
    choose x y hxy hx hy using fun i => (hadj i).2
    refine ⟨k, x, y, ?_, ?_, fun i => ⟨hxy i, (hy i).trans (hx (i + 1)).symm⟩⟩
    · have h3 := hp.three_le_length
      rw [hk] at h3
      by_contra hlt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> norm_num at h3
    · intro i j hij
      exact hc (Subtype.ext ((hx i).symm.trans (Eq.trans hij (hx j))))
