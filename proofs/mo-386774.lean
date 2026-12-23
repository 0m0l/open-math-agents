import OMAStatements.S_mo_386774
import Mathlib.Tactic.Ring

/-!
We derive nonvanishing from face incidence. Summing the two-by-two
minors in a row then gives equality in the common coordinate simplex.
For continuity we paste on the actual closed cells.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_386774

variable {X A : Type} [TopologicalSpace X] [Fintype A]

private theorem positive (p : Patch X A) {x : X} (hx : x ∈ cell p) :
    0 < ∑ b, raw p x b := by
  obtain ⟨a, ha, hface⟩ := p.faces x hx
  apply Finset.sum_pos'
  · exact fun b _ => mul_nonneg (p.hw b) (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)
  · refine ⟨a, Finset.mem_univ _, mul_pos ha (Finset.prod_pos ?_)⟩
    intro j _
    rcases (hx j).eq_or_lt with h | h
    · rw [hface j h.symm, pow_zero]
      exact zero_lt_one
    · exact pow_pos h _

private theorem cell_closed (p : Patch X A) : IsClosed (cell p) := by
  rw [show cell p = ⋂ j, {x | 0 ≤ p.h j x} by ext x; simp [cell]]
  exact isClosed_iInter fun j => isClosed_le continuous_const (p.hc j)

private theorem patch_cont (p : Patch X A) : ContinuousOn (point p) (cell p) := by
  have hc (a : A) : Continuous (fun x => raw p x a) :=
    continuous_const.mul (continuous_finsetProd _ fun j _ => (p.hc j).pow _)
  have hd : Continuous (fun x => ∑ b, raw p x b) := continuous_finsetSum _ fun b _ => hc b
  exact continuousOn_pi.mpr fun a =>
    (hc a).continuousOn.div hd.continuousOn (fun _ hx => (positive p hx).ne')

private theorem same_iff (p q : Patch X A) {x : X} (hp : x ∈ cell p) (hq : x ∈ cell q) :
    point p x = point q x ↔ minors p q x := by
  have hp' := (positive p hp).ne'
  have hq' := (positive q hq).ne'
  constructor
  · intro h a b
    have eq (c : A) := (div_eq_div_iff hp' hq').mp (congrFun h c)
    apply mul_right_cancel₀ hq'
    calc
      _ = raw p x a * (∑ c, raw q x c) * raw q x b := by ring
      _ = raw q x a * (∑ c, raw p x c) * raw q x b := by rw [eq a]
      _ = raw q x a * (raw q x b * ∑ c, raw p x c) := by ring
      _ = _ := by rw [← eq b, mul_assoc]
  · intro h
    funext a
    apply (div_eq_div_iff hp' hq').mpr
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => h a b

end OMA.S_mo_386774

open OMA.S_mo_386774

theorem OMA.solution : type_of% @OMA.S_mo_386774.main := by
  intro X A I _ _ _ g p hg cover
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨f, ⟨_, hf⟩, _⟩ i j x hi hj
      exact (same_iff _ _ hi hj).mp ((hf i x hi).symm.trans (hf j x hj))
    · intro h
      obtain ⟨k, hk⟩ := Classical.axiomOfChoice cover
      let f (x : X) := point (p (k x)) x
      have hf (i : I) (x : X) (hi : x ∈ cell (p i)) : f x = point (p i) x :=
        (same_iff _ _ (hk x) hi).mpr (h _ _ _ (hk x) hi)
      refine ⟨f, ⟨?_, hf⟩, ?_⟩
      · have cov : (⋃ i, cell (p i)) = Set.univ :=
          Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover x)
        apply (locallyFinite_of_finite _).continuous cov (fun i => cell_closed (p i))
        exact fun i => (patch_cont (p i)).congr (fun x hx => hf i x hx)
      · intro u hu
        funext x
        exact hu.2 (k x) x (hk x)
  · exact forall_congr' fun i => forall_congr' fun x => forall_congr' fun h =>
      same_iff (p i) g h (hg x)
  · intro i x _ hint a ha h
    have hz : raw (p i) x a = 0 := by
      unfold raw
      rcases h with h | ⟨j, hj, hn⟩
      · rw [h, zero_mul]
      · apply mul_eq_zero.mpr
        right
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zero_pow hn])
    have h₀ : point (p i) x a = 0 := by rw [point, hz, zero_div]
    have h₁ : 0 < point g x a :=
      div_pos (mul_pos ha (Finset.prod_pos fun j _ => pow_pos (hint j) _)) (positive g (hg x))
    exact ⟨h₀, h₁, fun he => h₁.ne' ((congrFun he a).symm.trans h₀)⟩
