import OMAStatements.S_arxiv_2412_05503
import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.Aux2412

open OMA.S_arxiv_2412_05503

lemma reach_inv {V W : Type} {G : SimpleGraph V} (f : V → W)
    (hf : ∀ a b, G.Adj a b → f a = f b) {u v : V} (h : G.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

lemma config_reach {V : Type} {G : SimpleGraph V} {model : Model} {u v : V} {H : G.Subgraph}
    (hH : IsConfiguration model u v H) : G.Reachable u v := by
  obtain ⟨_, hu, hv, hc, _⟩ := hH
  have := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact this.map H.hom

def S9 : Finset (Site 9) :=
  (Fintype.piFinset (fun _ : Fin 9 => ({-2, 0, 2} : Finset ℤ))).filter (fun u => u ≠ 0)

lemma mem_S9 {u : Site 9} : u ∈ S9 ↔ (∀ i, u i = -2 ∨ u i = 0 ∨ u i = 2) ∧ u ≠ 0 := by
  simp [S9, Fintype.mem_piFinset]

lemma S9_nonempty : S9.Nonempty := by
  refine ⟨fun _ => 2, ?_⟩
  rw [mem_S9]
  refine ⟨fun _ => by simp, ?_⟩
  intro h
  have := congrFun h 0
  simp at this

lemma zero_not_mem : (0 : Site 9) ∉ S9 := by
  rw [mem_S9]
  simp

lemma S9_symm : IsSymmetric S9 := by
  intro u hu σ neg
  rw [mem_S9] at hu ⊢
  obtain ⟨h1, h2⟩ := hu
  refine ⟨fun i => ?_, ?_⟩
  · rcases h1 (σ i) with h | h | h <;> cases neg i <;> simp [h]
  · intro h
    apply h2
    funext j
    have := congrFun h (σ.symm j)
    simp only [Equiv.apply_symm_apply] at this
    split_ifs at this <;> simpa using this

lemma step_even {s : Site 9} (hs : s ∈ S9) (i : Fin 9) : ((s i : ℤ) : ZMod 2) = 0 := by
  rw [mem_S9] at hs
  rcases hs.1 i with h | h | h <;> rw [h] <;> decide

lemma lattice_inv {u v : Site 9} (h : (latticeGraph S9).Adj u v) :
    ((u 0 : ℤ) : ZMod 2) = ((v 0 : ℤ) : ZMod 2) := by
  simp only [latticeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · have := step_even h 0
    simp only [Pi.sub_apply, Int.cast_sub] at this
    exact (sub_eq_zero.mp this).symm
  · have := step_even h 0
    simp only [Pi.sub_apply, Int.cast_sub] at this
    exact sub_eq_zero.mp this

lemma two_dvd' (j : ℕ) : 2 ∣ (2 * j + 1 + 1) := ⟨j + 1, by ring⟩

lemma torus_inv (j : ℕ) {u v : Torus 9 (2 * j + 1)} (h : (torusGraph S9 (2 * j + 1)).Adj u v) :
    ZMod.castHom (two_dvd' j) (ZMod 2) (u 0) = ZMod.castHom (two_dvd' j) (ZMod 2) (v 0) := by
  simp only [torusGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
  · have e := congrArg (ZMod.castHom (two_dvd' j) (ZMod 2)) (hst 0)
    rw [map_sub, map_intCast, step_even hs 0, sub_eq_zero] at e
    exact e.symm
  · have e := congrArg (ZMod.castHom (two_dvd' j) (ZMod 2)) (hst 0)
    rw [map_sub, map_intCast, step_even hs 0, sub_eq_zero] at e
    exact e

def xs : (r : ℕ) → Torus 9 r := fun _ => Pi.single 0 1

lemma torus_zero (j : ℕ) (model : Model) (z : ℝ) :
    torusTwoPoint S9 model (2 * j + 1) z (xs (2 * j + 1)) = 0 := by
  unfold torusTwoPoint finiteTwoPoint
  apply Finset.sum_eq_zero
  intro H _
  exfalso
  have hr := config_reach H.2
  have := reach_inv (fun w : Torus 9 (2 * j + 1) => ZMod.castHom (two_dvd' j) (ZMod 2) (w 0))
    (fun a b hab => torus_inv j hab) hr
  simp [xs] at this

lemma rep_xs (j : ℕ) : representative (xs (2 * j + 1)) 0 = 1 := by
  haveI : Fact (1 < 2 * j + 1 + 1) := ⟨by omega⟩
  simp only [representative, xs, Pi.single_eq_same, ZMod.val_one]
  rw [if_pos (by omega)]
  simp

lemma inf_zero (j : ℕ) (model : Model) (z : ℝ) :
    infiniteTwoPoint S9 model z (representative (xs (2 * j + 1))) = 0 := by
  unfold infiniteTwoPoint
  have hz : ∀ m, numberWithBonds (G := latticeGraph S9) model 0
      (representative (xs (2 * j + 1))) m = 0 := by
    intro m
    unfold numberWithBonds
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨H, hH, _⟩
    have hr := config_reach hH
    have := reach_inv (fun w : Site 9 => ((w 0 : ℤ) : ZMod 2)) (fun a b hab => lattice_inv hab) hr
    rw [rep_xs] at this
    simp at this
  simp [hz]

end OMA.Aux2412

open OMA.Aux2412 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_05503.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hs⟩ := h 9 (by norm_num) S9 S9_nonempty zero_not_mem S9_symm
    OMA.S_arxiv_2412_05503.Model.tree
  obtain ⟨h1, -⟩ := hs 0
  have h1' := h1 xs
  have hodd : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun m hm => by omega⟩
  have h2 := h1'.comp hodd
  have key : ∀ j : ℕ, ((fun r => (OMA.S_arxiv_2412_05503.torusTwoPoint S9
      OMA.S_arxiv_2412_05503.Model.tree r
      (OMA.S_arxiv_2412_05503.criticalPoint S9 OMA.S_arxiv_2412_05503.Model.tree +
        0 * OMA.S_arxiv_2412_05503.volume 9 r ^ (-(1 / 2 : ℝ))) (xs r) -
      OMA.S_arxiv_2412_05503.infiniteTwoPoint S9 OMA.S_arxiv_2412_05503.Model.tree
        (OMA.S_arxiv_2412_05503.criticalPoint S9 OMA.S_arxiv_2412_05503.Model.tree)
        (OMA.S_arxiv_2412_05503.representative (xs r))) /
      (b * OMA.S_arxiv_2412_05503.volume 9 r ^ (-(3 / 4 : ℝ)) *
        OMA.S_arxiv_2412_05503.profile (a * 0))) ∘ (fun j : ℕ => 2 * j + 1)) j = 0 := by
    intro j
    simp only [Function.comp, torus_zero, inf_zero, sub_self, zero_div]
  have h3 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    refine h2.congr' (Eventually.of_forall fun j => ?_)
    exact key j
  have := tendsto_nhds_unique tendsto_const_nhds h3
  norm_num at this
