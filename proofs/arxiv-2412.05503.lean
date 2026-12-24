import OMAStatements.S_arxiv_2412_05503

namespace Fab4AY
open OMA.S_arxiv_2412_05503

def S : Finset (Site 9) := Fintype.piFinset (fun _ => ({2, -2} : Finset ℤ))

theorem S_mem (u : Site 9) : u ∈ S ↔ ∀ i, u i = 2 ∨ u i = -2 := by
  simp [S, Fintype.mem_piFinset]

theorem S_ne : S.Nonempty := ⟨fun _ => 2, (S_mem _).2 fun _ => Or.inl rfl⟩

theorem S_zero : (0 : Site 9) ∉ S := by
  intro h
  have := (S_mem _).1 h 0
  simp at this

theorem S_sym : IsSymmetric S := by
  intro u hu σ neg
  rw [S_mem] at hu ⊢
  intro i
  rcases hu (σ i) with e | e <;> cases neg i <;> simp [e]

theorem walk_inv {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → (P u ↔ P v)) (H : G.Subgraph) (a b : H.verts)
    (w : H.coe.Walk a b) : P a ↔ P b := by
  induction w with
  | nil => exact Iff.rfl
  | cons h p ih => exact (hP _ _ (H.adj_sub h)).trans ih

theorem noconf {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → (P u ↔ P v)) (u v : V) (hu : P u) (hv : ¬ P v)
    (model : Model) (H : G.Subgraph) : ¬ IsConfiguration model u v H := by
  rintro ⟨-, hu', hv', hconn, -⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
  exact hv ((walk_inv P hP H _ _ w).1 hu)

theorem lat_adj (u v : Site 9) (h : (latticeGraph S).Adj u v) :
    (u 0 % 2 = 0 ↔ v 0 % 2 = 0) := by
  unfold latticeGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · have := (S_mem _).1 h 0
    simp only [Pi.sub_apply] at this
    omega
  · have := (S_mem _).1 h 0
    simp only [Pi.sub_apply] at this
    omega

theorem tor_adj (r : ℕ) (h2 : 2 ∣ r + 1) (u v : Torus 9 r) (h : (torusGraph S r).Adj u v) :
    (ZMod.castHom h2 (ZMod 2) (u 0) = 0 ↔ ZMod.castHom h2 (ZMod 2) (v 0) = 0) := by
  have key : ∀ u v : Torus 9 r, (∃ step ∈ S, ∀ i, v i - u i = (step i : ZMod (r + 1))) →
      ZMod.castHom h2 (ZMod 2) (v 0) = ZMod.castHom h2 (ZMod 2) (u 0) := by
    rintro u v ⟨step, hs, hi⟩
    have h1 := congrArg (ZMod.castHom h2 (ZMod 2)) (hi 0)
    rw [map_sub, map_intCast] at h1
    have h3 : ((step 0 : ℤ) : ZMod 2) = 0 := by
      rcases (S_mem _).1 hs 0 with e | e
      · rw [e]; decide
      · rw [e]; decide
    rw [h3, sub_eq_zero] at h1
    exact h1
  unfold torusGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rw [key u v h]
  · rw [key v u h]

theorem tor_zero (r : ℕ) (h2 : 2 ∣ r + 1) (model : Model) (z : ℝ) :
    torusTwoPoint S model r z (fun i => if i = 0 then 1 else 0) = 0 := by
  unfold torusTwoPoint finiteTwoPoint
  haveI : IsEmpty {H : (torusGraph S r).Subgraph //
      IsConfiguration model (0 : Torus 9 r) (fun i => if i = 0 then 1 else 0) H} :=
    ⟨fun ⟨H, hH⟩ => noconf (fun u : Torus 9 r => ZMod.castHom h2 (ZMod 2) (u 0) = 0)
      (tor_adj r h2) _ _
      (by show ZMod.castHom h2 (ZMod 2) ((0 : Torus 9 r) 0) = 0; simp)
      (by
        show ¬ (ZMod.castHom h2 (ZMod 2) (if (0 : Fin 9) = 0 then 1 else 0) = 0)
        rw [if_pos rfl, map_one]
        decide) model H hH⟩
  exact Finset.sum_of_isEmpty _

theorem lat_zero (x : Site 9) (hx : x 0 = 1) (model : Model) (z : ℝ) :
    infiniteTwoPoint S model z x = 0 := by
  have hnum : ∀ m, numberWithBonds (G := latticeGraph S) model 0 x m = 0 := by
    intro m
    unfold numberWithBonds
    haveI : IsEmpty {H : (latticeGraph S).Subgraph //
        IsConfiguration model (0 : Site 9) x H ∧ H.edgeSet.ncard = m} :=
      ⟨fun ⟨H, hH, _⟩ => noconf (fun u : Site 9 => u 0 % 2 = 0) lat_adj _ _
        (by show (0 : Site 9) 0 % 2 = 0; simp)
        (by show ¬ (x 0 % 2 = 0); rw [hx]; norm_num) model H hH⟩
    exact Nat.card_of_isEmpty
  simp [infiniteTwoPoint, hnum]

theorem rep_eq (r : ℕ) (hr : 1 ≤ r) :
    representative (fun i => if i = 0 then 1 else 0 : Torus 9 r) 0 = 1 := by
  have hv : ((1 : ZMod (r + 1))).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [representative, if_true]
  rw [hv, if_pos (by omega)]
  rfl

end Fab4AY

open Fab4AY OMA.S_arxiv_2412_05503 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_05503.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hs⟩ := h 9 (by norm_num) S S_ne S_zero S_sym Model.tree
  obtain ⟨h1, -⟩ := hs 0
  have h2 := h1 (fun r => fun i => if i = 0 then 1 else 0)
  have hev := h2.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have h3 := hN (2 * N + 1) (by omega)
  simp only [tor_zero (2 * N + 1) ⟨N + 1, by ring⟩,
    lat_zero _ (rep_eq (2 * N + 1) (by omega))] at h3
  norm_num at h3
