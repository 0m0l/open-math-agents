import FormalConjectures.ErdosProblems.«944»

/-! Circulant grid on 17 vertices, after @desenyon (PR 53). Original formalization: @Halldon; this shortens the merged proof. -/

namespace DiracFive

open SimpleGraph
open scoped Fin.CommRing

def grid : SimpleGraph (Fin 17) where
  Adj x y := (x - y).val ∈ [2, 6, 7, 8, 9, 10, 11, 15]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel grid.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

lemma translate (x y v : Fin 17) : grid.Adj (x - v) (y - v) ↔ grid.Adj x y := by
  simp [grid]

def paint (m : Fin 3) (z : Fin 17) : Fin 4 :=
  let i := ((z.val + 5) % 17) % 4
  let j := ((z.val + 5) % 17) / 4
  ⟨(i + if m = 1 then j / 2 else 0) % 2 + 2 * ((j + if m = 2 then i / 2 else 0) % 2), by omega⟩

set_option maxRecDepth 4096 in
lemma paint_proper : ∀ (m : Fin 3) (p q : Fin 17),
    ¬grid.Adj p 0 → ¬grid.Adj q 0 → ¬grid.Adj p q → paint m p = paint m q → p = q := by decide

set_option maxRecDepth 4096 in
lemma paint_separates : ∀ (p q : Fin 17), ∃ m : Fin 3,
    ¬grid.Adj p 0 → ¬grid.Adj q 0 → p ≠ q → paint m p ≠ paint m q := by decide

lemma independent_bound (e : Sym2 (Fin 17)) (S : Finset (Fin 17))
    (ind : (grid.deleteEdges {e}).IsIndepSet (S : Set _)) : S.card ≤ 4 := by
  classical
  induction e using Sym2.inductionOn with
  | _ l r =>
    have exception {x y} (hx : x ∈ S) (hy : y ∈ S) (h : grid.Adj x y) :
        x = l ∧ y = r ∨ x = r ∧ y = l :=
      Sym2.eq_iff.mp <| by_contra fun hn => ind hx hy h.ne (deleteEdges_adj.mpr ⟨h, hn⟩)
    by_cases small : S ⊆ {l, r}
    · exact (Finset.card_le_card small).trans Finset.card_le_two |>.trans (by decide)
    obtain ⟨v, hv, hnot⟩ := Finset.not_subset.mp small
    have near x (hx : x ∈ S) : ¬grid.Adj (x - v) 0 := fun h => by
      rcases exception hx hv ((translate x v v).mp (by simpa using h)) with h | h <;> simp_all
    obtain ⟨m, sep⟩ := paint_separates (l - v) (r - v)
    have inj : Function.Injective fun x : S => paint m (x.val - v) := fun x y eq => by
      have hx := near x x.2
      have hy := near y y.2
      by_cases adj : grid.Adj x.val y.val
      · have hxy := exception x.2 y.2 adj
        have hne := adj.ne
        grind [sub_left_inj]
      · exact Subtype.ext <| sub_left_inj.mp <| paint_proper m _ _ hx hy
          (fun h => adj ((translate _ _ v).mp h)) eq
    simpa using Fintype.card_le_of_injective _ inj

def tileColor (x : Fin 17) : Fin 4 :=
  ⟨((x.val - 1) % 4) / 2 + 2 * ((x.val - 1) / 8), by omega⟩

set_option maxRecDepth 4096 in
lemma tile_proper : ∀ x y : Fin 17,
    x ≠ 0 → y ≠ 0 → grid.Adj x y → tileColor x ≠ tileColor y := by decide

lemma tiling (v : Fin 17) : ∃ c : Fin 17 → Fin 4,
    ∀ x y, x ≠ v → y ≠ v → grid.Adj x y → c x ≠ c y :=
  ⟨fun x => tileColor (x - v), fun x y hx hy h =>
    tile_proper _ _ (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy) ((translate x y v).mpr h)⟩

end DiracFive

open DiracFive SimpleGraph in
theorem OMA.solution : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5 := by
  classical
  let J := grid.comap (ULift.down : ULift (Fin 17) → Fin 17)
  have lower (E : Set (Sym2 (ULift (Fin 17)))) (hE : E.ncard ≤ 1) : ¬ (J.deleteEdges E).Colorable 4 := by
    obtain ⟨e, he⟩ := (Set.ncard_le_one_iff_subset_singleton).mp hE
    rintro ⟨c⟩
    obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun x => c ⟨x⟩) (n := 4) (by simp)
    refine (independent_bound (e.map ULift.down) _ fun x hx y hy _ hadj => ?_).not_gt hi
    rw [deleteEdges_adj] at hadj
    exact c.valid (v := ⟨x⟩) (w := ⟨y⟩) (deleteEdges_adj.mpr ⟨hadj.1, fun hm =>
      hadj.2 (congrArg (Sym2.map ULift.down) (he hm))⟩) (by simp_all)
  obtain ⟨c, hc⟩ := tiling 0
  have upper : J.Colorable 5 := by
    refine ⟨Coloring.mk (fun x => if x.down = 0 then Fin.last 4 else (c x.down).castSucc)
      fun {x y} (hxy : grid.Adj x.down y.down) => ?_⟩
    split_ifs with hx hy hy
    · exact (hxy.ne (hx.trans hy.symm)).elim
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_injective _).ne (hc _ _ hx hy hxy)
  have chi : J.chromaticNumber = 5 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨upper, by simpa only [deleteEdges_empty] using lower ∅ (by simp)⟩
  refine ⟨_, J, ⟨chi, fun x => ?_⟩, fun E hcrit => ?_⟩
  · obtain ⟨d, hd⟩ := tiling x.down
    let K := (⊤ : J.Subgraph).deleteVerts {x}
    have hK : K.coe.Colorable 4 := ⟨Coloring.mk (fun y : K.verts => d y.val.down) fun {y z} hyz =>
      hd _ _ (fun h => y.2.2 (ULift.ext _ _ h)) (fun h => z.2.2 (ULift.ext _ _ h)) (K.adj_sub hyz)⟩
    change K.coe.chromaticNumber < (⊤ : J.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr (Subgraph.topIso (G := J)), chi]
    exact hK.chromaticNumber_le.trans_lt (by norm_num)
  · by_contra! hE
    exact hcrit.not_ge <| chi ▸ (le_chromaticNumber_iff_not_colorable (by simp)).mpr (lower E hE)
