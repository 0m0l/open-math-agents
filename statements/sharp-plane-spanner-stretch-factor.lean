import Mathlib

/-!
# Sharp universal stretch factor of plane Euclidean spanners

Source: https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html
Credit: @IamSteveV
-/

namespace OMA.S_sharp_plane_spanner_stretch_factor

open scoped Classical

/-- `G`, a graph on the finite point set `P`, is drawn with straight-line edges that meet only
at shared endpoints. -/
def NonCrossing {P : Finset (EuclideanSpace ℝ (Fin 2))} (G : SimpleGraph P) : Prop :=
  ∀ u v w x : P, G.Adj u v → G.Adj w x → ({u, v} : Finset P) ≠ {w, x} →
    segment ℝ (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) ∩
        segment ℝ (w : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) ⊆
      ({(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))} ∩
        {(w : EuclideanSpace ℝ (Fin 2)), (x : EuclideanSpace ℝ (Fin 2))} :
        Set (EuclideanSpace ℝ (Fin 2)))

/-- The total edge weight of a path given as a list of vertices. -/
def pathWeight {V : Type*} (w : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => w a b + pathWeight w (b :: rest)

/-- The shortest-path length between `u` and `v` in `G`, with edge weights `w`. -/
noncomputable def weightedDist {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf {c : ℝ | ∃ l : List V, l.head? = some u ∧ l.getLast? = some v ∧
    List.IsChain G.Adj l ∧ c = pathWeight w l}

/-- The sharp universal stretch factor: the smallest `t` such that every finite point set `P`
(with at least two points) in the Euclidean plane admits a connected plane straight-line graph
on `P` whose shortest-path distances are all at most `t` times the Euclidean distance. Known to
lie in `[1.44116, 1.5949]` (Fekete–Keldenich–Perk's regular-84-gon lower bound; Mo–Cheng–Ding's
2026 upper bound). -/
theorem main : ∃ t : ℝ,
    IsLeast {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
      ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧
        ∀ u v : P, weightedDist G (fun a b => dist (a : EuclideanSpace ℝ (Fin 2)) b) u v ≤
          t * dist (u : EuclideanSpace ℝ (Fin 2)) v}
      t ∧
    1.44116 ≤ t ∧ t ≤ 1.5949 := by
  sorry

end OMA.S_sharp_plane_spanner_stretch_factor
