import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R3
import Mathlib

namespace OMA.E559aux

/-- The index cube of the eight copies. -/
abbrev B3 := Bool × Bool × Bool

/-- Flip the `j`-th coordinate. -/
def fl (j : Fin 3) (x : B3) : B3 :=
  if j = 0 then (!x.1, x.2.1, x.2.2)
  else if j = 1 then (x.1, !x.2.1, x.2.2)
  else (x.1, x.2.1, !x.2.2)

theorem fl_ne : ∀ (j : Fin 3) (x : B3), fl j x ≠ x := by decide

theorem fl_fl : ∀ (j : Fin 3) (x : B3), fl j (fl j x) = x := by decide

theorem fl_inj : ∀ (j j' : Fin 3) (x : B3), fl j x = fl j' x → j = j' := by decide

theorem card_lt : ∀ k : ℕ, k ≤ 3 →
    (Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < k)).card = k := by
  intro k hk
  interval_cases k <;> decide

/-- Vertices of the completion. -/
abbrev V (n : ℕ) := Bool × Bool × Bool × Fin n

variable {n : ℕ}

def bx (p : V n) : B3 := (p.1, p.2.1, p.2.2.1)

def vx (p : V n) : Fin n := p.2.2.2

def mk (x : B3) (v : Fin n) : V n := (x.1, x.2.1, x.2.2, v)

theorem mk_eta (p : V n) : mk (bx p) (vx p) = p := rfl

/-- Eight copies of `G`; the copies of a vertex `v` are joined along the first `d v`
coordinate directions of the cube. -/
def cub (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) : SimpleGraph (V n) where
  Adj p q := (bx p = bx q ∧ G.Adj (vx p) (vx q)) ∨
    (vx p = vx q ∧ ∃ j : Fin 3, (j : ℕ) < d (vx p) ∧ bx q = fl j (bx p))
  symm := ⟨by
    rintro p q (⟨h1, h2⟩ | ⟨h1, j, hj, hb⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · refine Or.inr ⟨h1.symm, j, by rw [← h1]; exact hj, ?_⟩
      rw [hb, fl_fl]⟩
  loopless := ⟨by
    rintro p (⟨_, h2⟩ | ⟨_, j, _, hb⟩)
    · exact G.irrefl h2
    · exact fl_ne j (bx p) hb.symm⟩

theorem cub_nf (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℕ)
    [(cub G d).LocallyFinite] (p : V n) :
    (cub G d).neighborFinset p =
      (G.neighborFinset (vx p)).image (fun w => mk (bx p) w) ∪
      ((Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < d (vx p))).image
        (fun j => mk (fl j (bx p)) (vx p))) := by
  ext q
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, j, hj, hb⟩)
    · exact Or.inl ⟨vx q, h2, (congrArg (fun x => mk x (vx q)) h1).trans (mk_eta q)⟩
    · refine Or.inr ⟨j, hj, ?_⟩
      have e : mk (fl j (bx p)) (vx p) = mk (bx q) (vx q) := by rw [← hb, h1]
      exact e.trans (mk_eta q)
  · rintro (⟨w, hw, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr ⟨rfl, j, hj, rfl⟩

theorem cub_deg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℕ)
    (hd : ∀ v, G.degree v + d v = 3) [(cub G d).LocallyFinite] (p : V n) :
    (cub G d).degree p = 3 := by
  have i1 : Function.Injective (fun w : Fin n => mk (bx p) w) :=
    fun w w' h => congrArg vx h
  have i2 : Function.Injective (fun j : Fin 3 => mk (fl j (bx p)) (vx p)) :=
    fun j j' h => fl_inj j j' (bx p) (congrArg bx h)
  have h1 : ((G.neighborFinset (vx p)).image (fun w => mk (bx p) w)).card
      = G.degree (vx p) := by
    rw [Finset.card_image_of_injective _ i1,
      SimpleGraph.card_neighborFinset_eq_degree]
  have h2 : ((Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < d (vx p))).image
      (fun j => mk (fl j (bx p)) (vx p))).card = d (vx p) := by
    rw [Finset.card_image_of_injective _ i2,
      card_lt _ (by have := hd (vx p); omega)]
  have hdis : Disjoint ((G.neighborFinset (vx p)).image (fun w => mk (bx p) w))
      ((Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < d (vx p))).image
        (fun j => mk (fl j (bx p)) (vx p))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hq2
    exact fl_ne j (bx p) (congrArg bx h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cub_nf, Finset.card_union_of_disjoint hdis,
    h1, h2]
  exact hd (vx p)

end OMA.E559aux

open OMA.E559aux in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H2 := by
  classical
  intro n G hG
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v => (G.degree_le_maxDegree v).trans hG
  refine ⟨cub G (fun v => 3 - G.degree v), ?_, ?_⟩
  · intro p
    exact cub_deg G _ (fun v => by have := hdeg v; omega) p
  · exact ⟨⟨⟨fun v => mk (false, false, false) v, fun h => Or.inl ⟨rfl, h⟩⟩,
      fun v w h => congrArg vx h⟩⟩
