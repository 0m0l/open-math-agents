import OMAStatements.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs
import Mathlib

/-!
Reduction of Lovász's conjecture (`wp-lovasz-conjecture-on-hamiltonian-paths-in-symmetric-graphs`)
by proving unconditionally that every finite vertex-transitive graph is regular and discharging all
orders `|V| ≤ 3`, then splitting `4 ≤ |V|` into even-order (`H1`) and odd-order (`H2`, `5 ≤ |V|`)
connected regular vertex-transitive graphs.
-/

namespace OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R3

open OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs SimpleGraph
open scoped Classical

private lemma degree_eq_of_vertexTransitive {V : Type} [Fintype V]
    (G : SimpleGraph V) (hvt : IsVertexTransitive G) (u v : V) :
    G.degree u = G.degree v := by
  obtain ⟨e, he⟩ := hvt u v
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have himg : (G.neighborFinset u).image e = G.neighborFinset v := by
    ext x
    simp only [Finset.mem_image, G.mem_neighborFinset]
    constructor
    · rintro ⟨w, huw, rfl⟩
      rw [← he]
      exact (e.map_rel_iff).mpr huw
    · intro hvx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have h1 : G.Adj (e u) (e (e.symm x)) := by simpa [he] using hvx
      exact (e.map_rel_iff).mp h1
  rw [← himg, Finset.card_image_of_injective _ e.injective]

private lemma hamiltonian_of_card_le_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Preconnected) (hne : Nonempty V)
    (hcard : Fintype.card V ≤ 3) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨v₀⟩ := hne
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have h123 : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
  rcases h123 with h1 | h2 | h3
  · refine ⟨v₀, v₀, Walk.nil, ?_⟩
    intro x
    have hx : x = v₀ := by
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim x v₀
    subst hx
    simp
  · let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq h2).symm
    let a : V := e 0
    let b : V := e 1
    have hab_ne : a ≠ b := fun h => absurd (e.injective h) (by decide)
    have hall2 : ∀ x : V, x = a ∨ x = b := by
      intro x
      have hx : e (e.symm x) = x := e.apply_symm_apply x
      match h01 : e.symm x with
      | ⟨0, _⟩ => left; rw [← hx, h01]; rfl
      | ⟨1, _⟩ => right; rw [← hx, h01]; rfl
    have hadj_pair : ∀ u v : V, u ≠ v → (∀ x : V, x = u ∨ x = v) → G.Adj u v := by
      intro u v huv hall'
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ c _ huc _ =>
        rcases hall' c with rfl | rfl
        · exact absurd huc (G.loopless.irrefl _)
        · exact huc
    have hab : G.Adj a b := hadj_pair a b hab_ne hall2
    refine ⟨a, b, Walk.cons hab Walk.nil, ?_⟩
    intro x
    change List.count x [a, b] = 1
    rw [List.Nodup.count (by simp [hab_ne]), if_pos]
    rcases hall2 x with rfl | rfl <;> simp
  · let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq h3).symm
    let a : V := e 0
    let b : V := e 1
    let c : V := e 2
    have hne01 : a ≠ b := fun h => absurd (e.injective h) (by decide)
    have hne02 : a ≠ c := fun h => absurd (e.injective h) (by decide)
    have hne12 : b ≠ c := fun h => absurd (e.injective h) (by decide)
    have hall3 : ∀ x : V, x = a ∨ x = b ∨ x = c := by
      intro x
      have hx : e (e.symm x) = x := e.apply_symm_apply x
      match h012 : e.symm x with
      | ⟨0, _⟩ => left; rw [← hx, h012]; rfl
      | ⟨1, _⟩ => right; left; rw [← hx, h012]; rfl
      | ⟨2, _⟩ => right; right; rw [← hx, h012]; rfl
    have hadj_other : ∀ x : V, ∃ y : V, G.Adj x y := by
      intro x
      have hex : ∃ z : V, z ≠ x := by
        rcases hall3 x with rfl | rfl | rfl
        · exact ⟨b, hne01.symm⟩
        · exact ⟨a, hne01⟩
        · exact ⟨a, hne02⟩
      obtain ⟨z, hzx⟩ := hex
      obtain ⟨p⟩ := hconn x z
      cases p with
      | nil => exact absurd rfl hzx
      | @cons _ y _ hxy _ => exact ⟨y, hxy⟩
    have mk_ham : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
        (∀ w : V, w = x ∨ w = y ∨ w = z) →
        G.Adj x y → G.Adj y z →
        ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
      intro x y z hxy hxz hyz hall h1 h2
      refine ⟨x, z, Walk.cons h1 (Walk.cons h2 Walk.nil), ?_⟩
      intro w
      change List.count w [x, y, z] = 1
      rw [List.Nodup.count (by simp [hxy, hxz, hyz]), if_pos]
      rcases hall w with rfl | rfl | rfl <;> simp
    by_cases hab : G.Adj a b
    · by_cases hbc : G.Adj b c
      · exact mk_ham a b c hne01 hne02 hne12 hall3 hab hbc
      · by_cases hac : G.Adj a c
        · exact mk_ham b a c hne01.symm hne12 hne02
            (fun w => by rcases hall3 w with rfl | rfl | rfl <;> tauto) hab.symm hac
        · exfalso
          obtain ⟨y, hcy⟩ := hadj_other c
          rcases hall3 y with rfl | rfl | rfl
          · exact hac hcy.symm
          · exact hbc hcy.symm
          · exact G.loopless.irrefl c hcy
    · obtain ⟨y, hay⟩ := hadj_other a
      have hac : G.Adj a c := by
        rcases hall3 y with rfl | rfl | rfl
        · exact absurd hay (G.loopless.irrefl a)
        · exact absurd hay hab
        · exact hay
      obtain ⟨z, hbz⟩ := hadj_other b
      have hbc : G.Adj b c := by
        rcases hall3 z with rfl | rfl | rfl
        · exact absurd hbz.symm hab
        · exact absurd hbz (G.loopless.irrefl b)
        · exact hbz
      exact mk_ham a c b hne02 hne01 hne12.symm
        (fun w => by rcases hall3 w with rfl | rfl | rfl <;> tauto) hac hbc.symm

/-- Even-order (`4 ≤ |V|`, `Even |V|`) connected regular vertex-transitive graphs have a
Hamiltonian path. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    G.Preconnected → IsVertexTransitive G →
    (∀ u v : V, G.degree u = G.degree v) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/-- Odd-order (`5 ≤ |V|`, `Odd |V|`) connected regular vertex-transitive graphs have a
Hamiltonian path. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    5 ≤ Fintype.card V → Odd (Fintype.card V) →
    G.Preconnected → IsVertexTransitive G →
    (∀ u v : V, G.degree u = G.degree v) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs.main := by
  intro h1 h2 V _ _ G hconn hne hvt
  by_cases hle3 : Fintype.card V ≤ 3
  · exact hamiltonian_of_card_le_three G hconn hne hle3
  · have hreg := degree_eq_of_vertexTransitive G hvt
    rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
    · exact h1 G (by omega) hev hconn hvt hreg
    · have hne4 : Fintype.card V ≠ 4 := fun h => by
        rw [h] at hodd
        exact (by decide : ¬ Odd 4) hodd
      exact h2 G (by omega) hodd hconn hvt hreg

end OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R3
