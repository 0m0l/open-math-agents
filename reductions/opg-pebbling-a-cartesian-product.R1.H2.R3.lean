import OMAReductions.R_opg_pebbling_a_cartesian_product_R1

/-!
# Minimum-Order (`≥ 3`), Symmetry (`n ≤ m`), Canonical `Fin` Transport, and `n = 3` Split
for Non-Complete Graham Pebbling

Proves unconditionally:
1. Every connected non-complete finite graph on at least 2 vertices has at least 3 vertices
   (since the unique connected graph on 2 vertices is `K₂ = ⊤`).
2. Graph isomorphism invariance of `pebblingNumber` and commutativity `G₁ □ G₂ ≃g G₂ □ G₁`
   reduce arbitrary vertex types `V, W` to canonical `Fin n` and `Fin m` with `3 ≤ n ≤ m`.

Splits the remaining non-complete connected product case into:
- `H1`: `n = 3` (where every connected non-complete graph on `Fin 3` is a path `P₃`, covered
  by Moews' tree-factor theorem).
- `H2`: `4 ≤ n ≤ m` on canonical `Fin n` and `Fin m`.
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R3

open OMA.S_opg_pebbling_a_cartesian_product

private lemma pebbleStep_map {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {D D' : V₁ → ℕ} (h : PebbleStep G₁ D D') :
    PebbleStep G₂ (D ∘ e.symm) (D' ∘ e.symm) := by
  rcases h with ⟨u, v, huv, hdu, rfl⟩
  refine ⟨e u, e v, (e.map_adj_iff).mpr huv, by simpa using hdu, ?_⟩
  ext x
  by_cases hxv : x = e v
  · subst hxv
    simp [Function.update]
  · by_cases hxu : x = e u
    · subst hxu
      simp [Function.update, huv.ne]
    · have h1 : e.symm x ≠ v := fun h => hxv (by simp [← h])
      have h2 : e.symm x ≠ u := fun h => hxu (by simp [← h])
      simp [Function.update, hxv, hxu, h1, h2]

private lemma solvable_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {k : ℕ} (h : Solvable G₁ k) : Solvable G₂ k := by
  intro D hD r
  have hD' : ∑ v : V₁, (D ∘ e) v = k := by
    rw [← hD]
    exact Fintype.sum_equiv e.toEquiv _ D (fun _ => rfl)
  obtain ⟨D', hsteps, hr⟩ := h (D ∘ e) hD' (e.symm r)
  have hsteps' : Relation.ReflTransGen (PebbleStep G₂) ((D ∘ e) ∘ e.symm) (D' ∘ e.symm) := by
    clear hr
    induction hsteps with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (pebbleStep_map e hstep)
  have hcomp : (D ∘ e) ∘ e.symm = D := by
    ext x
    simp
  rw [hcomp] at hsteps'
  exact ⟨D' ∘ e.symm, hsteps', by simpa using hr⟩

private lemma pebblingNumber_eq_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : pebblingNumber G₁ = pebblingNumber G₂ := by
  have hset : {k : ℕ | Solvable G₁ k} = {k : ℕ | Solvable G₂ k} := by
    ext k
    exact ⟨solvable_of_iso e, solvable_of_iso e.symm⟩
  simp only [pebblingNumber, hset]

private lemma three_le_card_of_connected_ne_top {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (h2 : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    3 ≤ Fintype.card V := by
  by_contra hlt
  have hcard : Fintype.card V = 2 := by omega
  apply hne
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun hadj => hadj.ne, fun huv => ?_⟩
  obtain ⟨p⟩ := hc u v
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ =>
    have hw_ne_u : w ≠ u := hadj.ne.symm
    have hpair : ({u, v} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair huv, hcard]
    have hw_mem : w ∈ ({u, v} : Finset V) := by
      rw [hpair]
      exact Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl
    · exact False.elim (hw_ne_u rfl)
    · exact hadj

/-- Subgoal 1: Non-complete connected Graham pebbling when the smaller factor has order `3`
(necessarily `P₃ □ G`). -/
def H1 : Prop :=
  ∀ (m : ℕ) (G₁ : SimpleGraph (Fin 3)) (G₂ : SimpleGraph (Fin m)),
    G₁.Connected → G₂.Connected → 3 ≤ m → G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

/-- Subgoal 2: Non-complete connected Graham pebbling on canonical `Fin n` and `Fin m`
with `4 ≤ n ≤ m`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G₁ : SimpleGraph (Fin n)) (G₂ : SimpleGraph (Fin m)),
    G₁.Connected → G₂.Connected → 4 ≤ n → n ≤ m → G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

theorem main : H1 → H2 → OMA.R_opg_pebbling_a_cartesian_product_R1.H2 := by
  intro h1 h2
  have hord : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
      G₁.Connected → G₂.Connected → 3 ≤ Fintype.card V → Fintype.card V ≤ Fintype.card W →
      G₁ ≠ ⊤ → G₂ ≠ ⊤ →
      pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂ := by
    intro V W _ _ _ _ G₁ G₂ hc₁ hc₂ hV3 hVW hne₁ hne₂
    let m := Fintype.card W
    let eW : W ≃ Fin m := Fintype.equivFin W
    let G₂' : SimpleGraph (Fin m) := G₂.comap eW.symm
    let isoW : G₂ ≃g G₂' :=
      { toEquiv := eW
        map_rel_iff' := by intro u v; simp [G₂'] }
    have hc₂' : G₂'.Connected := hc₂.map isoW.toHom isoW.surjective
    have hne₂' : G₂' ≠ ⊤ := by
      intro htop
      apply hne₂
      ext u v
      have h := congrFun (congrFun (congrArg SimpleGraph.Adj htop) (eW u)) (eW v)
      simpa [G₂'] using h
    rcases eq_or_lt_of_le hV3 with h3n | h4n
    · let eV : V ≃ Fin 3 := (Fintype.equivFin V).trans (finCongr h3n.symm)
      let G₁' : SimpleGraph (Fin 3) := G₁.comap eV.symm
      let isoV : G₁ ≃g G₁' :=
        { toEquiv := eV
          map_rel_iff' := by intro u v; simp [G₁'] }
      have hc₁' : G₁'.Connected := hc₁.map isoV.toHom isoV.surjective
      have hne₁' : G₁' ≠ ⊤ := by
        intro htop
        apply hne₁
        ext u v
        have h := congrFun (congrFun (congrArg SimpleGraph.Adj htop) (eV u)) (eV v)
        simpa [G₁'] using h
      let isoProd : (G₁ □ G₂) ≃g (G₁' □ G₂') :=
        { toEquiv := Equiv.prodCongr isoV.toEquiv isoW.toEquiv
          map_rel_iff' := by
            rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
            simp [SimpleGraph.boxProd_adj, isoV.map_adj_iff, isoW.map_adj_iff] }
      rw [pebblingNumber_eq_of_iso isoProd,
        pebblingNumber_eq_of_iso isoV, pebblingNumber_eq_of_iso isoW]
      exact h1 m G₁' G₂' hc₁' hc₂' (by omega) hne₁' hne₂'
    · let n := Fintype.card V
      let eV : V ≃ Fin n := Fintype.equivFin V
      let G₁' : SimpleGraph (Fin n) := G₁.comap eV.symm
      let isoV : G₁ ≃g G₁' :=
        { toEquiv := eV
          map_rel_iff' := by intro u v; simp [G₁'] }
      have hc₁' : G₁'.Connected := hc₁.map isoV.toHom isoV.surjective
      have hne₁' : G₁' ≠ ⊤ := by
        intro htop
        apply hne₁
        ext u v
        have h := congrFun (congrFun (congrArg SimpleGraph.Adj htop) (eV u)) (eV v)
        simpa [G₁'] using h
      let isoProd : (G₁ □ G₂) ≃g (G₁' □ G₂') :=
        { toEquiv := Equiv.prodCongr isoV.toEquiv isoW.toEquiv
          map_rel_iff' := by
            rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
            simp [SimpleGraph.boxProd_adj, isoV.map_adj_iff, isoW.map_adj_iff] }
      rw [pebblingNumber_eq_of_iso isoProd,
        pebblingNumber_eq_of_iso isoV, pebblingNumber_eq_of_iso isoW]
      exact h2 n m G₁' G₂' hc₁' hc₂' h4n hVW hne₁' hne₂'
  intro V W _ _ _ _ G₁ G₂ hc₁ hc₂ hV2 hW2 hne₁ hne₂
  have hV3 : 3 ≤ Fintype.card V := three_le_card_of_connected_ne_top G₁ hc₁ hV2 hne₁
  have hW3 : 3 ≤ Fintype.card W := three_le_card_of_connected_ne_top G₂ hc₂ hW2 hne₂
  rcases le_total (Fintype.card V) (Fintype.card W) with hle | hge
  · exact hord G₁ G₂ hc₁ hc₂ hV3 hle hne₁ hne₂
  · let isoSwap : (G₁ □ G₂) ≃g (G₂ □ G₁) :=
      { toEquiv := Equiv.prodComm V W
        map_rel_iff' := by
          intro a b
          rcases a with ⟨v₁, w₁⟩
          rcases b with ⟨v₂, w₂⟩
          simp [SimpleGraph.boxProd_adj, and_comm, or_comm] }
    rw [pebblingNumber_eq_of_iso isoSwap, Nat.mul_comm]
    exact hord G₂ G₁ hc₂ hc₁ hW3 hge hne₂ hne₁

end OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R3
