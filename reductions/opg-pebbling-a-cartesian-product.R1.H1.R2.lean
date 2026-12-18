import OMAReductions.R_opg_pebbling_a_cartesian_product_R1

/-!
# Symmetry, Canonical `Fin` Transport, and `K₂` Split for Complete-Factor Graham Pebbling

Using graph isomorphism invariance of `pebblingNumber` together with commutativity
`G₁ □ G₂ ≃g G₂ □ G₁`, we eliminate the disjunction `G₁ = ⊤ ∨ G₂ = ⊤`, transport both vertex
sets to canonical finite types `Fin n` and `Fin m`, and isolate Chung's `K₂ □ G` case:

- `H1`: Complete-factor Graham pebbling for `K₂ □ G` on canonical `Fin 2` and `Fin m` (`2 ≤ m`).
- `H2`: Complete-factor Graham pebbling for `K_n □ G` on canonical `Fin n` and `Fin m`
  (`3 ≤ n`, `2 ≤ m`).
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R1_H1_R2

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

/-- Subgoal 1: Complete-factor Graham pebbling for `K₂ □ G` on canonical `Fin 2` and `Fin m`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.Connected → 2 ≤ m →
    pebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ G) ≤
      pebblingNumber (⊤ : SimpleGraph (Fin 2)) * pebblingNumber G

/-- Subgoal 2: Complete-factor Graham pebbling for `K_n □ G` (`3 ≤ n`, `2 ≤ m`). -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), G.Connected → 3 ≤ n → 2 ≤ m →
    pebblingNumber ((⊤ : SimpleGraph (Fin n)) □ G) ≤
      pebblingNumber (⊤ : SimpleGraph (Fin n)) * pebblingNumber G

theorem main : H1 → H2 → OMA.R_opg_pebbling_a_cartesian_product_R1.H1 := by
  intro h1 h2
  have hfirst : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
      G₂.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W → G₁ = ⊤ →
      pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂ := by
    intro V W _ _ _ _ G₁ G₂ hc₂ hV hW htop
    subst htop
    let m := Fintype.card W
    let eW : W ≃ Fin m := Fintype.equivFin W
    let G₂' : SimpleGraph (Fin m) := G₂.comap eW.symm
    let isoW : G₂ ≃g G₂' :=
      { toEquiv := eW
        map_rel_iff' := by
          intro u v
          simp [G₂'] }
    have hc₂' : G₂'.Connected := hc₂.map isoW.toHom isoW.surjective
    rcases eq_or_lt_of_le hV with h2n | h3n
    · let eV : V ≃ Fin 2 := (Fintype.equivFin V).trans (finCongr h2n.symm)
      let isoV : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin 2)) :=
        { toEquiv := eV
          map_rel_iff' := by intro u v; simp }
      let isoProd : ((⊤ : SimpleGraph V) □ G₂) ≃g ((⊤ : SimpleGraph (Fin 2)) □ G₂') :=
        { toEquiv := Equiv.prodCongr isoV.toEquiv isoW.toEquiv
          map_rel_iff' := by
            rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
            simp [SimpleGraph.boxProd_adj, isoV.map_adj_iff, isoW.map_adj_iff] }
      rw [pebblingNumber_eq_of_iso isoProd,
        pebblingNumber_eq_of_iso isoV, pebblingNumber_eq_of_iso isoW]
      exact h1 m G₂' hc₂' hW
    · let n := Fintype.card V
      let eV : V ≃ Fin n := Fintype.equivFin V
      let isoV : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
        { toEquiv := eV
          map_rel_iff' := by intro u v; simp }
      let isoProd : ((⊤ : SimpleGraph V) □ G₂) ≃g ((⊤ : SimpleGraph (Fin n)) □ G₂') :=
        { toEquiv := Equiv.prodCongr isoV.toEquiv isoW.toEquiv
          map_rel_iff' := by
            rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
            simp [SimpleGraph.boxProd_adj, isoV.map_adj_iff, isoW.map_adj_iff] }
      rw [pebblingNumber_eq_of_iso isoProd,
        pebblingNumber_eq_of_iso isoV, pebblingNumber_eq_of_iso isoW]
      exact h2 n m G₂' hc₂' h3n hW
  intro V W _ _ _ _ G₁ G₂ hc₁ hc₂ hV hW htop
  rcases htop with htop1 | htop2
  · exact hfirst G₁ G₂ hc₂ hV hW htop1
  · let isoSwap : (G₁ □ G₂) ≃g (G₂ □ G₁) :=
      { toEquiv := Equiv.prodComm V W
        map_rel_iff' := by
          intro a b
          rcases a with ⟨v₁, w₁⟩
          rcases b with ⟨v₂, w₂⟩
          simp [SimpleGraph.boxProd_adj, and_comm, or_comm] }
    rw [pebblingNumber_eq_of_iso isoSwap, Nat.mul_comm]
    exact hfirst G₂ G₁ hc₁ hW hV htop2

end OMA.R_opg_pebbling_a_cartesian_product_R1_H1_R2
