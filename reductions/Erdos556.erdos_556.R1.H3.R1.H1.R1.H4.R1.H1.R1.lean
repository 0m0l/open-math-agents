import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H1.R1`

Modular 3-way decomposition of `BipGHLM` (Gao-Huo-Liu-Ma 2022 Theorem 3.1 / Liu-Ma 2018
Theorem 1.5, bipartite consecutive-length `(x, y)`-paths for ALL `k >= 1`), via strong
induction on `|V(G)| + |E(G)|` over 2-colored graphs on `Fin n`:

* `H1`: 2-connectivity reduction, `C_4` containing `x` in `G - y`, and extraction of a
  maximal induced complete bipartite core `Q = (Q_1, Q_2)` with `x in Q_2, y notin Q`,
  `|Q_1| >= |Q_2| = s + 1 >= 2`.
* `H2`: Subsection `|V(C)| = 1` (`N_G(y) subseteq Q_1 union Q_2`), closing all `k >= 2`.
* `H3`: Subsection `|V(C)| >= 2` (`y` has a neighbor outside `Q_1 union Q_2`), closing both
  `k = 2` directly (eliminating external Fan 2002 / Bondy-Vince 1998) and all `k >= 3`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1

open SimpleGraph
open scoped Classical

private def BipGHLMFin (N : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
    3 ≤ n →
    n + G.edgeFinset.card ≤ N →
    (∀ u v, G.Adj u v → col u ≠ col v) →
    ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      let Gxy : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      (Gxy.Connected ∧ ∀ v : Fin n, (Gxy.induce {w | w ≠ v}).Connected) →
      ∀ k : ℕ, 1 ≤ k →
        (∀ v : Fin n, v ≠ x → v ≠ y →
          k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
        ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
          ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def IsMaxCore {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x y : Fin n) (Q1 Q2 : Finset (Fin n)) : Prop :=
  x ∈ Q2 ∧ y ∉ Q1 ∧ y ∉ Q2 ∧
  Disjoint Q1 Q2 ∧
  2 ≤ Q2.card ∧ Q2.card ≤ Q1.card ∧
  (∀ u ∈ Q1, col u = !col x) ∧
  (∀ u ∈ Q2, col u = col x) ∧
  (∀ u ∈ Q1, ∀ v ∈ Q2, G.Adj u v) ∧
  (∀ v : Fin n, v ∉ Q1 → v ∉ Q2 → v ≠ y →
    (Q1.filter fun w => G.Adj v w).card ≤ Q2.card ∧
    (Q2.filter fun w => G.Adj v w).card ≤ Q2.card - 1)

/-- H1: 2-connectivity reduction + `C_4` containing `x` + maximal complete bipartite core `Q`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
    3 ≤ n →
    BipGHLMFin (n + G.edgeFinset.card - 1) →
    (∀ u v, G.Adj u v → col u ≠ col v) →
    ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      (Finset.univ.filter fun w : Fin n => G.Adj x w).card ≤
        (Finset.univ.filter fun w : Fin n => G.Adj y w).card →
      let Gxy : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      (Gxy.Connected ∧ ∀ v : Fin n, (Gxy.induce {w | w ≠ v}).Connected) →
      ∀ k : ℕ, 2 ≤ k →
        (∀ v : Fin n, v ≠ x → v ≠ y →
          k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
        (∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
          ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j) ∨
        (4 ≤ n ∧ G.Connected ∧ (∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) ∧
          ∃ Q1 Q2 : Finset (Fin n), IsMaxCore G col x y Q1 Q2)

/-- H2: Subsection `|V(C)| = 1` (`N_G(y) subseteq Q_1 union Q_2`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
    4 ≤ n →
    BipGHLMFin (n + G.edgeFinset.card - 1) →
    (∀ u v, G.Adj u v → col u ≠ col v) →
    ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      (Finset.univ.filter fun w : Fin n => G.Adj x w).card ≤
        (Finset.univ.filter fun w : Fin n => G.Adj y w).card →
      (G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) →
      ∀ k : ℕ, 2 ≤ k →
        (∀ v : Fin n, v ≠ x → v ≠ y →
          k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
        ∀ Q1 Q2 : Finset (Fin n), IsMaxCore G col x y Q1 Q2 →
          (∀ w : Fin n, G.Adj y w → w ∈ Q1 ∨ w ∈ Q2) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

/-- H3: Subsection `|V(C)| >= 2` (`y` has a neighbor outside `Q_1 union Q_2`), all `k >= 2`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
    4 ≤ n →
    BipGHLMFin (n + G.edgeFinset.card - 1) →
    (∀ u v, G.Adj u v → col u ≠ col v) →
    ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      (Finset.univ.filter fun w : Fin n => G.Adj x w).card ≤
        (Finset.univ.filter fun w : Fin n => G.Adj y w).card →
      (G.Connected ∧ ∀ v : Fin n, (G.induce {w | w ≠ v}).Connected) →
      ∀ k : ℕ, 2 ≤ k →
        (∀ v : Fin n, v ≠ x → v ≠ y →
          k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
        ∀ Q1 Q2 : Finset (Fin n), IsMaxCore G col x y Q1 Q2 →
          (∃ w : Fin n, G.Adj y w ∧ w ∉ Q1 ∧ w ∉ Q2) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 a b hab G hbip x y hxy hnadj Gxy h2c k hk hdeg
  have base_k1 : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 3 ≤ n →
      ∀ (x y : Fin n), x ≠ y → ¬ G.Adj x y →
      ((G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
        ∀ v : Fin n, ((G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected) →
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < 1 →
        ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
    intro n G hn x y hxy hnadj h2c
    have hz_ex : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
      have hcard : ({x, y} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        have : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        simp only [Fintype.card_fin]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨z, fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩
    obtain ⟨z, hzx, hzy⟩ := hz_ex
    let Gxy := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    obtain ⟨w1⟩ := (h2c.2 y).preconnected ⟨x, hxy⟩ ⟨z, hzy⟩
    obtain ⟨w2⟩ := (h2c.2 x).preconnected ⟨z, hzx⟩ ⟨y, hxy.symm⟩
    let φ1 : (Gxy.induce {w | w ≠ y}) →g G :=
      ⟨Subtype.val, fun {u v} h => by
        rcases h with hG | hE
        · exact hG
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact (v.2 h).elim
          · exact (u.2 h).elim⟩
    let φ2 : (Gxy.induce {w | w ≠ x}) →g G :=
      ⟨Subtype.val, fun {u v} h => by
        rcases h with hG | hE
        · exact hG
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact (u.2 h).elim
          · exact (v.2 h).elim⟩
    let P := ((w1.map φ1).append (w2.map φ2)).toPath
    have hlen : 2 ≤ P.1.length := by
      cases hp : P.1 with
      | nil => exact (hxy rfl).elim
      | @cons u v w hadj rest =>
        cases rest with
        | nil => exact (hnadj hadj).elim
        | cons _ _ => simp
    refine ⟨P.1.length, hlen, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨P.1, P.2, by omega⟩
  have bipGHLM_fin_all : ∀ N : ℕ, BipGHLMFin N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro n G col hn hle hcol x y hxy hnadj Gxy h2c k hk hdeg
      by_cases hk1 : k = 1
      · subst hk1; exact base_k1 G hn x y hxy hnadj h2c
      · have hk2 : 2 ≤ k := by omega
        have hIH : BipGHLMFin (n + G.edgeFinset.card - 1) := ih _ (by omega)
        have hsolve : ∀ (x' y' : Fin n), x' ≠ y' → ¬ G.Adj x' y' →
            (Finset.univ.filter fun w : Fin n => G.Adj x' w).card ≤
              (Finset.univ.filter fun w : Fin n => G.Adj y' w).card →
            ((G ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected ∧
              ∀ v : Fin n, ((G ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected) →
            (∀ v : Fin n, v ≠ x' → v ≠ y' →
              k + 1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj v w).card) →
            ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
              ∃ P : G.Walk x' y', P.IsPath ∧ P.length = ℓ + 2 * j := by
          intro x' y' hxy' hnadj' hdxdy h2c' hdeg'
          rcases h1 n G col hn hIH hcol x' y' hxy' hnadj' hdxdy h2c' k hk2 hdeg' with hdone | ⟨hn4, hGc, hG2c, Q1, Q2, hQ⟩
          · exact hdone
          · by_cases hyQ : ∀ w : Fin n, G.Adj y' w → w ∈ Q1 ∨ w ∈ Q2
            · exact h2 n G col hn4 hIH hcol x' y' hxy' hnadj' hdxdy ⟨hGc, hG2c⟩ k hk2 hdeg' Q1 Q2 hQ hyQ
            · push_neg at hyQ
              exact h3 n G col hn4 hIH hcol x' y' hxy' hnadj' hdxdy ⟨hGc, hG2c⟩ k hk2 hdeg' Q1 Q2 hQ hyQ
        by_cases hdx : (Finset.univ.filter fun w : Fin n => G.Adj x w).card ≤
            (Finset.univ.filter fun w : Fin n => G.Adj y w).card
        · exact hsolve x y hxy hnadj hdx h2c hdeg
        · have hsym : G ⊔ SimpleGraph.fromEdgeSet {s(y, x)} = G ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
            rw [Sym2.eq_swap]
          obtain ⟨ℓ, hℓ2, hP⟩ := hsolve y x hxy.symm (fun h => hnadj h.symm) (by omega)
            (by rwa [hsym]) (fun v hv1 hv2 => hdeg v hv2 hv1)
          refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
          obtain ⟨P, hPp, hPl⟩ := hP j hj
          exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let G' : SimpleGraph (Fin (a + b)) := G.comap e.symm
  let col : Fin (a + b) → Bool := fun v => (e.symm v).isLeft
  have hcol : ∀ u v, G'.Adj u v → col u ≠ col v := by
    intro u v hadj
    rcases hbip _ _ hadj with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · simp only [col, hl]; cases h : e.symm v <;> simp [h] at hr ⊢
    · simp only [col, hl]; cases h : e.symm u <;> simp [h] at hr ⊢
  have hxy' : e x ≠ e y := fun h => hxy (e.injective h)
  have hnadj' : ¬ G'.Adj (e x) (e y) := by simp [G', hnadj]
  let Gxy' := G' ⊔ SimpleGraph.fromEdgeSet {s(e x, e y)}
  have hadj_iff : ∀ u v : Fin a ⊕ Fin b, Gxy.Adj u v ↔ Gxy'.Adj (e u) (e v) := by
    intro u v
    simp only [Gxy, Gxy', G', SimpleGraph.sup_adj, SimpleGraph.comap_adj, Equiv.symm_apply_apply,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq,
      e.injective.eq_iff]
  let iso : Gxy ≃g Gxy' := ⟨e, fun {u v} => (hadj_iff u v).symm⟩
  have h2c' : Gxy'.Connected ∧ ∀ v : Fin (a + b), (Gxy'.induce {w | w ≠ v}).Connected := by
    refine ⟨?_, ?_⟩
    · haveI : Nonempty (Fin (a + b)) := ⟨e x⟩
      refine SimpleGraph.Connected.mk (fun u v => ?_)
      obtain ⟨w⟩ := h2c.1.preconnected (e.symm u) (e.symm v)
      have h1 : iso (e.symm u) = u := e.apply_symm_apply u
      have h2' : iso (e.symm v) = v := e.apply_symm_apply v
      rw [← h1, ← h2']
      exact (w.map iso.toHom).reachable
    · intro v
      have hv_conn := h2c.2 (e.symm v)
      let isoV : (Gxy.induce {w | w ≠ e.symm v}) ≃g (Gxy'.induce {w | w ≠ v}) :=
        { toFun := fun ⟨u, hu⟩ => ⟨e u, fun h => hu (e.injective (by rwa [e.apply_symm_apply]))⟩
          invFun := fun ⟨u, hu⟩ => ⟨e.symm u, fun h => hu (by rw [← e.apply_symm_apply u, h, e.apply_symm_apply])⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
          map_rel_iff' := fun {u w} => (hadj_iff u.1 w.1).symm }
      haveI : Nonempty ↑({w : Fin (a + b) | w ≠ v}) := by
        obtain ⟨u⟩ := hv_conn.nonempty; exact ⟨isoV u⟩
      refine SimpleGraph.Connected.mk (fun u w => ?_)
      obtain ⟨p⟩ := hv_conn.preconnected (isoV.symm u) (isoV.symm w)
      have h1 : isoV (isoV.symm u) = u := isoV.apply_symm_apply u
      have h2' : isoV (isoV.symm w) = w := isoV.apply_symm_apply w
      rw [← h1, ← h2']
      exact (p.map isoV.toHom).reachable
  have hdeg' : ∀ v : Fin (a + b), v ≠ e x → v ≠ e y →
      k + 1 ≤ (Finset.univ.filter fun w : Fin (a + b) => G'.Adj v w).card := by
    intro v hvx hvy
    have h1 := hdeg (e.symm v) (fun h => hvx (by rw [← e.apply_symm_apply v, h]))
      (fun h => hvy (by rw [← e.apply_symm_apply v, h]))
    have heq : (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj (e.symm v) w).card =
        (Finset.univ.filter fun w : Fin (a + b) => G'.Adj v w).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G',
          SimpleGraph.comap_adj, Equiv.symm_apply_apply] at hw ⊢; exact hw
      · intro w1 _ w2 _ h; exact e.injective h
      · intro w hw; refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G',
          SimpleGraph.comap_adj] at hw ⊢; exact hw
    omega
  obtain ⟨ℓ, hℓ2, hP⟩ := bipGHLM_fin_all ((a + b) + G'.edgeFinset.card)
    (a + b) G' col hab (le_refl _) hcol (e x) (e y) hxy' hnadj' h2c' k hk hdeg'
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hP j hj
  let hom : G' →g G := ⟨e.symm, fun h => h⟩
  let Q : G.Walk x y := (P.map hom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)
  have hQp : Q.IsPath := by
    have h1 : (P.map hom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hPp.support_nodup.map e.symm.injective
    simpa [Q] using h1
  exact ⟨Q, hQp, by simp [Q, hPl]⟩

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H1_R1
