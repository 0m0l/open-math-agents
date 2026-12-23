import OMAReductions.R_gillibert_fair_traversal_R1_H2_R1

-- Credit: @longvvy

/-!
# Proof of `gillibert-fair-traversal.R1.H2.R1.H1`

Fair traversal of the complete join `J` of `m ≥ 2` copies of any nonempty finite
vertex-transitive graph `H` on `W` (without assuming traceability of `H`).

## Proof outline
1. **Walk builder from vertex chains**: Any nodup spanning list `L` of `F × W` whose consecutive
   entries are adjacent in `J` yields a Hamiltonian walk in `J` whose edge list is `chainEdges L`.
2. **Symmetry group**: `SymG F H := Equiv.Perm F × (F → (H ≃g H))` acts on `J` by graph
   automorphisms `(σ, τ) · (f, x) = (σ f, τ f x)`. Vertex-transitivity of `H` implies that
   `SymG F H` acts transitively on all cross edges `{s((f, x), (g, y)) | f ≠ g}` and transitively on
   each fiber-edge orbit `F × O` for every `Aut(H)`-orbit `O ⊆ H.edgeFinset`.
3. **Edgeless fiber case**: If `H` has no edges, every edge of `J` is a cross edge, and the
   `SymG F H`-orbit of the pure cross-edge Hamiltonian path covers every edge equally often.
4. **Nonempty fiber-edge case**:
   - Partition `H.edgeFinset` into `Aut(H)`-orbits `O ∈ orbits`. Each subgraph `H_O = (W, O)` is
     `d_O`-regular with `d_O ≥ 1` and `∑ d_O = d < n`.
   - Hall's marriage theorem on the `d_O`-regular bipartite double cover of `H_O` produces a
     derangement `σ : Equiv.Perm W` with `∀ x, H_O.Adj x (σ x)`. Decomposing `σ` into cycles yields
     a spanning linear forest of `H_O` with `c_O` edges satisfying `2 * c_O ≥ n`.
   - Replicating this forest across all `m` fibers and stitching between fibers yields a Hamiltonian
     path `P_O` of `J` using `m * c_O` edges in `F × O`, `0` edges in all other orbits, and
     `m * n - 1 - m * c_O` cross edges.
   - An explicit positive integer linear combination of the `SymG F H`-orbits of `P_O` (`O ∈ orbits`)
     and of the pure cross-edge path `P_cross` covers every edge of `J` exactly `b₀ * ∏ a_O > 0`
     times.
-/

namespace GillibertJoinH1

open SimpleGraph Finset
open OMA.S_gillibert_fair_traversal

section WalkFromChain

variable {V : Type*} {G : SimpleGraph V}

private def chainEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: tl => s(u, v) :: chainEdges (v :: tl)

private lemma chainEdges_length (L : List V) :
    (chainEdges L).length = L.length - 1 := by
  induction L with
  | nil => rfl
  | cons u tl ih =>
    cases tl with
    | nil => rfl
    | cons v tl' =>
      simp only [chainEdges, List.length_cons] at ih ⊢
      omega

private def walkOfChain :
    ∀ (L : List V) (hL : L ≠ []) (_ : L.IsChain G.Adj), G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => absurd rfl hL
  | [_], _, _ => Walk.nil
  | u :: v :: tl, _, hC =>
    have huv : G.Adj u v := (List.isChain_cons_cons.mp hC).1
    have htl : (v :: tl).IsChain G.Adj := (List.isChain_cons_cons.mp hC).2
    Walk.cons huv (walkOfChain (v :: tl) (List.cons_ne_nil v tl) htl)

private lemma walkOfChain_support (L : List V) (hL : L ≠ []) (hC : L.IsChain G.Adj) :
    (walkOfChain L hL hC).support = L := by
  induction L with
  | nil => exact absurd rfl hL
  | cons u tl ih =>
    cases tl with
    | nil => rfl
    | cons v tl' =>
      change u :: (walkOfChain (v :: tl') (List.cons_ne_nil v tl')
        (List.isChain_cons_cons.mp hC).2).support = u :: v :: tl'
      rw [ih (List.cons_ne_nil v tl') (List.isChain_cons_cons.mp hC).2]

private lemma walkOfChain_edges (L : List V) (hL : L ≠ []) (hC : L.IsChain G.Adj) :
    (walkOfChain L hL hC).edges = chainEdges L := by
  induction L with
  | nil => exact absurd rfl hL
  | cons u tl ih =>
    cases tl with
    | nil => rfl
    | cons v tl' =>
      change s(u, v) :: (walkOfChain (v :: tl') (List.cons_ne_nil v tl')
        (List.isChain_cons_cons.mp hC).2).edges = s(u, v) :: chainEdges (v :: tl')
      rw [ih (List.cons_ne_nil v tl') (List.isChain_cons_cons.mp hC).2]

private lemma walkOfChain_isHamiltonian [Fintype V] [DecidableEq V]
    (L : List V) (hL : L ≠ []) (hC : L.IsChain G.Adj)
    (hnodup : L.Nodup) (hmem : ∀ v : V, v ∈ L) :
    (walkOfChain L hL hC).IsHamiltonian := by
  intro v
  rw [walkOfChain_support]
  exact List.count_eq_one_of_mem hnodup (hmem v)

private lemma chainEdges_append (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    chainEdges (L₁ ++ L₂) =
      chainEdges L₁ ++ [s(L₁.getLast h₁, L₂.head h₂)] ++ chainEdges L₂ := by
  induction L₁ with
  | nil => exact absurd rfl h₁
  | cons u tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons w tl₂ => rfl
    | cons v tl' =>
      have hne : v :: tl' ≠ [] := List.cons_ne_nil v tl'
      change s(u, v) :: chainEdges ((v :: tl') ++ L₂) =
        s(u, v) :: (chainEdges (v :: tl') ++ [s((u :: v :: tl').getLast h₁, L₂.head h₂)] ++ chainEdges L₂)
      rw [ih hne]
      rfl

private lemma isChain_append_of_adj {L₁ L₂ : List V} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hc₁ : L₁.IsChain G.Adj) (hc₂ : L₂.IsChain G.Adj)
    (hadj : G.Adj (L₁.getLast h₁) (L₂.head h₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  induction L₁ with
  | nil => exact absurd rfl h₁
  | cons u tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons w tl₂ =>
        exact List.isChain_cons_cons.mpr ⟨hadj, hc₂⟩
    | cons v tl' =>
      have ⟨huv, htl⟩ := List.isChain_cons_cons.mp hc₁
      exact List.isChain_cons_cons.mpr ⟨huv, ih (List.cons_ne_nil v tl') htl hadj⟩

private lemma chainEdges_map {V₁ V₂ : Type*} (φ : V₁ → V₂) (L : List V₁) :
    chainEdges (L.map φ) = (chainEdges L).map (Sym2.map φ) := by
  induction L with
  | nil => rfl
  | cons u tl ih =>
    cases tl with
    | nil => rfl
    | cons v tl' =>
      change s(φ u, φ v) :: chainEdges ((v :: tl').map φ) =
        s(φ u, φ v) :: (chainEdges (v :: tl')).map (Sym2.map φ)
      rw [ih]

end WalkFromChain

section SymmetryAndJoin

private abbrev SymG (F : Type) {W : Type} (H : SimpleGraph W) := Equiv.Perm F × (F → (H ≃g H))

private def actFun {F W : Type} {H : SimpleGraph W} (γ : SymG F H) (p : F × W) : F × W :=
  (γ.1 p.1, γ.2 p.1 p.2)

private def actEquiv {F W : Type} {H : SimpleGraph W} (γ : SymG F H) : (F × W) ≃ (F × W) where
  toFun := actFun γ
  invFun := fun p => (γ.1.symm p.1, (γ.2 (γ.1.symm p.1)).symm p.2)
  left_inv := fun ⟨f, x⟩ => by simp [actFun]
  right_inv := fun ⟨f, x⟩ => by simp [actFun]

private def actIso {F W : Type} {H : SimpleGraph W} {J : SimpleGraph (F × W)}
    (hJ : ∀ (f g : F) (x y : W), J.Adj (f, x) (g, y) ↔ (f ≠ g ∨ (f = g ∧ H.Adj x y)))
    (γ : SymG F H) : J ≃g J where
  toEquiv := actEquiv γ
  map_rel_iff' := by
    rintro ⟨f, x⟩ ⟨g, y⟩
    change J.Adj (γ.1 f, γ.2 f x) (γ.1 g, γ.2 g y) ↔ J.Adj (f, x) (g, y)
    rw [hJ, hJ, γ.1.injective.ne_iff, γ.1.injective.eq_iff]
    by_cases hfg : f = g
    · subst hfg; simp [(γ.2 f).map_rel_iff]
    · simp [hfg]

private def mulSymG {F W : Type} {H : SimpleGraph W} (γ₁ γ₂ : SymG F H) : SymG F H :=
  (γ₁.1 * γ₂.1, fun f => (γ₂.2 f).trans (γ₁.2 (γ₂.1 f)))

private lemma actFun_mulSymG {F W : Type} {H : SimpleGraph W} (γ₁ γ₂ : SymG F H) (p : F × W) :
    actFun (mulSymG γ₁ γ₂) p = actFun γ₁ (actFun γ₂ p) := by
  rcases p with ⟨f, x⟩
  rfl

private lemma orbit_cov_eq_of_exists_symG {F W : Type} [Fintype F] [Fintype W] [DecidableEq F] [DecidableEq W]
    {H : SimpleGraph W} [Fintype (H ≃g H)] {J : SimpleGraph (F × W)}
    (hJ : ∀ (f g : F) (x y : W), J.Adj (f, x) (g, y) ↔ (f ≠ g ∨ (f = g ∧ H.Adj x y)))
    {a b : F × W} (P : J.Walk a b) {e₁ e₂ : Sym2 (F × W)}
    (hγ : ∃ γ₀ : SymG F H, Sym2.map (actFun γ₀) e₁ = e₂) :
    (Finset.univ.filter fun γ : SymG F H => e₁ ∈ (P.map (actIso hJ γ).toHom).edges).card =
      (Finset.univ.filter fun γ : SymG F H => e₂ ∈ (P.map (actIso hJ γ).toHom).edges).card := by
  classical
  obtain ⟨γ₀, hγ₀⟩ := hγ
  let eG : SymG F H ≃ SymG F H := {
    toFun := fun γ => mulSymG γ₀ γ
    invFun := fun γ => (γ₀.1⁻¹ * γ.1, fun f => (γ.2 f).trans (γ₀.2 (γ₀.1⁻¹ (γ.1 f))).symm)
    left_inv := fun ⟨σ, τ⟩ => by
      ext
      · simp [mulSymG]
      · rename_i f x
        change (γ₀.2 (γ₀.1⁻¹ (γ₀.1 (σ f)))).symm (γ₀.2 (σ f) (τ f x)) = τ f x
        have h1 : γ₀.1⁻¹ (γ₀.1 (σ f)) = σ f := γ₀.1.symm_apply_apply (σ f)
        rw [h1]
        exact (γ₀.2 (σ f)).symm_apply_apply (τ f x)
    right_inv := fun ⟨σ, τ⟩ => by
      ext
      · simp [mulSymG]
      · rename_i f x
        change γ₀.2 (γ₀.1⁻¹ (σ f)) ((γ₀.2 (γ₀.1⁻¹ (σ f))).symm (τ f x)) = τ f x
        exact (γ₀.2 (γ₀.1⁻¹ (σ f))).apply_symm_apply (τ f x)
  }
  refine Finset.card_bij (fun γ _ => eG γ) ?_ ?_ ?_
  · intro γ hγ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
    rw [Walk.edges_map, List.mem_map] at hγ' ⊢
    obtain ⟨d, hd, hde⟩ := hγ'
    refine ⟨d, hd, ?_⟩
    change Sym2.map (actFun (mulSymG γ₀ γ)) d = e₂
    have hcomp : actFun (mulSymG γ₀ γ) = actFun γ₀ ∘ actFun γ := funext (actFun_mulSymG γ₀ γ)
    rw [hcomp, ← Sym2.map_map]
    change Sym2.map (actFun γ) d = e₁ at hde
    change Sym2.map (actFun γ₀) (Sym2.map (actFun γ) d) = e₂
    rw [hde, hγ₀]
  · intro γ₁ _ γ₂ _ heq
    exact eG.injective heq
  · intro γ hγ'
    refine ⟨eG.symm γ, ?_, eG.apply_symm_apply γ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
    rw [Walk.edges_map, List.mem_map] at hγ' ⊢
    obtain ⟨d, hd, hde⟩ := hγ'
    refine ⟨d, hd, ?_⟩
    apply Sym2.map.injective (actEquiv γ₀).injective
    change Sym2.map (actFun γ₀) (Sym2.map (actFun (eG.symm γ)) d) = Sym2.map (actFun γ₀) e₁
    rw [hγ₀, Sym2.map_map]
    have hcomp : actFun γ₀ ∘ actFun (eG.symm γ) = actFun (eG (eG.symm γ)) :=
      (funext (actFun_mulSymG γ₀ (eG.symm γ))).symm
    rw [hcomp, eG.apply_symm_apply]
    exact hde

private lemma exists_perm_pair {α : Type*} [DecidableEq α]
    {a₁ b₁ a₂ b₂ : α} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    ∃ σ : Equiv.Perm α, σ a₁ = a₂ ∧ σ b₁ = b₂ := by
  let σ₁ := Equiv.swap a₁ a₂
  let σ₂ := Equiv.swap (σ₁ b₁) b₂
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · have hne : σ₁ b₁ ≠ a₂ := by
      intro heq
      have : b₁ = a₁ := σ₁.injective (heq.trans (Equiv.swap_apply_left a₁ a₂).symm)
      exact h₁ this.symm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, σ₂, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h₂
  · simp [σ₁, σ₂]

private lemma exists_symG_cross {F W : Type} [DecidableEq F] {H : SimpleGraph W}
    (hvt : IsVertexTransitive H)
    {f₁ g₁ f₂ g₂ : F} {x₁ y₁ x₂ y₂ : W} (h₁ : f₁ ≠ g₁) (h₂ : f₂ ≠ g₂) :
    ∃ γ : SymG F H, Sym2.map (actFun γ) s((f₁, x₁), (g₁, y₁)) = s((f₂, x₂), (g₂, y₂)) := by
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_pair h₁ h₂
  obtain ⟨α, hα⟩ := hvt x₁ x₂
  obtain ⟨β, hβ⟩ := hvt y₁ y₂
  refine ⟨(σ, fun f => if f = f₁ then α else if f = g₁ then β else SimpleGraph.Iso.refl), ?_⟩
  simp only [Sym2.map_mk, actFun, ↓reduceIte, hσ1, hσ2, hα, h₁.symm, hβ]

private lemma exists_symG_fiber {F W : Type} [DecidableEq F] {H : SimpleGraph W}
    {f₁ f₂ : F} {e₁ e₂ : Sym2 W} (α : H ≃g H) (hα : Sym2.map α e₁ = e₂) :
    ∃ γ : SymG F H,
      Sym2.map (actFun γ) (Sym2.map (fun x => (f₁, x)) e₁) =
        Sym2.map (fun x => (f₂, x)) e₂ := by
  refine ⟨(Equiv.swap f₁ f₂, fun _ => α), ?_⟩
  rw [Sym2.map_map, ← hα, Sym2.map_map]
  congr 1
  funext x
  simp [actFun]

private lemma double_count_symG {F W : Type} [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [Fintype (H ≃g H)] {J : SimpleGraph (F × W)}
    (hJ : ∀ (f g : F) (x y : W), J.Adj (f, x) (g, y) ↔ (f ≠ g ∨ (f = g ∧ H.Adj x y)))
    {a b : F × W} (P : J.Walk a b) (hP : P.IsHamiltonian)
    (E : Finset (Sym2 (F × W)))
    (hinv : ∀ γ : SymG F H, ∀ e : Sym2 (F × W), Sym2.map (actFun γ) e ∈ E ↔ e ∈ E)
    (c : ℕ)
    (hconst : ∀ e ∈ E,
      (Finset.univ.filter fun γ : SymG F H => e ∈ (P.map (actIso hJ γ).toHom).edges).card = c) :
    E.card * c = Fintype.card (SymG F H) * (P.edges.countP (fun e => decide (e ∈ E))) := by
  classical
  have hnodupP : P.edges.Nodup := hP.isPath.edges_nodup
  have h1 : E.card * c =
      ∑ e ∈ E, (Finset.univ.filter fun γ : SymG F H => e ∈ (P.map (actIso hJ γ).toHom).edges).card := by
    rw [Finset.sum_congr rfl (fun e he => hconst e he), Finset.sum_const, smul_eq_mul]
  rw [h1]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ γ : SymG F H,
      (∑ e ∈ E, if e ∈ (P.map (actIso hJ γ).toHom).edges then 1 else 0) =
        P.edges.countP (fun e => decide (e ∈ E)) := by
    intro γ
    rw [← Finset.card_filter]
    have hfilt : (E.filter fun e => e ∈ (P.map (actIso hJ γ).toHom).edges) =
        (P.edges.toFinset.filter fun e => e ∈ E).image (Sym2.map (actFun γ)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨heE, ⟨d, hd, rfl⟩⟩
        exact ⟨d, ⟨hd, (hinv γ d).mp heE⟩, rfl⟩
      · rintro ⟨d, ⟨hd, hdE⟩, rfl⟩
        exact ⟨(hinv γ d).mpr hdE, ⟨d, hd, rfl⟩⟩
    have hinjγ : Function.Injective (actFun γ) := (actEquiv γ).injective
    rw [hfilt, Finset.card_image_of_injective _ (Sym2.map.injective hinjγ)]
    rw [List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnodupP.filter _)]
    congr 1
    ext e
    simp
  rw [Finset.sum_congr rfl (fun γ _ => hinner γ), Finset.sum_const, Finset.card_univ, smul_eq_mul]

private def isCrossEdge {F W : Type} [DecidableEq F] (e : Sym2 (F × W)) : Bool :=
  Sym2.lift ⟨fun p q => decide (p.1 ≠ q.1), fun p q => by simp [ne_comm]⟩ e

private lemma isCrossEdge_pair {F W : Type} [DecidableEq F] (p q : F × W) :
    isCrossEdge s(p, q) = decide (p.1 ≠ q.1) := rfl

private lemma isCrossEdge_map_actFun {F W : Type} [DecidableEq F]
    {H : SimpleGraph W} (γ : SymG F H) (e : Sym2 (F × W)) :
    isCrossEdge (Sym2.map (actFun γ) e) = isCrossEdge e := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.map_mk, isCrossEdge_pair, actFun]
    exact decide_eq_decide.mpr γ.1.injective.ne_iff

private lemma twice_card_crossEdges {F W : Type} [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W] :
    2 * (Finset.univ.filter fun e : Sym2 (F × W) => isCrossEdge e = true).card =
      Fintype.card F * (Fintype.card F - 1) * Fintype.card W ^ 2 := by
  classical
  let E := Finset.univ.filter fun e : Sym2 (F × W) => isCrossEdge e = true
  let P := Finset.univ.filter fun pq : (F × W) × (F × W) => pq.1.1 ≠ pq.2.1
  have hP_card : P.card = Fintype.card F * (Fintype.card F - 1) * Fintype.card W ^ 2 := by
    let Q := Finset.univ.filter fun fg : F × F => fg.1 ≠ fg.2
    have hQ : Q.card = Fintype.card F * (Fintype.card F - 1) := by
      let D := Finset.univ.filter fun fg : F × F => fg.1 = fg.2
      have hdiag : D.card = Fintype.card F := by
        refine Finset.card_bij (fun fg _ => fg.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · rintro ⟨f₁, g₁⟩ h₁ ⟨f₂, g₂⟩ h₂ heq
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          subst h₁; subst h₂; subst heq; rfl
        · intro f _
          exact ⟨(f, f), by simp [D], rfl⟩
      have hsum : D.card + Q.card = (Finset.univ : Finset (F × F)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ⟨f, g⟩
          simp only [D, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro fg h1 h2
          simp only [D, Q, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2 h1
      rw [hdiag, Finset.card_univ, Fintype.card_prod] at hsum
      cases hF : Fintype.card F with
      | zero => rw [hF] at hsum; omega
      | succ m =>
        rw [hF] at hsum
        simp only [Nat.add_sub_cancel]
        have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
        omega
    have hPQ : P.card = Q.card * (Fintype.card W * Fintype.card W) := by
      rw [← Fintype.card_prod]
      have hbij : P.card = (Q ×ˢ (Finset.univ : Finset (W × W))).card := by
        refine Finset.card_bij (fun pq _ => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))) ?_ ?_ ?_
        · rintro ⟨⟨f, x⟩, ⟨g, y⟩⟩ h
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢
          exact ⟨h, trivial⟩
        · rintro ⟨⟨f₁, x₁⟩, ⟨g₁, y₁⟩⟩ _ ⟨⟨f₂, x₂⟩, ⟨g₂, y₂⟩⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
        · rintro ⟨⟨f, g⟩, ⟨x, y⟩⟩ h
          simp only [Q, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact ⟨((f, x), (g, y)), by simp [P, h.1], rfl⟩
      rw [hbij, Finset.card_product, Finset.card_univ]
    rw [hPQ, hQ, sq, mul_assoc]
  rw [← hP_card]
  have hfib : P.card = ∑ e ∈ E, (P.filter fun pq => s(pq.1, pq.2) = e).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨p, q⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, E, P, Finset.mem_univ, true_and]
      constructor
      · intro hpq
        exact ⟨s(p, q), by simp [isCrossEdge_pair, hpq], hpq, rfl⟩
      · rintro ⟨_, _, hpq, _⟩
        exact hpq
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro pq h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  rw [hfib]
  have htwo : ∀ e ∈ E, (P.filter fun pq => s(pq.1, pq.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, isCrossEdge_pair, decide_eq_true_eq] at he
      have hpq : p ≠ q := fun h => he (congrArg Prod.fst h)
      have hset : (P.filter fun ab => s(ab.1, ab.2) = s(p, q)) = {(p, q), (q, p)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      simp only [Prod.mk.injEq] at h
      exact hpq h.1
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

end SymmetryAndJoin

section HallForest

private lemma exists_derangement_of_regular {W : Type} [Fintype W] [DecidableEq W]
    (H₀ : SimpleGraph W) [DecidableRel H₀.Adj]
    (d : ℕ) (hd : 0 < d) (hreg : ∀ x : W, H₀.degree x = d) :
    ∃ σ : Equiv.Perm W, ∀ x : W, H₀.Adj x (σ x) := by
  classical
  have hhall : ∀ s : Finset W, s.card ≤ (s.biUnion fun x => H₀.neighborFinset x).card := by
    intro s
    set t := s.biUnion (fun x => H₀.neighborFinset x)
    have hle : d * s.card ≤ d * t.card := by
      calc d * s.card
          = ∑ x ∈ s, (H₀.neighborFinset x).card := by
              simp only [SimpleGraph.card_neighborFinset_eq_degree, hreg, Finset.sum_const,
                smul_eq_mul, mul_comm]
        _ = ∑ x ∈ s, ∑ y ∈ t, if H₀.Adj x y then 1 else 0 := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [← Finset.card_filter]
              congr 1
              ext y
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              constructor
              · intro hxy
                exact ⟨Finset.mem_biUnion.mpr ⟨x, hx, (H₀.mem_neighborFinset x y).mpr hxy⟩, hxy⟩
              · exact And.right
        _ = ∑ y ∈ t, ∑ x ∈ s, if H₀.Adj x y then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ y ∈ t, (H₀.neighborFinset y).card := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [← Finset.card_filter]
              refine Finset.card_le_card fun x hx => ?_
              simp only [Finset.mem_filter] at hx
              exact (H₀.mem_neighborFinset y x).mpr hx.2.symm
        _ = d * t.card := by
              simp only [SimpleGraph.card_neighborFinset_eq_degree, hreg, Finset.sum_const,
                smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_left hle hd
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : W => H₀.neighborFinset x)).mp hhall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun x => ?_⟩
  exact (H₀.mem_neighborFinset x (f x)).mp (hf_mem x)

private def orbitList {W : Type} (σ : Equiv.Perm W) (x : W) (k : ℕ) : List W :=
  (List.range k).map (fun i => (σ ^ i) x)

private lemma orbitList_length {W : Type} (σ : Equiv.Perm W) (x : W) (k : ℕ) :
    (orbitList σ x k).length = k := by
  simp [orbitList]

private lemma orbitList_isChain {W : Type} (H₀ : SimpleGraph W) (σ : Equiv.Perm W)
    (hσ : ∀ x : W, H₀.Adj x (σ x)) (x : W) (k : ℕ) :
    (orbitList σ x k).IsChain H₀.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [orbitList, List.getElem_map, List.getElem_range]
  have hpow : (σ ^ (i + 1)) x = σ ((σ ^ i) x) := by
    rw [pow_succ']
    rfl
  rw [hpow]
  exact hσ ((σ ^ i) x)

private lemma exists_cycle_period {W : Type} [Fintype W] (σ : Equiv.Perm W) (x : W) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = x := by
  have hfin : ∃ i j : ℕ, i < j ∧ (σ ^ i) x = (σ ^ j) x := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun i : ℕ => (σ ^ i) x) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (h i j hlt)
      · rfl
      · exact absurd hij.symm (h j i hgt)
    exact not_injective_infinite_finite _ hinj
  obtain ⟨i, j, hij, heq⟩ := hfin
  refine ⟨j - i, by omega, ?_⟩
  have h1 : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
    have : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ (i + (j - i))) x := by
      rw [pow_add]
      rfl
    rw [this, Nat.add_sub_cancel' (le_of_lt hij)]
    exact heq.symm
  exact (σ ^ i).injective h1

private lemma exists_spanning_forest_aux {W : Type} [Fintype W] [DecidableEq W]
    (H₀ : SimpleGraph W) (σ : Equiv.Perm W)
    (hσ : ∀ x : W, H₀.Adj x (σ x)) :
    ∀ (m : ℕ) (S : Finset W), S.card ≤ m → (∀ x ∈ S, σ x ∈ S) →
      ∃ blocks : List (List W),
        (∀ B ∈ blocks, B ≠ []) ∧
        (∀ B ∈ blocks, B.IsChain H₀.Adj) ∧
        blocks.flatten.Nodup ∧
        (∀ x : W, x ∈ blocks.flatten ↔ x ∈ S) ∧
        S.card ≤ 2 * (blocks.map (fun B => B.length - 1)).sum := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hSe
    exact ⟨[], by simp, by simp, List.nodup_nil, by simp, by simp⟩
  | succ m ih =>
    intro S hS hinv
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hex := exists_cycle_period σ x
      set k := Nat.find hex
      have hk_pos : 0 < k := (Nat.find_spec hex).1
      have hk_eq : (σ ^ k) x = x := (Nat.find_spec hex).2
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        have hfix : σ x = x := by simpa [hk1] using hk_eq
        have hadj := hσ x
        rw [hfix] at hadj
        exact H₀.loopless.irrefl x hadj
      let B := orbitList σ x k
      have hB_len : B.length = k := orbitList_length σ x k
      have hB_ne : B ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [hB_len, List.length_nil] at this
        omega
      have hB_nodup : B.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hij
        rcases a with ⟨i, hi⟩
        rcases b with ⟨j, hj⟩
        rw [hB_len] at hi hj
        simp only [B, orbitList, List.getElem_map, List.getElem_range] at hij
        apply Fin.ext
        dsimp only
        by_contra hne_ij
        rcases lt_or_gt_of_ne hne_ij with hlt | hgt
        · have hper : (σ ^ (j - i)) x = x := by
            have h1 : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
              have : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ (i + (j - i))) x := by rw [pow_add]; rfl
              rw [this, Nat.add_sub_cancel' (le_of_lt hlt)]
              exact hij.symm
            exact (σ ^ i).injective h1
          exact Nat.find_min hex (show j - i < k by omega) ⟨by omega, hper⟩
        · have hper : (σ ^ (i - j)) x = x := by
            have h1 : (σ ^ j) ((σ ^ (i - j)) x) = (σ ^ j) x := by
              have : (σ ^ j) ((σ ^ (i - j)) x) = (σ ^ (j + (i - j))) x := by rw [pow_add]; rfl
              rw [this, Nat.add_sub_cancel' (le_of_lt hgt)]
              exact hij
            exact (σ ^ j).injective h1
          exact Nat.find_min hex (show i - j < k by omega) ⟨by omega, hper⟩
      have hB_sub : ∀ y ∈ B, y ∈ S := by
        intro y hy
        simp only [B, orbitList, List.mem_map, List.mem_range] at hy
        obtain ⟨i, _, rfl⟩ := hy
        clear ‹i < k›
        induction i with
        | zero => simpa using hx
        | succ i ihi =>
          have : (σ ^ (i + 1)) x = σ ((σ ^ i) x) := by rw [pow_succ']; rfl
          rw [this]
          exact hinv _ ihi
      have hB_inv : ∀ y ∈ B, σ y ∈ B := by
        intro y hy
        simp only [B, orbitList, List.mem_map, List.mem_range] at hy ⊢
        obtain ⟨i, hi, rfl⟩ := hy
        by_cases hlast : i + 1 < k
        · refine ⟨i + 1, hlast, ?_⟩
          rw [pow_succ']; rfl
        · have hik : i + 1 = k := by omega
          refine ⟨0, hk_pos, ?_⟩
          have : σ ((σ ^ i) x) = (σ ^ (i + 1)) x := by rw [pow_succ']; rfl
          rw [this, hik, hk_eq, pow_zero]
          rfl
      let S' := S \ B.toFinset
      have hB_card : B.toFinset.card = k := by
        rw [List.toFinset_card_of_nodup hB_nodup, hB_len]
      have hB_sub_fin : B.toFinset ⊆ S := fun y hy => hB_sub y (List.mem_toFinset.mp hy)
      have hS'_card : S'.card + k = S.card := by
        have := Finset.card_sdiff_add_card_eq_card hB_sub_fin
        rwa [hB_card] at this
      have hS'_inv : ∀ y ∈ S', σ y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_sdiff, List.mem_toFinset] at hy ⊢
        refine ⟨hinv y hy.1, fun hσy => hy.2 ?_⟩
        have himg : (B.toFinset.image σ) = B.toFinset := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            exact List.mem_toFinset.mpr (hB_inv w (List.mem_toFinset.mp hw))
          · rw [Finset.card_image_of_injective _ σ.injective]
        have : σ y ∈ B.toFinset.image σ := himg.symm ▸ List.mem_toFinset.mpr hσy
        obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp this
        have hyw : y = w := σ.injective hw_eq.symm
        rw [hyw]
        exact List.mem_toFinset.mp hw
      obtain ⟨rest, hrest_ne, hrest_ch, hrest_nd, hrest_mem, hrest_le⟩ :=
        ih S' (by omega) hS'_inv
      refine ⟨B :: rest, ?_, ?_, ?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_cons.mp hC with hCB | hC'
        · rw [hCB]; exact hB_ne
        · exact hrest_ne C hC'
      · intro C hC
        rcases List.mem_cons.mp hC with hCB | hC'
        · rw [hCB]; exact orbitList_isChain H₀ σ hσ x k
        · exact hrest_ch C hC'
      · simp only [List.flatten_cons]
        rw [List.nodup_append]
        refine ⟨hB_nodup, hrest_nd, ?_⟩
        intro a ha b hb hab
        subst hab
        have haS' := (hrest_mem a).mp hb
        exact (Finset.mem_sdiff.mp haS').2 (List.mem_toFinset.mpr ha)
      · intro y
        simp only [List.flatten_cons, List.mem_append, hrest_mem, S', Finset.mem_sdiff, List.mem_toFinset]
        constructor
        · rintro (hy | ⟨hy, _⟩)
          · exact hB_sub y hy
          · exact hy
        · intro hy
          by_cases hyB : y ∈ B
          · exact Or.inl hyB
          · exact Or.inr ⟨hy, hyB⟩
      · simp only [List.map_cons, List.sum_cons, hB_len]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], by simp, by simp, List.nodup_nil, by simp, by simp⟩

private lemma exists_spanning_forest {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H₀ : SimpleGraph W) [DecidableRel H₀.Adj]
    (d : ℕ) (hd : 0 < d) (hreg : ∀ x : W, H₀.degree x = d) :
    ∃ blocks : List (List W),
      blocks ≠ [] ∧
      (∀ B ∈ blocks, B ≠ []) ∧
      (∀ B ∈ blocks, B.IsChain H₀.Adj) ∧
      blocks.flatten.Nodup ∧
      (∀ x : W, x ∈ blocks.flatten) ∧
      Fintype.card W ≤ 2 * (blocks.map (fun B => B.length - 1)).sum := by
  classical
  obtain ⟨σ, hσ⟩ := exists_derangement_of_regular H₀ d hd hreg
  obtain ⟨blocks, hne, hch, hnd, hmem, hle⟩ :=
    exists_spanning_forest_aux H₀ σ hσ (Fintype.card W) Finset.univ
      (by simp) (fun _ _ => Finset.mem_univ _)
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos
  have hblocks_ne : blocks ≠ [] := by
    intro h
    subst h
    simp only [List.map_nil, List.sum_nil, mul_zero, Finset.card_univ, Nat.le_zero] at hle
    omega
  exact ⟨blocks, hblocks_ne, hne, hch, hnd, fun x => (hmem x).mpr (Finset.mem_univ x), by simpa using hle⟩

end HallForest

section StitchedPath

private def liftFiberEdge {F W : Type} (f : F) (e : Sym2 W) : Sym2 (F × W) :=
  Sym2.map (fun x : W => (f, x)) e

private def fiberEdgesOf {F W : Type} [Fintype F] [DecidableEq F] [DecidableEq W]
    (O : Finset (Sym2 W)) : Finset (Sym2 (F × W)) :=
  (Finset.univ : Finset F).biUnion fun f => O.image (liftFiberEdge f)

private lemma mem_fiberEdgesOf_iff {F W : Type} [Fintype F] [DecidableEq F] [DecidableEq W]
    {O : Finset (Sym2 W)} {e : Sym2 (F × W)} :
    e ∈ fiberEdgesOf O ↔ ∃ f : F, ∃ d ∈ O, liftFiberEdge f d = e := by
  simp [fiberEdgesOf]

private lemma fiberEdgesOf_card {F W : Type} [Fintype F] [DecidableEq F] [DecidableEq W]
    (O : Finset (Sym2 W)) :
    (fiberEdgesOf (F := F) O).card = Fintype.card F * O.card := by
  classical
  rw [fiberEdgesOf, Finset.card_biUnion]
  · have hinj : ∀ f : F, Function.Injective (liftFiberEdge (W := W) f) := fun f =>
      Sym2.map.injective (fun _ _ h => (Prod.mk.inj h).2)
    simp only [Finset.card_image_of_injective _ (hinj _), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro f₁ _ f₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h₁ h₂
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨d₂, _, heq⟩ := Finset.mem_image.mp h₂
    induction d₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction d₂ using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [liftFiberEdge, Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
          Prod.mk.injEq] at heq
        rcases heq with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact hne h.symm

private lemma mem_fiberEdgesOf_actFun {F W : Type} [Fintype F] [DecidableEq F] [DecidableEq W]
    {H : SimpleGraph W}
    (O : Finset (Sym2 W)) (hO_inv : ∀ α : H ≃g H, ∀ d : Sym2 W, Sym2.map α d ∈ O ↔ d ∈ O)
    (γ : SymG F H) (e : Sym2 (F × W)) :
    Sym2.map (actFun γ) e ∈ fiberEdgesOf O ↔ e ∈ fiberEdgesOf O := by
  simp only [mem_fiberEdgesOf_iff]
  constructor
  · rintro ⟨f, d, hd, hEq⟩
    refine ⟨γ.1.symm f, Sym2.map (γ.2 (γ.1.symm f)).symm d, (hO_inv _ d).mpr hd, ?_⟩
    apply Sym2.map.injective (actEquiv γ).injective
    change Sym2.map (actFun γ) (liftFiberEdge (γ.1.symm f) (Sym2.map (γ.2 (γ.1.symm f)).symm d)) =
      Sym2.map (actFun γ) e
    rw [← hEq]
    change Sym2.map (actFun γ) (Sym2.map (fun x => (γ.1.symm f, x)) (Sym2.map (γ.2 (γ.1.symm f)).symm d)) =
      Sym2.map (fun x => (f, x)) d
    rw [Sym2.map_map, Sym2.map_map]
    congr 1
    funext x
    simp [actFun]
  · rintro ⟨f, d, hd, rfl⟩
    refine ⟨γ.1 f, Sym2.map (γ.2 f) d, (hO_inv (γ.2 f) d).mpr hd, ?_⟩
    change Sym2.map (fun x => (γ.1 f, x)) (Sym2.map (γ.2 f) d) =
      Sym2.map (actFun γ) (Sym2.map (fun x => (f, x)) d)
    rw [Sym2.map_map, Sym2.map_map]
    rfl

private def blockChain {F W : Type} (fs : List F) (B : List W) : List (F × W) :=
  fs.flatMap (fun f => B.map (fun w => (f, w)))

private lemma blockChain_cons {F W : Type} (f : F) (fs : List F) (B : List W) :
    blockChain (f :: fs) B = B.map (fun w => (f, w)) ++ blockChain fs B := rfl

private lemma blockChain_ne_nil {F W : Type} {fs : List F} {B : List W} (hfs : fs ≠ []) (hB : B ≠ []) :
    blockChain fs B ≠ [] := by
  cases fs with
  | nil => exact absurd rfl hfs
  | cons f tl =>
    simp only [blockChain_cons, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
    intro h
    exact hB h.1

private lemma blockChain_head {F W : Type} {fs : List F} {B : List W} (hfs : fs ≠ []) (hB : B ≠ []) :
    (blockChain fs B).head (blockChain_ne_nil hfs hB) = (fs.head hfs, B.head hB) := by
  cases fs with
  | nil => exact absurd rfl hfs
  | cons f tl =>
    cases B with
    | nil => exact absurd rfl hB
    | cons w tw => rfl

private lemma blockChain_getLast {F W : Type} {fs : List F} {B : List W} (hfs : fs ≠ []) (hB : B ≠ []) :
    (blockChain fs B).getLast (blockChain_ne_nil hfs hB) = (fs.getLast hfs, B.getLast hB) := by
  induction fs with
  | nil => exact absurd rfl hfs
  | cons f tl ih =>
    cases tl with
    | nil =>
      simp only [blockChain, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.getLast_singleton]
      exact List.getLast_map (by simpa using hB)
    | cons f' tl' =>
      have hne : f' :: tl' ≠ [] := List.cons_ne_nil f' tl'
      have h1 : (blockChain (f :: f' :: tl') B).getLast (blockChain_ne_nil hfs hB) =
          (blockChain (f' :: tl') B).getLast (blockChain_ne_nil hne hB) :=
        List.getLast_append_of_ne_nil (l := B.map fun w => (f, w)) (l' := blockChain (f' :: tl') B)
          (blockChain_ne_nil hfs hB) (blockChain_ne_nil hne hB)
      rw [h1, ih hne, List.getLast_cons hne]

private lemma blockChain_isChain {F W : Type} {H : SimpleGraph W} {J : SimpleGraph (F × W)}
    (hJ : ∀ (f g : F) (x y : W), J.Adj (f, x) (g, y) ↔ (f ≠ g ∨ (f = g ∧ H.Adj x y)))
    {fs : List F} {B : List W} (hfs : fs ≠ []) (hB : B ≠ [])
    (hfs_ch : fs.IsChain (· ≠ ·)) (hB_ch : B.IsChain H.Adj) :
    (blockChain fs B).IsChain J.Adj := by
  induction fs with
  | nil => exact absurd rfl hfs
  | cons f tl ih =>
    have hmap_ch : (B.map (fun w => (f, w))).IsChain J.Adj := by
      rw [List.isChain_iff_getElem] at hB_ch ⊢
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hJ f f _ _).mpr (Or.inr ⟨rfl, hB_ch i hi⟩)
    cases tl with
    | nil =>
      simpa [blockChain] using hmap_ch
    | cons f' tl' =>
      have hne_tl : f' :: tl' ≠ [] := List.cons_ne_nil f' tl'
      have ⟨hff', htl_ch⟩ := List.isChain_cons_cons.mp hfs_ch
      have hne_map : B.map (fun w => (f, w)) ≠ [] := by simpa using hB
      rw [blockChain_cons]
      refine isChain_append_of_adj hne_map (blockChain_ne_nil hne_tl hB) hmap_ch (ih hne_tl htl_ch) ?_
      rw [blockChain_head hne_tl hB]
      have hlast : (B.map (fun w => (f, w))).getLast hne_map = (f, B.getLast hB) :=
        List.getLast_map hne_map
      rw [hlast]
      exact (hJ f f' _ _).mpr (Or.inl hff')

private lemma blockChain_edges_mem_or_cross {F W : Type} [Fintype F] [DecidableEq F] [DecidableEq W]
    {O : Finset (Sym2 W)}
    {fs : List F} {B : List W} (hfs : fs ≠ []) (hB : B ≠ [])
    (hfs_ch : fs.IsChain (· ≠ ·))
    (hB_O : ∀ e ∈ chainEdges B, e ∈ O) :
    (∀ e ∈ chainEdges (blockChain fs B), e ∈ fiberEdgesOf O ∨ isCrossEdge e = true) ∧
    (chainEdges (blockChain fs B)).countP (fun e => decide (e ∈ fiberEdgesOf O)) =
      fs.length * (B.length - 1) := by
  classical
  induction fs with
  | nil => exact absurd rfl hfs
  | cons f tl ih =>
    have hmap_edges : chainEdges (B.map (fun w => (f, w))) = (chainEdges B).map (liftFiberEdge f) :=
      chainEdges_map (fun w => (f, w)) B
    have hmap_all : ∀ e ∈ chainEdges (B.map (fun w => (f, w))), e ∈ fiberEdgesOf O := by
      intro e he
      rw [hmap_edges, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      exact mem_fiberEdgesOf_iff.mpr ⟨f, d, hB_O d hd, rfl⟩
    have hmap_cnt : (chainEdges (B.map (fun w => (f, w)))).countP (fun e => decide (e ∈ fiberEdgesOf O)) =
        B.length - 1 := by
      rw [List.countP_eq_length.mpr (fun e he => decide_eq_true (hmap_all e he)),
        chainEdges_length, List.length_map]
    cases tl with
    | nil =>
      simp only [blockChain, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_singleton, one_mul]
      exact ⟨fun e he => Or.inl (hmap_all e he), hmap_cnt⟩
    | cons f' tl' =>
      have hne_tl : f' :: tl' ≠ [] := List.cons_ne_nil f' tl'
      have ⟨hff', htl_ch⟩ := List.isChain_cons_cons.mp hfs_ch
      have hne_map : B.map (fun w => (f, w)) ≠ [] := by simpa using hB
      obtain ⟨ih_all, ih_cnt⟩ := ih hne_tl htl_ch
      have hedge : chainEdges (blockChain (f :: f' :: tl') B) =
          chainEdges (B.map (fun w => (f, w))) ++
          [s((f, B.getLast hB), (f', B.head hB))] ++
          chainEdges (blockChain (f' :: tl') B) := by
        rw [blockChain_cons, chainEdges_append _ _ hne_map (blockChain_ne_nil hne_tl hB),
          blockChain_head hne_tl hB]
        congr 2
        exact congrArg (fun p => [s(p, (f', B.head hB))]) (List.getLast_map hne_map)
      have hcross_bridge : isCrossEdge s((f, B.getLast hB), (f', B.head hB)) = true := by
        simp [isCrossEdge_pair, hff']
      have hnot_fib_bridge : s((f, B.getLast hB), (f', B.head hB)) ∉ fiberEdgesOf O := by
        intro hmem
        obtain ⟨g, d, _, hEq⟩ := mem_fiberEdgesOf_iff.mp hmem
        induction d using Sym2.ind with
        | _ x y =>
          simp only [liftFiberEdge, Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
            Prod.mk.injEq] at hEq
          rcases hEq with ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
          · exact hff' (h1.symm.trans h2)
          · exact hff' (h2.symm.trans h1)
      rw [hedge]
      constructor
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (he | rfl) | he
        · exact Or.inl (hmap_all e he)
        · exact Or.inr hcross_bridge
        · exact ih_all e he
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hmap_cnt, ih_cnt,
          decide_eq_false hnot_fib_bridge, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          List.length_cons]
        ring

private lemma chainEdges_mem_of_isChain {W : Type} {O : Finset (Sym2 W)} :
    ∀ (B : List W), B.IsChain (fun x y => s(x, y) ∈ O) → ∀ e ∈ chainEdges B, e ∈ O := by
  intro B
  induction B with
  | nil => intro _ _ he; cases he
  | cons u tl ih =>
    cases tl with
    | nil => intro _ _ he; cases he
    | cons v tl' =>
      intro hc e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact (List.isChain_cons_cons.mp hc).1
      · exact ih (List.isChain_cons_cons.mp hc).2 e he'

private lemma stitched_walk_of_blocks {F W : Type} [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {J : SimpleGraph (F × W)}
    (hJ : ∀ (f g : F) (x y : W), J.Adj (f, x) (g, y) ↔ (f ≠ g ∨ (f = g ∧ H.Adj x y)))
    (hm : 2 ≤ Fintype.card F) (O : Finset (Sym2 W))
    (hO_sub : ∀ e ∈ O, e ∈ H.edgeSet)
    (blocks : List (List W)) (hblocks_ne : blocks ≠ [])
    (hB_ne : ∀ B ∈ blocks, B ≠ [])
    (hB_ch : ∀ B ∈ blocks, B.IsChain (fun x y => s(x, y) ∈ O))
    (hnd : blocks.flatten.Nodup) (hmem : ∀ w : W, w ∈ blocks.flatten) :
    ∃ (a b : F × W) (P : J.Walk a b),
      P.IsHamiltonian ∧
      (∀ e ∈ P.edges, e ∈ fiberEdgesOf O ∨ isCrossEdge e = true) ∧
      P.edges.countP (fun e => decide (e ∈ fiberEdgesOf O)) =
        Fintype.card F * (blocks.map (fun B => B.length - 1)).sum ∧
      P.edges.countP (fun e => isCrossEdge e) =
        Fintype.card F * Fintype.card W - 1 -
          Fintype.card F * (blocks.map (fun B => B.length - 1)).sum := by
  classical
  set m := Fintype.card F with hm_def
  let eF : Fin m ≃ F := (Fintype.equivFin F).symm
  let fs : List F := (List.finRange m).map eF
  have hfs_len : fs.length = m := by simp [fs]
  have hfs_ne : fs ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hfs_len, List.length_nil] at this
    omega
  have hfs_mem : ∀ f : F, f ∈ fs := fun f => by
    simp only [fs, List.mem_map, List.mem_finRange, true_and]
    exact ⟨eF.symm f, eF.apply_symm_apply f⟩
  have hfs_ch : fs.IsChain (· ≠ ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [fs, List.getElem_map, List.getElem_finRange]
    intro heq
    have hfin := eF.injective heq
    have hval := congrArg Fin.val hfin
    simp at hval
  have hfs_hl : fs.getLast hfs_ne ≠ fs.head hfs_ne := by
    have h0 : fs.head hfs_ne = eF ⟨0, by omega⟩ := by
      rw [← List.getElem_zero (by rw [hfs_len]; omega)]
      simp [fs]
    have hlast : fs.getLast hfs_ne = eF ⟨m - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem]
      simp [fs, hfs_len]
    rw [h0, hlast]
    intro heq
    have := congrArg Fin.val (eF.injective heq)
    simp at this
    omega
  have hB_H : ∀ B ∈ blocks, B.IsChain H.Adj := by
    intro B hB
    have hc := hB_ch B hB
    rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    exact hO_sub _ (hc i hi)
  have hB_O : ∀ B ∈ blocks, ∀ e ∈ chainEdges B, e ∈ O := fun B hB =>
    chainEdges_mem_of_isChain B (hB_ch B hB)
  let fullL : List (F × W) := blocks.flatMap (blockChain fs)
  have hrec : ∀ (bs : List (List W)) (hbs : bs ≠ [])
      (hneB : ∀ B ∈ bs, B ≠ [])
      (_ : ∀ B ∈ bs, B.IsChain H.Adj)
      (_ : ∀ B ∈ bs, ∀ e ∈ chainEdges B, e ∈ O),
      ∃ (hne : bs.flatMap (blockChain fs) ≠ []),
        (bs.flatMap (blockChain fs)).head hne = (fs.head hfs_ne, (bs.head hbs).head (hneB _ (List.head_mem hbs))) ∧
        (bs.flatMap (blockChain fs)).getLast hne = (fs.getLast hfs_ne, (bs.getLast hbs).getLast (hneB _ (List.getLast_mem hbs))) ∧
        (bs.flatMap (blockChain fs)).IsChain J.Adj ∧
        (∀ e ∈ chainEdges (bs.flatMap (blockChain fs)), e ∈ fiberEdgesOf O ∨ isCrossEdge e = true) ∧
        (chainEdges (bs.flatMap (blockChain fs))).countP (fun e => decide (e ∈ fiberEdgesOf O)) =
          m * (bs.map (fun B => B.length - 1)).sum := by
    intro bs
    induction bs with
    | nil => intro h; exact absurd rfl h
    | cons B tl ih =>
      intro _ hneB hchB hOB
      have hB0_ne : B ≠ [] := hneB B List.mem_cons_self
      have hB0_ch : B.IsChain H.Adj := hchB B List.mem_cons_self
      have hB0_O : ∀ e ∈ chainEdges B, e ∈ O := hOB B List.mem_cons_self
      have hbc_ne := blockChain_ne_nil hfs_ne hB0_ne
      have hbc_ch := blockChain_isChain hJ hfs_ne hB0_ne hfs_ch hB0_ch
      obtain ⟨hbc_all, hbc_cnt⟩ := blockChain_edges_mem_or_cross hfs_ne hB0_ne hfs_ch hB0_O
      rw [hfs_len] at hbc_cnt
      cases tl with
      | nil =>
        have heq : [B].flatMap (blockChain fs) = blockChain fs B := by simp
        refine ⟨by simpa using hbc_ne, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [heq] using blockChain_head hfs_ne hB0_ne
        · simpa [heq] using blockChain_getLast hfs_ne hB0_ne
        · simpa [heq] using hbc_ch
        · simpa [heq] using hbc_all
        · simpa [heq] using hbc_cnt
      | cons B' tl' =>
        have htl_ne : B' :: tl' ≠ [] := List.cons_ne_nil B' tl'
        obtain ⟨htl_flat_ne, htl_head, htl_last, htl_ch, htl_all, htl_cnt⟩ :=
          ih htl_ne
            (fun C hC => hneB C (List.mem_cons_of_mem B hC))
            (fun C hC => hchB C (List.mem_cons_of_mem B hC))
            (fun C hC => hOB C (List.mem_cons_of_mem B hC))
        have hflat_ne : (B :: B' :: tl').flatMap (blockChain fs) ≠ [] := by
          rw [List.flatMap_cons]
          intro h
          exact hbc_ne (List.append_eq_nil_iff.mp h).1
        have hbridge_adj : J.Adj ((blockChain fs B).getLast hbc_ne)
            (((B' :: tl').flatMap (blockChain fs)).head htl_flat_ne) := by
          rw [blockChain_getLast hfs_ne hB0_ne, htl_head]
          exact (hJ _ _ _ _).mpr (Or.inl hfs_hl)
        have hbridge_cross : isCrossEdge s((blockChain fs B).getLast hbc_ne,
            ((B' :: tl').flatMap (blockChain fs)).head htl_flat_ne) = true := by
          rw [blockChain_getLast hfs_ne hB0_ne, htl_head]
          simp [isCrossEdge_pair, hfs_hl]
        have hbridge_not_fib : s((blockChain fs B).getLast hbc_ne,
            ((B' :: tl').flatMap (blockChain fs)).head htl_flat_ne) ∉ fiberEdgesOf O := by
          rw [blockChain_getLast hfs_ne hB0_ne, htl_head]
          intro hmem'
          obtain ⟨g, d, _, hEq⟩ := mem_fiberEdgesOf_iff.mp hmem'
          induction d using Sym2.ind with
          | _ x y =>
            simp only [liftFiberEdge, Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
              Prod.mk.injEq] at hEq
            rcases hEq with ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
            · exact hfs_hl (h1.symm.trans h2)
            · exact hfs_hl (h2.symm.trans h1)
        refine ⟨hflat_ne, ?_, ?_, ?_, ?_, ?_⟩
        · change (blockChain fs B ++ (B' :: tl').flatMap (blockChain fs)).head _ = _
          rw [List.head_append_of_ne_nil hbc_ne]
          exact blockChain_head hfs_ne hB0_ne
        · change (blockChain fs B ++ (B' :: tl').flatMap (blockChain fs)).getLast _ = _
          rw [List.getLast_append_of_ne_nil _ htl_flat_ne]
          exact htl_last
        · rw [List.flatMap_cons]
          exact isChain_append_of_adj hbc_ne htl_flat_ne hbc_ch htl_ch hbridge_adj
        · rw [List.flatMap_cons, chainEdges_append _ _ hbc_ne htl_flat_ne]
          intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (he | rfl) | he
          · exact hbc_all e he
          · exact Or.inr hbridge_cross
          · exact htl_all e he
        · rw [List.flatMap_cons, chainEdges_append _ _ hbc_ne htl_flat_ne]
          simp only [List.countP_append, List.countP_cons, List.countP_nil, hbc_cnt, htl_cnt,
            decide_eq_false hbridge_not_fib, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
            List.map_cons, List.sum_cons, mul_add]
  obtain ⟨hfull_ne, _, _, hfull_ch, hfull_all, hfull_cnt⟩ := hrec blocks hblocks_ne hB_ne hB_H hB_O
  have hfull_mem : ∀ p : F × W, p ∈ fullL := by
    rintro ⟨f, w⟩
    have hw := hmem w
    rw [List.mem_flatten] at hw
    obtain ⟨B, hB, hwB⟩ := hw
    simp only [fullL, List.mem_flatMap, blockChain, List.mem_map]
    exact ⟨B, hB, f, hfs_mem f, w, hwB, rfl⟩
  have hfull_len : fullL.length = m * Fintype.card W := by
    have hflat_len : blocks.flatten.length = Fintype.card W := by
      rw [← List.toFinset_card_of_nodup hnd]
      have hset : blocks.flatten.toFinset = Finset.univ := by
        ext w; simp [hmem w]
      rw [hset, Finset.card_univ]
    have hsum_mul : ∀ (bs : List (List W)),
        (bs.flatMap (blockChain fs)).length = m * bs.flatten.length := by
      intro bs
      induction bs with
      | nil => simp
      | cons B tl ih =>
        have hBlen : (blockChain fs B).length = m * B.length := by
          simp only [blockChain, List.length_flatMap, List.map_const', List.length_map,
            List.sum_replicate, smul_eq_mul, hfs_len]
        simp only [List.flatMap_cons, List.flatten_cons, List.length_append, hBlen, ih, mul_add]
    rw [show fullL.length = m * blocks.flatten.length from hsum_mul blocks, hflat_len]
  have hfull_nd : fullL.Nodup := by
    have hcard : fullL.toFinset.card = fullL.length := by
      have hset : fullL.toFinset = Finset.univ := by
        ext p; simp [hfull_mem p]
      rw [hset, Finset.card_univ, Fintype.card_prod, hfull_len]
    have hdedup_len : fullL.dedup.length = fullL.length := by
      have h1 := List.toFinset_card_of_nodup (List.nodup_dedup fullL)
      have h2 : fullL.dedup.toFinset = fullL.toFinset := by ext p; simp
      rw [h2] at h1
      omega
    have hdedup_eq : fullL.dedup = fullL :=
      (List.dedup_sublist fullL).eq_of_length hdedup_len
    rw [← hdedup_eq]
    exact List.nodup_dedup fullL
  let P := walkOfChain fullL hfull_ne hfull_ch
  have hP_ham : P.IsHamiltonian := walkOfChain_isHamiltonian fullL hfull_ne hfull_ch hfull_nd hfull_mem
  have hP_edges : P.edges = chainEdges fullL := walkOfChain_edges fullL hfull_ne hfull_ch
  have hdisj : ∀ e ∈ P.edges, ¬ (e ∈ fiberEdgesOf O ∧ isCrossEdge e = true) := by
    rintro e _ ⟨hfib, hcr⟩
    obtain ⟨f, d, _, rfl⟩ := mem_fiberEdgesOf_iff.mp hfib
    induction d using Sym2.ind with
    | _ x y => simp [liftFiberEdge, isCrossEdge_pair] at hcr
  have hsum_cnt : P.edges.countP (fun e => decide (e ∈ fiberEdgesOf O)) +
      P.edges.countP (fun e => isCrossEdge e) = P.edges.length := by
    have hgen : ∀ (L : List (Sym2 (F × W))),
        (∀ e ∈ L, e ∈ fiberEdgesOf O ∨ isCrossEdge e = true) →
        (∀ e ∈ L, ¬ (e ∈ fiberEdgesOf O ∧ isCrossEdge e = true)) →
        L.countP (fun e => decide (e ∈ fiberEdgesOf O)) + L.countP (fun e => isCrossEdge e) = L.length := by
      intro L
      induction L with
      | nil => intros; rfl
      | cons e tl ih =>
        intro ha hd
        have he_a := ha e List.mem_cons_self
        have he_d := hd e List.mem_cons_self
        have ihtl := ih (fun x hx => ha x (List.mem_cons_of_mem e hx))
          (fun x hx => hd x (List.mem_cons_of_mem e hx))
        simp only [List.countP_cons, List.length_cons]
        by_cases hf : e ∈ fiberEdgesOf O
        · have hnc : isCrossEdge e = false := by
            cases hc : isCrossEdge e
            · rfl
            · exact absurd ⟨hf, hc⟩ he_d
          simp only [decide_eq_true hf, ↓reduceIte, hnc, Bool.false_eq_true]
          omega
        · have hc : isCrossEdge e = true := he_a.resolve_left hf
          simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte, hc]
          omega
    exact hgen P.edges (by rw [hP_edges]; exact hfull_all) hdisj
  refine ⟨_, _, P, hP_ham, by rw [hP_edges]; exact hfull_all, by rw [hP_edges]; exact hfull_cnt, ?_⟩
  rw [hP_edges] at hsum_cnt ⊢
  rw [chainEdges_length, hfull_len, hfull_cnt] at hsum_cnt
  omega

end StitchedPath

section MainProof

private lemma of_finite_family {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V}
    {I : Type} [Fintype I] [Nonempty I] {k : ℕ} (hk : 0 < k)
    (a b : I → V) (P : ∀ i, J.Walk (a i) (b i))
    (hP : ∀ i, (P i).IsHamiltonian)
    (hfreq : ∀ e ∈ J.edgeSet, (Finset.univ.filter fun i : I => e ∈ (P i).edges).card = k) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a' b' : Fin r → V) (P' : ∀ i, J.Walk (a' i) (b' i)),
        (∀ i, (P' i).IsHamiltonian) ∧
        ∀ e ∈ J.edgeSet, (Finset.univ.filter fun i => e ∈ (P' i).edges).card = k' := by
  classical
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, k, Fintype.card_pos, hk, fun i => a (eI i), fun i => b (eI i),
    fun i => P (eI i), fun i => hP (eI i), fun e he => ?_⟩
  rw [← hfreq e he]
  refine Finset.card_bij (fun i _ => eI i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact eI.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨eI.symm j, ?_, eI.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htr : ∀ {x y : I}, x = y → e ∈ (P x).edges → e ∈ (P y).edges := by
      rintro x _ rfl h; exact h
    exact htr (eI.apply_symm_apply j).symm hj

private lemma of_weighted_families {V ι G : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [Fintype G] [Nonempty G] {J : SimpleGraph V}
    {k : ℕ} (hk : 0 < k)
    (w : ι → ℕ) (w₀ : ℕ) (hw₀ : 0 < w₀)
    (a b : ι → G → V) (P : ∀ j g, J.Walk (a j g) (b j g))
    (hP : ∀ j g, (P j g).IsHamiltonian)
    (a₀ b₀ : G → V) (P₀ : ∀ g, J.Walk (a₀ g) (b₀ g))
    (hP₀ : ∀ g, (P₀ g).IsHamiltonian)
    (hfreq : ∀ e ∈ J.edgeSet,
      (∑ j : ι, w j * (Finset.univ.filter fun g : G => e ∈ (P j g).edges).card) +
      w₀ * (Finset.univ.filter fun g : G => e ∈ (P₀ g).edges).card = k) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a' b' : Fin r → V) (P' : ∀ i, J.Walk (a' i) (b' i)),
        (∀ i, (P' i).IsHamiltonian) ∧
        ∀ e ∈ J.edgeSet, (Finset.univ.filter fun i => e ∈ (P' i).edges).card = k' := by
  classical
  let I := ((j : ι) × Fin (w j) × G) ⊕ (Fin w₀ × G)
  have : Nonempty I := ⟨Sum.inr (⟨0, hw₀⟩, Classical.arbitrary G)⟩
  let aI : I → V
    | Sum.inl ⟨j, _, g⟩ => a j g
    | Sum.inr ⟨_, g⟩ => a₀ g
  let bI : I → V
    | Sum.inl ⟨j, _, g⟩ => b j g
    | Sum.inr ⟨_, g⟩ => b₀ g
  let PI : ∀ i : I, J.Walk (aI i) (bI i)
    | Sum.inl ⟨j, _, g⟩ => P j g
    | Sum.inr ⟨_, g⟩ => P₀ g
  have hPI_ham : ∀ i : I, (PI i).IsHamiltonian := by
    rintro (⟨j, _, g⟩ | ⟨_, g⟩)
    · exact hP j g
    · exact hP₀ g
  refine of_finite_family hk aI bI PI hPI_ham fun e he => ?_
  rw [← hfreq e he]
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    have hconst : ∀ x : Fin (w j),
        (∑ g : G, if e ∈ (PI (Sum.inl ⟨j, x, g⟩)).edges then (1 : ℕ) else 0) =
        ∑ g : G, if e ∈ (P j g).edges then (1 : ℕ) else 0 := fun _ =>
      Finset.sum_congr rfl fun _ _ => by simp only [PI]
    rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · have hconst : ∀ x : Fin w₀,
        (∑ g : G, if e ∈ (PI (Sum.inr (x, g))).edges then (1 : ℕ) else 0) =
        ∑ g : G, if e ∈ (P₀ g).edges then (1 : ℕ) else 0 := fun _ =>
      Finset.sum_congr rfl fun _ _ => by simp only [PI]
    rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

private theorem solve_H1 : OMA.R_gillibert_fair_traversal_R1_H2_R1.H1 := by
  classical
  intro F W _ _ _ _ hW hm H hvt J hJ
  let _ : Fintype (H ≃g H) :=
    Fintype.ofInjective (fun φ : H ≃g H => φ.toEquiv) (fun _ _ h => RelIso.ext (Equiv.congr_fun h))
  let m := Fintype.card F
  let n := Fintype.card W
  have hn_pos : 0 < n := Fintype.card_pos
  have hG_pos : 0 < Fintype.card (SymG F H) := by
    have : Nonempty (SymG F H) := ⟨(1, fun _ => SimpleGraph.Iso.refl)⟩
    exact Fintype.card_pos
  let crossE : Finset (Sym2 (F × W)) :=
    Finset.univ.filter fun e : Sym2 (F × W) => isCrossEdge e = true
  have hcross_inv : ∀ γ : SymG F H, ∀ e : Sym2 (F × W), Sym2.map (actFun γ) e ∈ crossE ↔ e ∈ crossE := by
    intro γ e
    simp [crossE, isCrossEdge_map_actFun]
  have hcross_card : 2 * crossE.card = m * (m - 1) * n ^ 2 := twice_card_crossEdges
  have hcross_pos : 0 < crossE.card := by
    have h1 : 0 < m * (m - 1) * n ^ 2 := by
      have : 0 < m - 1 := by omega
      positivity
    omega
  -- Pick one representative cross edge c0
  obtain ⟨c0, hc0_mem⟩ := Finset.card_pos.mp hcross_pos
  have hcross_trans : ∀ e ∈ crossE, ∃ γ : SymG F H, Sym2.map (actFun γ) c0 = e := by
    intro e he
    induction c0 using Sym2.ind with
    | _ p₁ q₁ =>
      induction e using Sym2.ind with
      | _ p₂ q₂ =>
        simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and, isCrossEdge_pair,
          decide_eq_true_eq] at hc0_mem he
        exact exists_symG_cross hvt hc0_mem he
  -- Build pure cross-edge Hamiltonian path P0 via singleton blocks
  let singleBlocks : List (List W) := (Finset.univ : Finset W).toList.map (fun w => [w])
  have hsb_ne : singleBlocks ≠ [] := by
    intro h
    have h1 : (Finset.univ : Finset W).toList = [] := by simpa [singleBlocks] using h
    have h2 : (Finset.univ : Finset W).card = 0 := by
      rw [← Finset.length_toList, h1]; rfl
    rw [Finset.card_univ] at h2
    omega
  have hsb_B_ne : ∀ B ∈ singleBlocks, B ≠ [] := by
    intro B hB
    simp only [singleBlocks, List.mem_map] at hB
    obtain ⟨w, _, rfl⟩ := hB
    exact List.cons_ne_nil w []
  have hsb_ch : ∀ B ∈ singleBlocks, B.IsChain (fun x y : W => s(x, y) ∈ (∅ : Finset (Sym2 W))) := by
    intro B hB
    simp only [singleBlocks, List.mem_map] at hB
    obtain ⟨w, _, rfl⟩ := hB
    exact List.isChain_singleton w
  have hsb_flat : singleBlocks.flatten = (Finset.univ : Finset W).toList := by
    have : ∀ (L : List W), (L.map fun w => [w]).flatten = L := by
      intro L; induction L with
      | nil => rfl
      | cons w tl ih => simp [ih]
    exact this _
  have hsb_nd : singleBlocks.flatten.Nodup := by
    rw [hsb_flat]; exact Finset.nodup_toList _
  have hsb_mem : ∀ w : W, w ∈ singleBlocks.flatten := by
    intro w; rw [hsb_flat]; simp
  have hsb_sum : (singleBlocks.map fun B => B.length - 1).sum = 0 := by
    have : ∀ (L : List W), ((L.map fun w => [w]).map fun B => B.length - 1).sum = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons w tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_singleton, Nat.sub_self, zero_add, ih]
    exact this _
  obtain ⟨a₀, b₀, P₀, hP₀_ham, hP₀_all, hP₀_fib0, hP₀_cross⟩ :=
    stitched_walk_of_blocks hJ hm ∅ (fun _ h => absurd h (Finset.notMem_empty _))
      singleBlocks hsb_ne hsb_B_ne hsb_ch hsb_nd hsb_mem
  rw [hsb_sum, mul_zero] at hP₀_fib0
  rw [hsb_sum, mul_zero, Nat.sub_zero] at hP₀_cross
  let cov₀ := (Finset.univ.filter fun γ : SymG F H => c0 ∈ (P₀.map (actIso hJ γ).toHom).edges).card
  have hP₀_cov_cross : ∀ e ∈ crossE,
      (Finset.univ.filter fun γ : SymG F H => e ∈ (P₀.map (actIso hJ γ).toHom).edges).card = cov₀ := by
    intro e he
    exact (orbit_cov_eq_of_exists_symG hJ P₀ (hcross_trans e he)).symm
  have hP₀_dc : crossE.card * cov₀ = Fintype.card (SymG F H) * (m * n - 1) := by
    have h1 := double_count_symG hJ P₀ hP₀_ham crossE hcross_inv cov₀ hP₀_cov_cross
    have h2 : P₀.edges.countP (fun e => decide (e ∈ crossE)) = P₀.edges.countP (fun e => isCrossEdge e) := by
      congr 1; funext e; simp [crossE]
    rw [h2, hP₀_cross] at h1
    exact h1
  have hcov₀_pos : 0 < cov₀ := by
    have hmn : 1 ≤ m * n - 1 := by
      have : 2 ≤ m * n := by nlinarith
      omega
    have hpos : 0 < Fintype.card (SymG F H) * (m * n - 1) := Nat.mul_pos hG_pos (by omega)
    rw [← hP₀_dc] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  -- Case split: H has no edges vs H has at least one edge
  by_cases hH_empty : H.edgeFinset = ∅
  · -- Edgeless fiber: every edge of J is a cross edge
    have : Nonempty (SymG F H) := ⟨(1, fun _ => SimpleGraph.Iso.refl)⟩
    refine of_finite_family hcov₀_pos
      (fun γ : SymG F H => actFun γ a₀) (fun γ : SymG F H => actFun γ b₀)
      (fun γ : SymG F H => P₀.map (actIso hJ γ).toHom)
      (fun γ => Walk.IsHamiltonian.map (actIso hJ γ).toHom (actIso hJ γ).toEquiv.bijective hP₀_ham) ?_
    intro e he
    have he_cross : e ∈ crossE := by
      induction e using Sym2.ind with
      | _ p q =>
        have hadj : J.Adj p q := he
        rcases (hJ p.1 q.1 p.2 q.2).mp hadj with hne | ⟨_, hHadj⟩
        · simp [crossE, isCrossEdge_pair, hne]
        · have : s(p.2, q.2) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hHadj
          rw [hH_empty] at this
          exact absurd this (Finset.notMem_empty _)
    exact hP₀_cov_cross e he_cross
  · -- Nonempty fiber-edge case: decompose H.edgeFinset into Aut(H)-orbits
    have hH_ne : H.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH_empty
    have hn_ge2 : 2 ≤ n := by
      obtain ⟨e, he⟩ := hH_ne
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        have h2 : ({x, y} : Finset W).card ≤ (Finset.univ : Finset W).card :=
          Finset.card_le_univ _
        rw [Finset.card_pair hxy, Finset.card_univ] at h2
        exact h2
    let orbOf (d : Sym2 W) : Finset (Sym2 W) :=
      Finset.univ.image fun α : H ≃g H => Sym2.map α d
    let orbits : Finset (Finset (Sym2 W)) := H.edgeFinset.image orbOf
    have horb_self : ∀ d : Sym2 W, d ∈ orbOf d := fun d =>
      Finset.mem_image.mpr ⟨SimpleGraph.Iso.refl, Finset.mem_univ _, by simp⟩
    have horb_inv : ∀ d : Sym2 W, ∀ α : H ≃g H, ∀ e : Sym2 W,
        Sym2.map α e ∈ orbOf d ↔ e ∈ orbOf d := by
      intro d α e
      simp only [orbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨β, hβ⟩
        refine ⟨β.trans α.symm, ?_⟩
        change Sym2.map (α.symm ∘ β) d = e
        rw [← Sym2.map_map, hβ, Sym2.map_map]
        have : (α.symm : W → W) ∘ (α : W → W) = id := funext α.symm_apply_apply
        rw [this, Sym2.map_id, id_eq]
      · rintro ⟨β, rfl⟩
        refine ⟨β.trans α, ?_⟩
        change Sym2.map ((α : W → W) ∘ (β : W → W)) d = Sym2.map (α : W → W) (Sym2.map (β : W → W) d)
        rw [← Sym2.map_map]
    have horb_sub : ∀ O ∈ orbits, ∀ e ∈ O, e ∈ H.edgeFinset := by
      intro O hO e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr (α.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp hd))
    have horb_eq_of_mem : ∀ {O₁ O₂ : Finset (Sym2 W)}, O₁ ∈ orbits → O₂ ∈ orbits →
        ∀ {e : Sym2 W}, e ∈ O₁ → e ∈ O₂ → O₁ = O₂ := by
      intro O₁ O₂ hO₁ hO₂ e he₁ he₂
      obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hO₂
      obtain ⟨α₁, _, hα₁⟩ := Finset.mem_image.mp he₁
      obtain ⟨α₂, _, hα₂⟩ := Finset.mem_image.mp he₂
      ext x
      simp only [orbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨β, rfl⟩
        refine ⟨α₂.trans (α₁.symm.trans β), ?_⟩
        change Sym2.map ((β : W → W) ∘ (α₁.symm : W → W) ∘ (α₂ : W → W)) d₂ = Sym2.map β d₁
        rw [← Sym2.map_map, ← Sym2.map_map, hα₂, ← hα₁, Sym2.map_map, Sym2.map_map]
        have : ((β : W → W) ∘ (α₁.symm : W → W)) ∘ (α₁ : W → W) = (β : W → W) := by funext z; simp
        rw [this]
      · rintro ⟨β, rfl⟩
        refine ⟨α₁.trans (α₂.symm.trans β), ?_⟩
        change Sym2.map ((β : W → W) ∘ (α₂.symm : W → W) ∘ (α₁ : W → W)) d₁ = Sym2.map β d₂
        rw [← Sym2.map_map, ← Sym2.map_map, hα₁, ← hα₂, Sym2.map_map, Sym2.map_map]
        have : ((β : W → W) ∘ (α₂.symm : W → W)) ∘ (α₂ : W → W) = (β : W → W) := by funext z; simp
        rw [this]
    have horb_trans : ∀ O ∈ orbits, ∀ e₁ ∈ O, ∀ e₂ ∈ O, ∃ α : H ≃g H, Sym2.map α e₁ = e₂ := by
      intro O hO e₁ he₁ e₂ he₂
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨α₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨α₂, _, rfl⟩ := Finset.mem_image.mp he₂
      refine ⟨α₁.symm.trans α₂, ?_⟩
      change Sym2.map (α₂ ∘ α₁.symm) (Sym2.map α₁ d) = Sym2.map α₂ d
      rw [Sym2.map_map]
      have : ((α₂ : W → W) ∘ (α₁.symm : W → W)) ∘ (α₁ : W → W) = (α₂ : W → W) := by
        funext x; simp
      rw [this]
    have horb_nonempty : ∀ O ∈ orbits, O.Nonempty := by
      intro O hO
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hO
      exact ⟨d, horb_self d⟩
    -- For each orbit O ∈ orbits, construct subgraph H_O, degree d_O, forest, and path P_O
    let w₀ : W := Classical.arbitrary W
    let graphOf (O : Finset (Sym2 W)) (hO : O ∈ orbits) : SimpleGraph W := {
      Adj := fun x y => s(x, y) ∈ O
      symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun x hx => H.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp (horb_sub O hO _ hx))⟩
    }
    have hGO_edgeFinset : ∀ O (hO : O ∈ orbits), (graphOf O hO).edgeFinset = O := by
      intro O hO
      ext e
      induction e using Sym2.ind with
      | _ x y => simp [graphOf]
    have hGO_reg : ∀ O (hO : O ∈ orbits) (x : W), (graphOf O hO).degree x = (graphOf O hO).degree w₀ := by
      intro O hO x
      obtain ⟨d, _, hOeq⟩ := Finset.mem_image.mp hO
      obtain ⟨α, hα⟩ := hvt x w₀
      simp only [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => α y) ?_ ?_ ?_
      · intro y hy
        simp only [SimpleGraph.mem_neighborFinset, graphOf] at hy ⊢
        rw [← hα]
        change Sym2.map α s(x, y) ∈ O
        rw [← hOeq] at hy ⊢
        exact (horb_inv d α _).mpr hy
      · intro y₁ _ y₂ _ h
        exact α.injective h
      · intro z hz
        simp only [SimpleGraph.mem_neighborFinset, graphOf] at hz
        refine ⟨α.symm z, ?_, α.apply_symm_apply z⟩
        simp only [SimpleGraph.mem_neighborFinset, graphOf]
        have h1 : Sym2.map α s(x, α.symm z) = s(w₀, z) := by
          simp [Sym2.map_mk, hα]
        rw [← hOeq] at hz ⊢
        exact (horb_inv d α _).mp (h1.symm ▸ hz)
    have hGO_deg_pos : ∀ O (hO : O ∈ orbits), 0 < (graphOf O hO).degree w₀ := by
      intro O hO
      obtain ⟨e, he⟩ := horb_nonempty O hO
      induction e using Sym2.ind with
      | _ x y =>
        have hpos : 0 < (graphOf O hO).degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr he⟩
        rwa [hGO_reg O hO x] at hpos
    have hGO_hand : ∀ O (hO : O ∈ orbits), 2 * O.card = n * (graphOf O hO).degree w₀ := by
      intro O hO
      have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (graphOf O hO)
      rw [hGO_edgeFinset O hO] at h1
      have h2 : ∑ v : W, (graphOf O hO).degree v = n * (graphOf O hO).degree w₀ := by
        rw [Finset.sum_congr rfl (fun v _ => hGO_reg O hO v), Finset.sum_const, Finset.card_univ, smul_eq_mul]
      linarith
    have hsum_deg : ∑ O : orbits, (graphOf O.1 O.2).degree w₀ = H.degree w₀ := by
      have hdisj : (orbits : Set (Finset (Sym2 W))).PairwiseDisjoint
          (fun O => (H.neighborFinset w₀).filter fun y => s(w₀, y) ∈ O) := by
        intro O₁ hO₁ O₂ hO₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_filter] at hy₁ hy₂
        exact hne (horb_eq_of_mem hO₁ hO₂ hy₁.2 hy₂.2)
      have hunion : orbits.biUnion (fun O => (H.neighborFinset w₀).filter fun y => s(w₀, y) ∈ O) =
          H.neighborFinset w₀ := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, _, hy, _⟩; exact hy
        · intro hy
          refine ⟨orbOf s(w₀, y), Finset.mem_image.mpr ⟨s(w₀, y), SimpleGraph.mem_edgeFinset.mpr hy, rfl⟩,
            hy, horb_self _⟩
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_biUnion hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      rw [← hcard, ← Finset.sum_attach orbits]
      refine Finset.sum_congr rfl fun O _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, graphOf]
      exact ⟨fun hy => ⟨SimpleGraph.mem_edgeFinset.mp (horb_sub O.1 O.2 _ hy), hy⟩, And.right⟩
    have hH_deg_lt : H.degree w₀ < n := H.degree_lt_card_verts w₀
    -- For each orbit O : orbits, construct its Hamiltonian path P_O and coverage counts (a_O, b_O)
    have hOrbitData : ∀ O : orbits,
        ∃ (aP bP : F × W) (PO : J.Walk aP bP) (cO aO bO : ℕ),
          PO.IsHamiltonian ∧
          0 < aO ∧
          n ≤ 2 * cO ∧
          O.1.card * aO = Fintype.card (SymG F H) * cO ∧
          crossE.card * bO = Fintype.card (SymG F H) * (m * n - 1 - m * cO) ∧
          (∀ e ∈ fiberEdgesOf (F := F) O.1,
            (Finset.univ.filter fun γ : SymG F H => e ∈ (PO.map (actIso hJ γ).toHom).edges).card = aO) ∧
          (∀ e ∈ crossE,
            (Finset.univ.filter fun γ : SymG F H => e ∈ (PO.map (actIso hJ γ).toHom).edges).card = bO) ∧
          (∀ O' : orbits, O' ≠ O → ∀ e ∈ fiberEdgesOf (F := F) O'.1,
            (Finset.univ.filter fun γ : SymG F H => e ∈ (PO.map (actIso hJ γ).toHom).edges).card = 0) := by
      intro O
      obtain ⟨blocks, hbl_ne, hB_ne, hB_ch, hnd, hmem, hle⟩ :=
        exists_spanning_forest (graphOf O.1 O.2) ((graphOf O.1 O.2).degree w₀)
          (hGO_deg_pos O.1 O.2) (hGO_reg O.1 O.2)
      let cO := (blocks.map fun B => B.length - 1).sum
      obtain ⟨aP, bP, PO, hPO_ham, hPO_all, hPO_fib, hPO_cross⟩ :=
        stitched_walk_of_blocks hJ hm O.1 (fun e he => SimpleGraph.mem_edgeFinset.mp (horb_sub O.1 O.2 e he)) blocks hbl_ne hB_ne hB_ch hnd hmem
      have hO_inv_all : ∀ α : H ≃g H, ∀ d : Sym2 W, Sym2.map α d ∈ O.1 ↔ d ∈ O.1 := by
        obtain ⟨d₀, _, hOeq⟩ := Finset.mem_image.mp O.2
        rw [← hOeq]
        exact horb_inv d₀
      have hfib_inv : ∀ γ : SymG F H, ∀ e : Sym2 (F × W),
          Sym2.map (actFun γ) e ∈ fiberEdgesOf (F := F) O.1 ↔ e ∈ fiberEdgesOf (F := F) O.1 :=
        mem_fiberEdgesOf_actFun O.1 hO_inv_all
      obtain ⟨d₀, hd₀⟩ := horb_nonempty O.1 O.2
      have hf₀_ne : Nonempty F := Fintype.card_pos_iff.mp (by omega)
      let f₀ : F := Classical.arbitrary F
      let eO₀ : Sym2 (F × W) := liftFiberEdge f₀ d₀
      let aO := (Finset.univ.filter fun γ : SymG F H => eO₀ ∈ (PO.map (actIso hJ γ).toHom).edges).card
      let bO := (Finset.univ.filter fun γ : SymG F H => c0 ∈ (PO.map (actIso hJ γ).toHom).edges).card
      have haO_const : ∀ e ∈ fiberEdgesOf (F := F) O.1,
          (Finset.univ.filter fun γ : SymG F H => e ∈ (PO.map (actIso hJ γ).toHom).edges).card = aO := by
        intro e he
        obtain ⟨f, d, hd, rfl⟩ := mem_fiberEdgesOf_iff.mp he
        obtain ⟨α, hα⟩ := horb_trans O.1 O.2 d₀ hd₀ d hd
        exact (orbit_cov_eq_of_exists_symG hJ PO (exists_symG_fiber α hα)).symm
      have hbO_const : ∀ e ∈ crossE,
          (Finset.univ.filter fun γ : SymG F H => e ∈ (PO.map (actIso hJ γ).toHom).edges).card = bO := by
        intro e he
        exact (orbit_cov_eq_of_exists_symG hJ PO (hcross_trans e he)).symm
      have hdc_fib : O.1.card * aO = Fintype.card (SymG F H) * cO := by
        have h1 := double_count_symG hJ PO hPO_ham (fiberEdgesOf O.1) hfib_inv aO haO_const
        rw [fiberEdgesOf_card, hPO_fib] at h1
        have h2 : m * (O.1.card * aO) = m * (Fintype.card (SymG F H) * cO) := by
          dsimp only [m, cO] at h1 ⊢
          linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h2
      have hdc_cross : crossE.card * bO = Fintype.card (SymG F H) * (m * n - 1 - m * cO) := by
        have h1 := double_count_symG hJ PO hPO_ham crossE hcross_inv bO hbO_const
        have h2 : PO.edges.countP (fun e => decide (e ∈ crossE)) = PO.edges.countP (fun e => isCrossEdge e) := by
          congr 1; funext e; simp [crossE]
        rw [h2, hPO_cross] at h1
        exact h1
      have haO_pos : 0 < aO := by
        have hcO_pos : 0 < cO := by dsimp only [cO]; omega
        have hpos : 0 < Fintype.card (SymG F H) * cO := Nat.mul_pos hG_pos hcO_pos
        rw [← hdc_fib] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hzero_other : ∀ O' : orbits, O' ≠ O → ∀ e ∈ fiberEdgesOf (F := F) O'.1,
          (Finset.univ.filter fun γ : SymG F H => e ∈ (PO.map (actIso hJ γ).toHom).edges).card = 0 := by
        intro O' hne e he
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro γ _ he_mem
        rw [Walk.edges_map, List.mem_map] at he_mem
        obtain ⟨e', he'_mem, he'_eq⟩ := he_mem
        have he'_all := hPO_all e' he'_mem
        rcases he'_all with he'_fib | he'_cross
        · have he_in_O : e ∈ fiberEdgesOf (F := F) O.1 := by
            rw [← he'_eq]
            exact (hfib_inv γ e').mpr he'_fib
          obtain ⟨f₁, d₁, hd₁, hEq₁⟩ := mem_fiberEdgesOf_iff.mp he_in_O
          obtain ⟨f₂, d₂, hd₂, hEq₂⟩ := mem_fiberEdgesOf_iff.mp he
          have hd_eq : d₁ = d₂ := by
            have h12 := hEq₁.trans hEq₂.symm
            induction d₁ using Sym2.ind with
            | _ x₁ y₁ =>
              induction d₂ using Sym2.ind with
              | _ x₂ y₂ =>
                simp only [liftFiberEdge, Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
                  Prod.mk.injEq] at h12 ⊢
                rcases h12 with ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ | ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
                · exact Or.inl ⟨hx, hy⟩
                · exact Or.inr ⟨hx, hy⟩
          subst hd_eq
          exact hne (Subtype.ext (horb_eq_of_mem O'.2 O.2 hd₂ hd₁))
        · have he_cross : isCrossEdge e = true := by
            rw [← he'_eq]
            change isCrossEdge (Sym2.map (actFun γ) e') = true
            rw [isCrossEdge_map_actFun]
            exact he'_cross
          obtain ⟨f₂, d₂, _, rfl⟩ := mem_fiberEdgesOf_iff.mp he
          induction d₂ using Sym2.ind with
          | _ x y => simp [liftFiberEdge, isCrossEdge_pair] at he_cross
      exact ⟨aP, bP, PO, cO, aO, bO, hPO_ham, haO_pos, hle, hdc_fib, hdc_cross,
        haO_const, hbO_const, hzero_other⟩
    choose aP bP PO cO aO bO hPO_ham haO_pos hcO_ge hdc_fib hdc_cross haO_const hbO_const hzero_other
      using hOrbitData
    -- Combine orbit families and P0 with pure positive natural weights
    let A : ℕ := ∏ O : orbits, aO O
    let B (O : orbits) : ℕ := ∏ O' ∈ (Finset.univ : Finset orbits).erase O, aO O'
    have hA_pos : 0 < A := Finset.prod_pos (fun O _ => haO_pos O)
    have hB_pos : ∀ O : orbits, 0 < B O := fun O => Finset.prod_pos (fun O' _ => haO_pos O')
    have hBA : ∀ O : orbits, B O * aO O = A := fun O =>
      Finset.prod_erase_mul Finset.univ aO (Finset.mem_univ O)
    let S : ℕ := ∑ O : orbits, B O * bO O
    have hS_lt_A : S < A := by
      have hterm : ∀ O : orbits, (m - 1) * n * (B O * bO O) < (graphOf O.1 O.2).degree w₀ * A := by
        intro O
        have hstep1 : m * (m - 1) * n ^ 2 * (B O * bO O) =
            2 * Fintype.card (SymG F H) * B O * (m * n - 1 - m * cO O) := by
          have h1 := hdc_cross O
          have h2 : 2 * crossE.card * bO O = 2 * (Fintype.card (SymG F H) * (m * n - 1 - m * cO O)) := by
            rw [mul_assoc, h1]
          rw [hcross_card] at h2
          calc m * (m - 1) * n ^ 2 * (B O * bO O)
              = B O * (m * (m - 1) * n ^ 2 * bO O) := by ring
            _ = B O * (2 * (Fintype.card (SymG F H) * (m * n - 1 - m * cO O))) := by rw [h2]
            _ = 2 * Fintype.card (SymG F H) * B O * (m * n - 1 - m * cO O) := by ring
        have hlt_c : m * n - 1 - m * cO O < m * cO O := by
          have h1 : m * n ≤ 2 * (m * cO O) := by
            have := Nat.mul_le_mul_left m (hcO_ge O)
            linarith
          have h2 : 1 ≤ m * n := by nlinarith
          omega
        have hpos_coef : 0 < 2 * Fintype.card (SymG F H) * B O := by
          have := hB_pos O
          positivity
        have hstrict : m * (m - 1) * n ^ 2 * (B O * bO O) <
            2 * Fintype.card (SymG F H) * B O * (m * cO O) := by
          rw [hstep1]
          exact Nat.mul_lt_mul_of_pos_left hlt_c hpos_coef
        have hrhs : 2 * Fintype.card (SymG F H) * B O * (m * cO O) =
            m * n * ((graphOf O.1 O.2).degree w₀ * A) := by
          have h1 := hdc_fib O
          have h2 := hGO_hand O.1 O.2
          have h3 := hBA O
          calc 2 * Fintype.card (SymG F H) * B O * (m * cO O)
              = m * B O * (2 * (Fintype.card (SymG F H) * cO O)) := by ring
            _ = m * B O * (2 * (O.1.card * aO O)) := by rw [← h1]
            _ = m * B O * ((2 * O.1.card) * aO O) := by ring
            _ = m * B O * ((n * (graphOf O.1 O.2).degree w₀) * aO O) := by rw [h2]
            _ = m * n * ((graphOf O.1 O.2).degree w₀ * (B O * aO O)) := by ring
            _ = m * n * ((graphOf O.1 O.2).degree w₀ * A) := by rw [h3]
        rw [hrhs] at hstrict
        have hstrict' : m * n * ((m - 1) * n * (B O * bO O)) <
            m * n * ((graphOf O.1 O.2).degree w₀ * A) := by
          have : m * n * ((m - 1) * n * (B O * bO O)) = m * (m - 1) * n ^ 2 * (B O * bO O) := by ring
          rwa [this]
        exact Nat.lt_of_mul_lt_mul_left hstrict'
      have horb_univ_ne : (Finset.univ : Finset orbits).Nonempty := by
        obtain ⟨d, hd⟩ := hH_ne
        exact ⟨⟨orbOf d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩, Finset.mem_univ _⟩
      have hsum_lt : ∑ O : orbits, (m - 1) * n * (B O * bO O) <
          ∑ O : orbits, (graphOf O.1 O.2).degree w₀ * A :=
        Finset.sum_lt_sum_of_nonempty horb_univ_ne (fun O _ => hterm O)
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_deg] at hsum_lt
      have hdeg_le : H.degree w₀ * A ≤ (m - 1) * n * A := by
        apply Nat.mul_le_mul_right
        have : 1 ≤ m - 1 := by omega
        have : n ≤ (m - 1) * n := by nlinarith
        omega
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hsum_lt hdeg_le)
    let wOrb (O : orbits) : ℕ := cov₀ * B O
    let wCross : ℕ := A - S
    have hwCross_pos : 0 < wCross := by dsimp only [wCross]; omega
    have : Nonempty (SymG F H) := ⟨(1, fun _ => SimpleGraph.Iso.refl)⟩
    have hk_pos : 0 < cov₀ * A := Nat.mul_pos hcov₀_pos hA_pos
    refine of_weighted_families hk_pos wOrb wCross hwCross_pos
      (fun O γ => (actIso hJ γ).toHom (aP O)) (fun O γ => (actIso hJ γ).toHom (bP O))
      (fun O γ => (PO O).map (actIso hJ γ).toHom)
      (fun O γ => Walk.IsHamiltonian.map (actIso hJ γ).toHom (actIso hJ γ).toEquiv.bijective (hPO_ham O))
      (fun γ => (actIso hJ γ).toHom a₀) (fun γ => (actIso hJ γ).toHom b₀)
      (fun γ => P₀.map (actIso hJ γ).toHom)
      (fun γ => Walk.IsHamiltonian.map (actIso hJ γ).toHom (actIso hJ γ).toEquiv.bijective hP₀_ham) ?_
    intro e
    induction e using Sym2.ind with
    | _ p q =>
      intro he
      have hadj : J.Adj p q := he
      rcases (hJ p.1 q.1 p.2 q.2).mp hadj with hne | ⟨hfeq, hHadj⟩
      · -- Cross edge
        have he_cross : s(p, q) ∈ crossE := by simp [crossE, isCrossEdge_pair, hne]
        rw [hP₀_cov_cross _ he_cross]
        have hsum_b : ∑ O : orbits, wOrb O *
            (Finset.univ.filter fun γ : SymG F H => s(p, q) ∈ ((PO O).map (actIso hJ γ).toHom).edges).card =
            cov₀ * S := by
          calc ∑ O : orbits, wOrb O *
                (Finset.univ.filter fun γ : SymG F H => s(p, q) ∈ ((PO O).map (actIso hJ γ).toHom).edges).card
              = ∑ O : orbits, (cov₀ * B O) * bO O :=
                  Finset.sum_congr rfl fun O _ => by rw [hbO_const O _ he_cross]
            _ = ∑ O : orbits, cov₀ * (B O * bO O) := Finset.sum_congr rfl fun O _ => by ring
            _ = cov₀ * S := (Finset.mul_sum Finset.univ (fun O => B O * bO O) cov₀).symm
        rw [hsum_b]
        have hle : S ≤ A := le_of_lt hS_lt_A
        calc cov₀ * S + (A - S) * cov₀ = cov₀ * (S + (A - S)) := by ring
          _ = cov₀ * A := by rw [Nat.add_sub_of_le hle]
      · -- Fiber edge in unique orbit O₀ = orbOf s(p.2, q.2)
        rcases p with ⟨f, x⟩
        rcases q with ⟨g, y⟩
        dsimp only at hfeq hHadj
        subst hfeq
        let O₀ : orbits := ⟨orbOf s(x, y), Finset.mem_image.mpr ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hHadj, rfl⟩⟩
        have he_in_O₀ : s((f, x), (f, y)) ∈ fiberEdgesOf (F := F) O₀.1 :=
          mem_fiberEdgesOf_iff.mpr ⟨f, s(x, y), horb_self _, rfl⟩
        have hP₀_zero : (Finset.univ.filter fun γ : SymG F H =>
            s((f, x), (f, y)) ∈ (P₀.map (actIso hJ γ).toHom).edges).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro γ _ hmem'
          rw [Walk.edges_map, List.mem_map] at hmem'
          obtain ⟨d, hd, hdeq⟩ := hmem'
          have hall := hP₀_all d hd
          rcases hall with hfib | hcr
          · simp [fiberEdgesOf] at hfib
          · have : isCrossEdge s((f, x), (f, y)) = true := by
              rw [← hdeq]
              change isCrossEdge (Sym2.map (actFun γ) d) = true
              rw [isCrossEdge_map_actFun]
              exact hcr
            simp [isCrossEdge_pair] at this
        rw [hP₀_zero, mul_zero, add_zero]
        rw [Finset.sum_eq_single O₀]
        · rw [haO_const O₀ _ he_in_O₀]
          change cov₀ * B O₀ * aO O₀ = cov₀ * A
          rw [mul_assoc, hBA O₀]
        · intro O _ hneO
          rw [hzero_other O O₀ hneO.symm _ he_in_O₀, mul_zero]
        · intro h; exact absurd (Finset.mem_univ O₀) h

end MainProof

end GillibertJoinH1

theorem OMA.solution : OMA.R_gillibert_fair_traversal_R1_H2_R1.H1 :=
  GillibertJoinH1.solve_H1
