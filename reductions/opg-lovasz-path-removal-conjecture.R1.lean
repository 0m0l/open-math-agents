import OMAStatements.S_opg_lovasz_path_removal_conjecture

-- Reduction opg-lovasz-path-removal-conjecture.R1 of opg-lovasz-path-removal-conjecture
-- Credit: @LAPRAI

/-!
Lovasz Path Removal Conjecture: Shortest-Walk Induced Paths, Sharp `k = 0` Theorem (`f 0 = 2`),
Concrete `Fin n` Isomorphism Transport, and Low vs High Connectivity Split

Credit: @LAPRAI

This reduction establishes unconditional vertex-connectivity and induced-path results in
`OMA.S_opg_lovasz_path_removal_conjecture`, proves the `k = 0` case outright with the sharp
threshold `f 0 = 2`, canonicalizes arbitrary finite vertex types `V` to `Fin n`, and splits
`1 ≤ k` along the proved vs open frontier:

1. **Connectivity monotonicity, `1`-connectivity characterization, and shortest-walk induced
   paths (`isKConnected_mono`, `isKConnected_one_iff`, `exists_isInducedPath_of_connected`)**:
   every minimum-length walk between two vertices in a connected graph is an induced path.
2. **Complete unconditional proof for `k = 0` with sharp threshold `f 0 = 2`
   (`lovasz_zero_fin`)**:
   in any `2`-connected graph `G` on `Fin n` (`3 ≤ n`) and any `x ≠ y`, the endpoint `x` of an
   induced `x`-`y` path `p` has a unique neighbor `w` in `p.support`; if `p.support` covered all
   vertices, deleting `{w}` (`card = 1 < 2`) would isolate `x` from a third vertex `z`,
   contradicting `IsKConnected G 2`.
3. **Graph-isomorphism transport to `Fin n` and 2-way connectivity split (`1 ≤ k`)**:
   - `H1`: proved low-connectivity cases (`1 ≤ k ≤ 2` — Tutte / Thomassen and Chen-Yu 2002).
   - `H2`: open high-connectivity Lovasz Path Removal Conjecture (`3 ≤ k`).
-/

namespace OMA.R_opg_lovasz_path_removal_conjecture_R1

open OMA.S_opg_lovasz_path_removal_conjecture
open scoped Classical

private lemma isKConnected_mono {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : IsKConnected G k₂) : IsKConnected G k₁ :=
  ⟨lt_of_le_of_lt hle h.1, fun S hS => h.2 S (lt_of_lt_of_le hS hle)⟩

private lemma isKConnected_one_iff {V : Type} (G : SimpleGraph V) :
    IsKConnected G 1 ↔ 1 < Nat.card V ∧ G.Connected := by
  let isoUniv : SimpleGraph.Iso (G.induce (∅ : Set V)ᶜ) G := {
    toEquiv := {
      toFun := fun u => u.1
      invFun := fun v => ⟨v, by simp⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun _ => rfl
    }
    map_rel_iff' := by
      intro _ _
      rfl
  }
  constructor
  · rintro ⟨hcard, hdel⟩
    refine ⟨hcard, ?_⟩
    have h0 : (∅ : Finset V).card < 1 := by simp
    have hconn := hdel ∅ h0
    rw [Finset.coe_empty] at hconn
    exact isoUniv.connected_iff.mp hconn
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun S hS => ?_⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    rw [Finset.coe_empty]
    exact isoUniv.connected_iff.mpr hconn

private lemma exists_walk_le_of_mem_support {V : Type} {G : SimpleGraph V} :
    ∀ {a b : V} (r : G.Walk a b) {z : V}, z ∈ r.support →
      ∃ q : G.Walk z b, q.length ≤ r.length
  | _, _, .nil, z, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨.nil, le_refl 0⟩
  | a, b, .cons h r', z, hz => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨.cons h r', le_refl _⟩
    · obtain ⟨q, hq⟩ := exists_walk_le_of_mem_support r' hz'
      refine ⟨q, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      omega

private lemma isInducedPath_of_min_length {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y),
      (∀ q : G.Walk x y, p.length ≤ q.length) → IsInducedPath p
  | x, _, .nil, _ => by
    refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
    intro u hu v hv huv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu hv
    rw [hu, hv] at huv
    exact absurd huv (G.loopless.irrefl x)
  | x, y, @SimpleGraph.Walk.cons _ _ _ w _ hadj p', hmin => by
    have hmin' : ∀ q' : G.Walk w y, p'.length ≤ q'.length := by
      intro q'
      have h := hmin (.cons hadj q')
      simp only [SimpleGraph.Walk.length_cons] at h
      omega
    have hp' : IsInducedPath p' := isInducedPath_of_min_length p' hmin'
    have hx_not_mem : x ∉ p'.support := by
      intro hx_mem
      obtain ⟨q, hq⟩ := exists_walk_le_of_mem_support p' hx_mem
      have h := hmin q
      rw [SimpleGraph.Walk.length_cons] at h
      omega
    refine ⟨SimpleGraph.Walk.IsPath.cons hp'.1 hx_not_mem, ?_⟩
    intro u hu v hv huv
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu hv
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
    have hfirst_step : ∀ {z : V}, z ∈ p'.support → G.Adj x z → s(x, z) = s(x, w) := by
      intro z hz hxz
      cases p' with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rw [hz]
      | cons h₂ p'' =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz''
        · rfl
        · exfalso
          obtain ⟨q'', hq''⟩ := exists_walk_le_of_mem_support p'' hz''
          have hshort := hmin (.cons hxz q'')
          simp only [SimpleGraph.Walk.length_cons] at hshort
          omega
    rcases hu with rfl | hu'
    · rcases hv with rfl | hv'
      · exact absurd huv (G.loopless.irrefl _)
      · exact Or.inl (hfirst_step hv' huv)
    · rcases hv with rfl | hv'
      · refine Or.inl ?_
        rw [Sym2.eq_swap]
        exact hfirst_step hu' huv.symm
      · exact Or.inr (hp'.2 u hu' v hv' huv)

private lemma exists_isInducedPath_of_connected {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) (x y : V) : ∃ p : G.Walk x y, IsInducedPath p := by
  have hex : ∃ n : ℕ, ∃ p : G.Walk x y, p.length = n := by
    obtain ⟨p₀⟩ := hconn.preconnected x y
    exact ⟨p₀.length, p₀, rfl⟩
  obtain ⟨p, hp_len⟩ := Nat.find_spec hex
  refine ⟨p, isInducedPath_of_min_length p fun q => ?_⟩
  rw [hp_len]
  exact Nat.find_min' hex ⟨q, rfl⟩

private lemma endpoints_mem_support_of_mem_edges {V : Type} {G : SimpleGraph V} :
    ∀ {a b : V} (r : G.Walk a b) {u v : V},
      s(u, v) ∈ r.edges → u ∈ r.support ∧ v ∈ r.support
  | _, _, .nil, _, _, h => by simp at h
  | a, _, .cons hadj r', u, v, h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases h with heq | h'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr r'.start_mem_support⟩
      · exact ⟨Or.inr r'.start_mem_support, Or.inl rfl⟩
    · obtain ⟨hu, hv⟩ := endpoints_mem_support_of_mem_edges r' h'
      exact ⟨Or.inr hu, Or.inr hv⟩

private lemma exists_adj_of_walk_ne {U : Type} {H : SimpleGraph U} :
    ∀ {a b : U}, H.Walk a b → a ≠ b → ∃ c : U, H.Adj a c
  | _, _, .nil, hne => absurd rfl hne
  | _, _, .cons h _, _ => ⟨_, h⟩

private lemma lovasz_zero_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKConnected G 2) {x y : Fin n} (hxy : x ≠ y) :
    ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) 0 := by
  have hG1 : IsKConnected G 1 := isKConnected_mono (by decide : 1 ≤ 2) hG
  have hconn : G.Connected := ((isKConnected_one_iff G).mp hG1).2
  obtain ⟨p, hp⟩ := exists_isInducedPath_of_connected hconn x y
  refine ⟨p, hp, ?_, fun S hS => by omega⟩
  have hex_out : ∃ z : Fin n, z ∉ p.support := by
    by_contra hall_not
    have hall : ∀ z : Fin n, z ∈ p.support := by
      intro z
      by_contra hz
      exact hall_not ⟨z, hz⟩
    cases p with
    | nil => exact hxy rfl
    | cons hadj p' =>
      rename_i w
      have hxw : x ≠ w := G.ne_of_adj hadj
      have hp_path : (SimpleGraph.Walk.cons hadj p').IsPath := hp.1
      have hx_not_p' : x ∉ p'.support := by
        have hnodup := hp_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      have huniq_nbr : ∀ v : Fin n, G.Adj x v → v = w := by
        intro v hxv
        have hedge := hp.2 x (SimpleGraph.Walk.start_mem_support _) v (hall v) hxv
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge
        rcases hedge with heq | hmem_edges
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rfl
          · exact absurd hxv (G.loopless.irrefl v)
        · exfalso
          exact hx_not_p' (endpoints_mem_support_of_mem_edges p' hmem_edges).1
      have hn3 : 3 ≤ n := by
        have h2 := hG.1
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
        omega
      have hcard_pair : ({x, w} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have hle2 : ({x, w} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hnot_sub : ¬ (Finset.univ : Finset (Fin n)) ⊆ ({x, w} : Finset (Fin n)) := by
        intro hsub
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨z, -, hz_not⟩ := Finset.not_subset.mp hnot_sub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_not
      have hzx : z ≠ x := fun h => hz_not (Or.inl h)
      have hzw : z ≠ w := fun h => hz_not (Or.inr h)
      have hdel_w := hG.2 ({w} : Finset (Fin n)) (by simp)
      let C : Set (Fin n) := (↑({w} : Finset (Fin n)) : Set (Fin n))ᶜ
      let x_sub : C := ⟨x, by simp [C, hxw]⟩
      let z_sub : C := ⟨z, by simp [C, hzw]⟩
      obtain ⟨q⟩ := hdel_w.preconnected x_sub z_sub
      have hxz_sub : x_sub ≠ z_sub := fun h => hzx (congrArg Subtype.val h).symm
      obtain ⟨u_sub, hstep⟩ := exists_adj_of_walk_ne q hxz_sub
      have hxu : G.Adj x u_sub.1 := hstep
      have hu_eq_w : u_sub.1 = w := huniq_nbr u_sub.1 hxu
      have hu_ne_w : u_sub.1 ≠ w := by
        have hmem := u_sub.2
        simpa using hmem
      exact hu_ne_w hu_eq_w
  obtain ⟨z, hz⟩ := hex_out
  have hne_sub : Nonempty {v : Fin n // v ∉ p.support} := ⟨⟨z, hz⟩⟩
  exact @Nat.card_pos {v : Fin n // v ∉ p.support} hne_sub _

private lemma isKConnected_imp_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : SimpleGraph.Iso G₁ G₂) {k : ℕ} (h : IsKConnected G₁ k) : IsKConnected G₂ k := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv]
    exact h.1
  · intro S₂ hS₂
    let S₁ : Finset V₁ := S₂.map e.symm.toEquiv.toEmbedding
    have hS₁ : S₁.card < k := by
      simpa only [S₁, Finset.card_map] using hS₂
    have hmem_iff : ∀ u : V₁, u ∈ (↑S₁ : Set V₁)ᶜ ↔ e u ∈ (↑S₂ : Set V₂)ᶜ := by
      intro u
      simp only [S₁, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hnot hw
        exact hnot ⟨e u, hw, e.symm_apply_apply u⟩
      · rintro hnot ⟨w, hw, hwu⟩
        apply hnot
        have hew : e u = w := by
          rw [← hwu]
          exact e.apply_symm_apply w
        rwa [hew]
    let isoSub : SimpleGraph.Iso (G₁.induce (↑S₁ : Set V₁)ᶜ) (G₂.induce (↑S₂ : Set V₂)ᶜ) := {
      toEquiv := {
        toFun := fun u => ⟨e u.1, (hmem_iff u.1).mp u.2⟩
        invFun := fun w => ⟨e.symm w.1, by
          rw [hmem_iff, e.apply_symm_apply]
          exact w.2⟩
        left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      }
      map_rel_iff' := by
        intro u v
        exact e.map_adj_iff
    }
    exact isoSub.connected_iff.mp (h.2 S₁ hS₁)

private lemma lovasz_transport_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : SimpleGraph.Iso G₁ G₂) {k : ℕ} {x y : V₁}
    {p₂ : G₂.Walk (e x) (e y)} (hp₂ : IsInducedPath p₂)
    (hk₂ : IsKConnected (G₂.induce {w : V₂ | w ∉ p₂.support}) k) :
    ∃ p₁ : G₁.Walk x y, IsInducedPath p₁ ∧
      IsKConnected (G₁.induce {u : V₁ | u ∉ p₁.support}) k := by
  let q₁ : G₁.Walk (e.symm (e x)) (e.symm (e y)) := p₂.map e.symm.toHom
  let p₁ : G₁.Walk x y := q₁.copy (e.symm_apply_apply x) (e.symm_apply_apply y)
  have hsupp : p₁.support = p₂.support.map (⇑e.symm) := by
    dsimp [p₁, q₁]
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
    rfl
  have hedges : p₁.edges = p₂.edges.map (Sym2.map (⇑e.symm)) := by
    dsimp [p₁, q₁]
    rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map]
    rfl
  have hmem_supp : ∀ u : V₁, u ∈ p₁.support ↔ e u ∈ p₂.support := by
    intro u
    rw [hsupp, List.mem_map]
    constructor
    · rintro ⟨w, hw, hwu⟩
      have hew : e u = w := by rw [← hwu, e.apply_symm_apply]
      rwa [hew]
    · intro heu
      exact ⟨e u, heu, e.symm_apply_apply u⟩
  have hp₁_ind : IsInducedPath p₁ := by
    refine ⟨?_, ?_⟩
    · dsimp [p₁, q₁]
      rw [SimpleGraph.Walk.isPath_copy]
      exact hp₂.1.map e.symm.injective
    · intro u hu v hv huv
      have he_adj : G₂.Adj (e u) (e v) := e.map_adj_iff.mpr huv
      have hedge₂ := hp₂.2 (e u) ((hmem_supp u).mp hu) (e v) ((hmem_supp v).mp hv) he_adj
      rw [hedges, List.mem_map]
      refine ⟨s(e u, e v), hedge₂, ?_⟩
      simp
  let isoRem : SimpleGraph.Iso
      (G₂.induce {w : V₂ | w ∉ p₂.support})
      (G₁.induce {u : V₁ | u ∉ p₁.support}) := {
    toEquiv := {
      toFun := fun w => ⟨e.symm w.1, by
        change ¬ (e.symm w.1 ∈ p₁.support)
        rw [hmem_supp, e.apply_symm_apply]
        exact w.2⟩
      invFun := fun u => ⟨e u.1, by
        change ¬ (e u.1 ∈ p₂.support)
        rw [← hmem_supp]
        exact u.2⟩
      left_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      right_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
    }
    map_rel_iff' := by
      intro w₁ w₂
      exact e.symm.map_adj_iff
  }
  exact ⟨p₁, hp₁_ind, isKConnected_imp_iso isoRem hk₂⟩

/-- Lovasz's path removal theorem for low connectivity (`1 ≤ k ≤ 2`, proved by Tutte / Thomassen
for `k = 1` and Chen-Yu 2002 for `k = 2`), on concrete finite vertex sets `Fin n`. -/
def H1 : Prop :=
  ∃ f₁ : ℕ → ℕ, ∀ (k : ℕ), 1 ≤ k → k ≤ 2 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsKConnected G (f₁ k) → ∀ x y : Fin n, x ≠ y →
        ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) k

/-- Lovasz's path removal conjecture for high connectivity (`3 ≤ k`), on concrete finite vertex
sets `Fin n`. -/
def H2 : Prop :=
  ∃ f₂ : ℕ → ℕ, ∀ (k : ℕ), 3 ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsKConnected G (f₂ k) → ∀ x y : Fin n, x ≠ y →
        ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) k

theorem main : H1 → H2 → type_of% @OMA.S_opg_lovasz_path_removal_conjecture.main := by
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  refine ⟨fun k => if k = 0 then 2 else if k ≤ 2 then f₁ k else f₂ k, ?_⟩
  intro k V _ G hG x y hxy
  let n : ℕ := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.map (⇑eV) G
  let iso : SimpleGraph.Iso G G' := SimpleGraph.Iso.map eV G
  have hG' : IsKConnected G' (if k = 0 then 2 else if k ≤ 2 then f₁ k else f₂ k) :=
    isKConnected_imp_iso iso hG
  have hxy' : iso x ≠ iso y := iso.injective.ne hxy
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte] at hG'
    obtain ⟨p', hp'_ind, hp'_conn⟩ := lovasz_zero_fin hG' hxy'
    exact lovasz_transport_iso iso hp'_ind hp'_conn
  · by_cases hk2 : k ≤ 2
    · simp only [hk0, hk2, ↓reduceIte] at hG'
      obtain ⟨p', hp'_ind, hp'_conn⟩ := hf₁ k (by omega) hk2 n G' hG' (iso x) (iso y) hxy'
      exact lovasz_transport_iso iso hp'_ind hp'_conn
    · simp only [hk0, hk2, ↓reduceIte] at hG'
      obtain ⟨p', hp'_ind, hp'_conn⟩ := hf₂ k (by omega) n G' hG' (iso x) (iso y) hxy'
      exact lovasz_transport_iso iso hp'_ind hp'_conn

end OMA.R_opg_lovasz_path_removal_conjecture_R1
