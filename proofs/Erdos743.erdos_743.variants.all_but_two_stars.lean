import FormalConjectures.ErdosProblems.«743»

/-!
# Proof of Erdős Problem 743 (all but two stars variant)

Compact formalization of Theorem 1 of Gyárfás and Lehel (1978): if `T 2, ..., T n` are trees
such that all but at most two are stars, then they pack edge-disjointly into `K_n`.
-/

namespace OMA_Erdos743_AllButTwoStars

open SimpleGraph Erdos743

private lemma disjoint_of_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) : Disjoint G₁.edgeSet G₂.edgeSet :=
  Set.disjoint_left.mpr fun e h1 h2 => by
    induction e using Sym2.ind with | _ u v => exact h u v h1 h2

private lemma not_adj_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁.edgeSet G₂.edgeSet) {u v : V} (h1 : G₁.Adj u v) (h2 : G₂.Adj u v) : False :=
  Set.disjoint_left.mp h (show s(u, v) ∈ G₁.edgeSet from h1) h2

private lemma map_comp_eq {U M N : Type*} (G : SimpleGraph U) (f : U → M) (ι : M ↪ N) :
    G.map (ι ∘ f) = (G.map f).map ι := by
  ext u v; simp only [SimpleGraph.map_adj', Function.comp_apply]
  exact ⟨fun ⟨hne, a, b, hab, ha, hb⟩ =>
      ⟨hne, f a, f b, ⟨fun h => hne (ha ▸ hb ▸ congrArg ι h), a, b, hab, rfl, rfl⟩, ha, hb⟩,
    fun ⟨hne, _, _, ⟨_, a, b, hab, ha', hb'⟩, ha, hb⟩ => ⟨hne, a, b, hab, ha'.symm ▸ ha, hb'.symm ▸ hb⟩⟩

private lemma disjoint_map_comp {U₁ U₂ M N : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {f₁ : U₁ → M} {f₂ : U₂ → M} (ι : M ↪ N)
    (h : Disjoint (G₁.map f₁).edgeSet (G₂.map f₂).edgeSet) :
    Disjoint (G₁.map (ι ∘ f₁)).edgeSet (G₂.map (ι ∘ f₂)).edgeSet :=
  disjoint_of_adj fun u v h1 h2 => by
    obtain ⟨huv, a, b, hab, rfl, rfl⟩ := (G₁.map_adj' _ u v).mp h1
    obtain ⟨_, c, d, hcd, hc, hd⟩ := (G₂.map_adj' _ _ _).mp h2
    exact not_adj_of_disjoint h
      ((G₁.map_adj' _ _ _).mpr ⟨fun he => huv (congrArg ι he), a, b, hab, rfl, rfl⟩)
      ((G₂.map_adj' _ _ _).mpr ⟨fun he => huv (congrArg ι he), c, d, hcd, ι.injective hc, ι.injective hd⟩)

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card ↑({u}ᶜ : Set V) = Fintype.card V - 1 := by
  change Fintype.card {x : V // ¬ x = u} = Fintype.card V - 1
  rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = u} = 1 from Fintype.card_unique]

private lemma isTree_induce_compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) {u p : V} (hp : ∀ w, G.Adj u w ↔ w = p) :
    (G.induce {u}ᶜ).IsTree := by
  classical
  have hd : G.degree u = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ⟨p, (hp p).mpr rfl, fun w hw => (hp w).mp hw⟩
  exact ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hd, hG.isAcyclic.induce _⟩

private lemma exists_star_emb {k n : ℕ} (c : Fin k) (x : Fin n) (A : Finset (Fin n))
    (hx : x ∉ A) (hcard : k - 1 ≤ A.card) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧
      ∀ u v, ((starGraph c).map f).Adj u v → (u = x ∧ v ∈ A) ∨ (v = x ∧ u ∈ A) := by
  have hc : Fintype.card {v : Fin k // v ≠ c} ≤ Fintype.card A := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Fintype.card_unique]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun v => if h : v = c then x else (e ⟨v, h⟩).1, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [hu, hv, ↓reduceDIte] at huv
      exact absurd (huv ▸ (e ⟨v, hv⟩).2) hx
    · simp only [hu, hv, ↓reduceDIte] at huv
      exact absurd (huv.symm ▸ (e ⟨u, hu⟩).2) hx
    · simp only [hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (e.injective (Subtype.ext huv))
  · intro u v huv
    obtain ⟨_, a, b, hab, rfl, rfl⟩ := ((starGraph c).map_adj' _ u v).mp huv
    rw [starGraph_adj] at hab
    rcases hab.2 with rfl | rfl
    · left; simp [hab.1.symm]
    · right; simp [hab.1]

private lemma non_star_has_two_leaves {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsTree) (hns : ∀ c : V, G ≠ starGraph c) :
    ∃ u v p₁ p₂ : V,
      u ≠ v ∧ p₁ ≠ p₂ ∧ p₁ ≠ u ∧ p₁ ≠ v ∧ p₂ ≠ u ∧ p₂ ≠ v ∧
      (∀ w, G.Adj u w ↔ w = p₁) ∧ (∀ w, G.Adj v w ↔ w = p₂) := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hlen : 3 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hstar : ∀ c : V, (∀ x, x ≠ c → G.Adj c x) → False := fun c hc => by
      have hle : starGraph c ≤ G := fun x y hxy => by
        rw [starGraph_adj] at hxy
        rcases hxy.2 with rfl | rfl
        · exact hc y hxy.1.symm
        · exact (hc x hxy.1).symm
      exact hns c ((isTree_iff_minimal_connected.mp hG).eq_of_le (connected_starGraph c) hle).symm
    have adj_of_len_one : ∀ {a b : V} (q : G.Walk a b), q.length = 1 → G.Adj a b := fun q hq => by
      cases q with
      | nil => simp at hq
      | cons hadj q' =>
        cases q' with
        | nil => exact hadj
        | cons _ _ => simp at hq
    by_cases h0 : p.length = 0
    · refine hstar u fun x hxu => ?_
      obtain ⟨q, hq⟩ := hG.connected.exists_isPath u x
      have := hmax u x q hq
      exact absurd (Walk.eq_of_length_eq_zero (by omega : q.length = 0)) hxu.symm
    · have hnil : ¬p.Nil := fun h => h0 (Walk.length_eq_zero_iff.mpr h)
      by_cases h1 : p.length = 1
      · refine hstar u fun x hxu => ?_
        obtain ⟨q, hq⟩ := hG.connected.exists_isPath u x
        have := hmax u x q hq
        have : q.length ≠ 0 := fun h => hxu (Walk.eq_of_length_eq_zero h).symm
        exact adj_of_len_one q (by omega)
      · have h2 : p.length = 2 := by omega
        set c := p.snd
        have huc : G.Adj u c := p.adj_snd hnil
        have hcv : G.Adj c v := by
          have hceq : p.penultimate = c := by rw [Walk.penultimate, h2]
          exact hceq ▸ p.adj_penultimate hnil
        have huv : u ≠ v := hp.nil_iff_eq.not.mp hnil
        refine hstar c fun x hxc => ?_
        obtain ⟨q, hq⟩ := hG.connected.exists_isPath c x
        refine adj_of_len_one q ?_
        have hne0 : q.length ≠ 0 := fun h => hxc (Walk.eq_of_length_eq_zero h).symm
        by_contra hne1
        by_cases huq : u ∈ q.support
        · by_cases hvq : v ∈ q.support
          · exact huv ((hG.isAcyclic.eq_snd_of_adj_start hq huc.symm huq).trans
              (hG.isAcyclic.eq_snd_of_adj_start hq hcv hvq).symm)
          · have := hmax v x (q.cons hcv.symm) (hq.cons hvq)
            simp at this; omega
        · have := hmax u x (q.cons huc) (hq.cons huq)
          simp at this; omega
  have hnil : ¬p.Nil := fun h => by have := Walk.length_eq_zero_iff.mpr h; omega
  have hget : ∀ i j (hi : i ≤ p.length) (hj : j ≤ p.length),
      p.getVert i = p.getVert j → i = j := fun i j hi hj heq => by
    rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
    exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
  have hu0 : p.getVert 0 = u := Walk.getVert_zero p
  have hvL : p.getVert p.length = v := Walk.getVert_length p
  refine ⟨u, v, p.snd, p.penultimate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := hget 0 p.length (by omega) le_rfl (hu0.trans (h.trans hvL.symm)); omega
  · intro h; have := hget 1 (p.length - 1) (by omega) (by omega) h; omega
  · intro h; have := hget 1 0 (by omega) (by omega) (h.trans hu0.symm); omega
  · intro h; have := hget 1 p.length (by omega) le_rfl (h.trans hvL.symm); omega
  · intro h; have := hget (p.length - 1) 0 (by omega) (by omega) (h.trans hu0.symm); omega
  · intro h; have := hget (p.length - 1) p.length (by omega) le_rfl (h.trans hvL.symm); omega
  · intro w
    refine ⟨fun hadj => hG.isAcyclic.eq_snd_of_adj_start hp hadj (by_contra fun hnot => by
      have := hmax w v (p.cons hadj.symm) (hp.cons hnot); simp at this),
      fun h => h ▸ p.adj_snd hnil⟩
  · intro w
    refine ⟨fun hadj => hG.isAcyclic.eq_penultimate_of_adj_end hp hadj (by_contra fun hnot => by
      have := hmax u w (p.concat hadj) (hp.concat hnot hadj); simp at this),
      fun h => h ▸ (p.adj_penultimate hnil).symm⟩

private lemma extend_one_leaf {k n m : ℕ} {G : SimpleGraph (Fin k)}
    {u p : Fin k} (hu : ∀ w, G.Adj u w ↔ w = p) (hpu : p ≠ u)
    (e : ↑({u}ᶜ : Set (Fin k)) ≃ Fin (k - 1))
    (f : Fin (k - 1) → Fin m) (hf : Function.Injective f)
    (ι : Fin m ↪ Fin n) {x : Fin n} (hx : ∀ i, ι i ≠ x) :
    let G' := (G.induce {u}ᶜ).map e
    let g : Fin k → Fin n := fun w => if h : w = u then x else ι (f (e ⟨w, h⟩))
    let q := ι (f (e ⟨p, hpu⟩))
    Function.Injective g ∧
      ∀ a b, (G.map g).Adj a b →
        (a = x ∧ b = q) ∨ (a = q ∧ b = x) ∨ (G'.map (ι ∘ f)).Adj a b := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases ha : a = u <;> by_cases hb : b = u
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (hx _)
    · simp only [ha, hb, ↓reduceDIte] at hab; exact absurd hab (hx _)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (e.injective (hf (ι.injective hab)))
  · intro a b hab
    obtain ⟨hne, a₀, b₀, hadj, rfl, rfl⟩ := (G.map_adj' _ a b).mp hab
    by_cases ha : a₀ = u
    · subst ha; have hb := (hu b₀).mp hadj; subst hb; left; simp [hpu]
    · by_cases hb : b₀ = u
      · subst hb; have ha' := (hu a₀).mp hadj.symm; subst ha'; right; left; simp [hpu]
      · right; right
        refine ⟨hne, e ⟨a₀, ha⟩, e ⟨b₀, hb⟩, ?_, by simp [ha], by simp [hb]⟩
        exact (SimpleGraph.Iso.map e _).map_rel_iff.mpr hadj

private lemma extend_two_leaves {k n m : ℕ} {G : SimpleGraph (Fin k)}
    {u v p₁ p₂ : Fin k} (hu : ∀ w, G.Adj u w ↔ w = p₁) (hv : ∀ w, G.Adj v w ↔ w = p₂)
    (huv : u ≠ v) (hp1u : p₁ ≠ u) (hp1v : p₁ ≠ v) (hp2u : p₂ ≠ u) (hp2v : p₂ ≠ v)
    (e : ↑(({⟨v, huv.symm⟩}ᶜ : Set ↑({u}ᶜ : Set (Fin k)))) ≃ Fin (k - 2))
    (f : Fin (k - 2) → Fin m) (hf : Function.Injective f)
    (ι : Fin m ↪ Fin n) {x y : Fin n} (hxy : x ≠ y)
    (hx : ∀ i, ι i ≠ x) (hy : ∀ i, ι i ≠ y) :
    let G' := ((G.induce {u}ᶜ).induce {⟨v, huv.symm⟩}ᶜ).map e
    let g : Fin k → Fin n := fun w =>
      if h1 : w = u then x
      else if h2 : w = v then y
      else ι (f (e ⟨⟨w, h1⟩, fun h => h2 (congrArg Subtype.val h)⟩))
    let q₁ := ι (f (e ⟨⟨p₁, hp1u⟩, fun h => hp1v (congrArg Subtype.val h)⟩))
    let q₂ := ι (f (e ⟨⟨p₂, hp2u⟩, fun h => hp2v (congrArg Subtype.val h)⟩))
    Function.Injective g ∧
      ∀ a b, (G.map g).Adj a b →
        (a = x ∧ b = q₁) ∨ (a = q₁ ∧ b = x) ∨
        (a = y ∧ b = q₂) ∨ (a = q₂ ∧ b = y) ∨
        (G'.map (ι ∘ f)).Adj a b := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases ha1 : a = u
    · by_cases hb1 : b = u
      · exact ha1.trans hb1.symm
      · by_cases hb2 : b = v
        · simp only [ha1, hb2, huv.symm, ↓reduceDIte] at hab; exact absurd hab hxy
        · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab; exact absurd hab.symm (hx _)
    · by_cases ha2 : a = v
      · by_cases hb1 : b = u
        · simp only [ha2, hb1, huv.symm, ↓reduceDIte] at hab; exact absurd hab.symm hxy
        · by_cases hb2 : b = v
          · exact ha2.trans hb2.symm
          · simp only [ha2, hb1, hb2, huv.symm, ↓reduceDIte] at hab; exact absurd hab.symm (hy _)
      · by_cases hb1 : b = u
        · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab; exact absurd hab (hx _)
        · by_cases hb2 : b = v
          · simp only [ha1, ha2, hb2, huv.symm, ↓reduceDIte] at hab; exact absurd hab (hy _)
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            exact congrArg (fun z => z.1.1) (e.injective (hf (ι.injective hab)))
  · intro a b hab
    obtain ⟨hne, a₀, b₀, hadj, rfl, rfl⟩ := (G.map_adj' _ a b).mp hab
    by_cases ha1 : a₀ = u
    · subst ha1; have hb := (hu b₀).mp hadj; subst hb; left; simp [hp1u, hp1v]
    · by_cases hb1 : b₀ = u
      · subst hb1; have ha := (hu a₀).mp hadj.symm; subst ha; right; left; simp [hp1u, hp1v]
      · by_cases ha2 : a₀ = v
        · subst ha2; have hb := (hv b₀).mp hadj; subst hb
          right; right; left; simp [huv.symm, hp2u, hp2v]
        · by_cases hb2 : b₀ = v
          · subst hb2; have ha := (hv a₀).mp hadj.symm; subst ha
            right; right; right; left; simp [huv.symm, hp2u, hp2v]
          · right; right; right; right
            refine ⟨hne, e ⟨⟨a₀, ha1⟩, fun h => ha2 (congrArg Subtype.val h)⟩,
              e ⟨⟨b₀, hb1⟩, fun h => hb2 (congrArg Subtype.val h)⟩,
              ?_, by simp [ha1, ha2], by simp [hb1, hb2]⟩
            exact (SimpleGraph.Iso.map e _).map_rel_iff.mpr hadj

private lemma disjoint_two_leaf_graphs {V M : Type*} {G₁ G₂ : SimpleGraph V}
    {H₁ H₂ : SimpleGraph M} (ι : M ↪ V) {x y p₁ p₂ q₁ q₂ : V}
    (hxy : x ≠ y) (hpq1 : p₁ ≠ q₁) (hpq2 : p₂ ≠ q₂)
    (hp1x : p₁ ≠ x) (hp1y : p₁ ≠ y) (hp2x : p₂ ≠ x) (hp2y : p₂ ≠ y)
    (hq1x : q₁ ≠ x) (hq1y : q₁ ≠ y) (hq2x : q₂ ≠ x) (hq2y : q₂ ≠ y)
    (hx : ∀ i, ι i ≠ x) (hy : ∀ i, ι i ≠ y)
    (hH : Disjoint (H₁.map ι).edgeSet (H₂.map ι).edgeSet)
    (h1 : ∀ a b, G₁.Adj a b → (a = x ∧ b = p₁) ∨ (a = p₁ ∧ b = x) ∨
      (a = y ∧ b = p₂) ∨ (a = p₂ ∧ b = y) ∨ (H₁.map ι).Adj a b)
    (h2 : ∀ a b, G₂.Adj a b → (a = x ∧ b = q₁) ∨ (a = q₁ ∧ b = x) ∨
      (a = y ∧ b = q₂) ∨ (a = q₂ ∧ b = y) ∨ (H₂.map ι).Adj a b) :
    Disjoint G₁.edgeSet G₂.edgeSet :=
  disjoint_of_adj fun a b ha hb => by
    have hnot : ∀ {H : SimpleGraph M} {u v : V}, (H.map ι).Adj u v → u ≠ x ∧ v ≠ x ∧ u ≠ y ∧ v ≠ y :=
      fun {H _ _} h => by
        obtain ⟨_, i, j, _, rfl, rfl⟩ := (SimpleGraph.map_adj' _ H _ _).mp h
        exact ⟨hx i, hx j, hy i, hy j⟩
    rcases h1 a b ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ha' <;>
    rcases h2 _ _ hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | hb'
    all_goals first
      | exact hpq1 h4 | exact hpq1 h3 | exact hpq2 h4 | exact hpq2 h3
      | exact hxy h3 | exact hxy h4 | exact hxy.symm h3 | exact hxy.symm h4
      | exact hp1x h4 | exact hp1x h3 | exact hp1y h4 | exact hp1y h3
      | exact hp2x h4 | exact hp2x h3 | exact hp2y h4 | exact hp2y h3
      | exact hq1x h3.symm | exact hq1x h4.symm | exact hq1y h3.symm | exact hq1y h4.symm
      | exact hq2x h3.symm | exact hq2x h4.symm | exact hq2y h3.symm | exact hq2y h4.symm
      | exact (hnot hb').1 rfl | exact (hnot hb').2.1 rfl
      | exact (hnot hb').2.2.1 rfl | exact (hnot hb').2.2.2 rfl
      | exact (hnot ha').1 h3 | exact (hnot ha').2.1 h4
      | exact (hnot ha').2.2.1 h3 | exact (hnot ha').2.2.2 h4
      | exact not_adj_of_disjoint hH ha' hb'

private lemma disjoint_star_two_leaf {V M : Type*} {S G : SimpleGraph V} {H : SimpleGraph M}
    (ι : M ↪ V) {z x y q₁ q₂ : V} {A : Finset V}
    (hz : z = x ∨ z = y) (hxy : x ≠ y)
    (hx : ∀ i, ι i ≠ x) (hy : ∀ i, ι i ≠ y)
    (hq1x : q₁ ≠ x) (hq1y : q₁ ≠ y) (hq2x : q₂ ≠ x) (hq2y : q₂ ≠ y)
    (hAx : z = x → q₁ ∉ A ∧ x ∉ A)
    (hAy : z = y → q₂ ∉ A ∧ y ∉ A ∧ x ∉ A)
    (hS : ∀ a b, S.Adj a b → (a = z ∧ b ∈ A) ∨ (b = z ∧ a ∈ A))
    (hG : ∀ a b, G.Adj a b → (a = x ∧ b = q₁) ∨ (a = q₁ ∧ b = x) ∨
      (a = y ∧ b = q₂) ∨ (a = q₂ ∧ b = y) ∨ (H.map ι).Adj a b) :
    Disjoint S.edgeSet G.edgeSet :=
  disjoint_of_adj fun a b ha hb => by
    have hnot : ∀ {u v : V}, (H.map ι).Adj u v → u ≠ x ∧ v ≠ x ∧ u ≠ y ∧ v ≠ y := fun h => by
      obtain ⟨_, i, j, _, rfl, rfl⟩ := (H.map_adj' _ _ _).mp h
      exact ⟨hx i, hx j, hy i, hy j⟩
    rcases hz with rfl | rfl
    · obtain ⟨hq1A, _⟩ := hAx rfl
      rcases hS a b ha with ⟨rfl, hbA⟩ | ⟨rfl, haA⟩ <;>
      rcases hG _ _ hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hb'
      all_goals first
        | exact hq1A (h2 ▸ hbA) | exact hq1A (h1 ▸ haA)
        | exact hq1x h1.symm | exact hq1x h2.symm
        | exact hxy h1 | exact hxy h2
        | exact hq2x h1.symm | exact hq2x h2.symm
        | exact (hnot hb').1 rfl | exact (hnot hb').2.1 rfl
    · obtain ⟨hq2A, _, _⟩ := hAy rfl
      rcases hS a b ha with ⟨rfl, hbA⟩ | ⟨rfl, haA⟩ <;>
      rcases hG _ _ hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hb'
      all_goals first
        | exact hq2A (h2 ▸ hbA) | exact hq2A (h1 ▸ haA)
        | exact hq1y h1.symm | exact hq1y h2.symm
        | exact hxy.symm h1 | exact hxy.symm h2
        | exact hq2y h1.symm | exact hq2y h2.symm
        | exact (hnot hb').2.2.1 rfl | exact (hnot hb').2.2.2 rfl

private lemma pack_case_B {n : ℕ} (hn4 : 4 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hstar : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c)
    (hTn_star : ¬ ∃ c : Fin n, T n = starGraph c)
    {c : Fin (n - 1)} (hc : T (n - 1) = starGraph c)
    {u₁ p₁ : Fin n} (hp1u1 : p₁ ≠ u₁) (hu1 : ∀ w, (T n).Adj u₁ w ↔ w = p₁)
    (ih : ∀ T' : (k : ℕ) → SimpleGraph (Fin k),
      (∀ k ∈ Set.Icc 2 (n - 1), (T' k).IsTree) →
      (∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 1), k ≠ a → k ≠ b → ∃ c : Fin k, T' k = starGraph c) →
      IsPacking (n - 1) (Set.Icc 2 (n - 1)) T') :
    IsPacking n (Set.Icc 2 n) T := by
  have hTn : (T n).IsTree := hT n ⟨by omega, le_rfl⟩
  have hn1_mem : n - 1 ∈ Set.Icc 2 (n - 1) := ⟨by omega, le_rfl⟩
  have hn1_le : n - 1 ≤ n := by omega
  have hcard_sub : Fintype.card ↑({u₁}ᶜ : Set (Fin n)) = n - 1 := by
    rw [card_compl_singleton, Fintype.card_fin]
  obtain ⟨e⟩ : Nonempty (↑({u₁}ᶜ : Set (Fin n)) ≃ Fin (n - 1)) := ⟨Fintype.equivFinOfCardEq hcard_sub⟩
  let T' : SimpleGraph (Fin (n - 1)) := ((T n).induce {u₁}ᶜ).map e
  have hT'_tree : T'.IsTree :=
    (SimpleGraph.Iso.map e _).isTree_iff.mp (isTree_induce_compl hTn hu1)
  let Ts : (k : ℕ) → SimpleGraph (Fin k) := fun k => if h : k = n - 1 then h ▸ T' else T k
  have hTs_tree : ∀ k ∈ Set.Icc 2 (n - 1), (Ts k).IsTree := fun k hk => by
    by_cases h : k = n - 1
    · subst k; simpa [Ts] using hT'_tree
    · simp only [Ts, h, ↓reduceDIte]; exact hT k ⟨hk.1, by have := hk.2; omega⟩
  have hTs_star : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 1), k ≠ a → k ≠ b →
      ∃ c : Fin k, Ts k = starGraph c := by
    obtain ⟨a, b, hab⟩ := hstar
    have hnab : n = a ∨ n = b := by
      by_contra h; push Not at h; exact hTn_star (hab n ⟨by omega, le_rfl⟩ h.1 h.2)
    rcases hnab with rfl | rfl
    · refine ⟨n - 1, b, fun k hk h1 h2 => ?_⟩
      simp only [Ts, h1, ↓reduceDIte]; exact hab k ⟨hk.1, by have := hk.2; omega⟩ (by have := hk.2; omega) h2
    · refine ⟨n - 1, a, fun k hk h1 h2 => ?_⟩
      simp only [Ts, h1, ↓reduceDIte]; exact hab k ⟨hk.1, by have := hk.2; omega⟩ h2 (by have := hk.2; omega)
  obtain ⟨f, hfinj, hfdisj⟩ := ih Ts hTs_tree hTs_star
  let ι : Fin (n - 1) ↪ Fin n := ⟨Fin.castLE hn1_le, Fin.castLE_injective _⟩
  let x : Fin n := ⟨n - 1, by omega⟩
  have hx_ne : ∀ i : Fin (n - 1), ι i ≠ x := fun i h => by
    have hi := i.isLt; have := congrArg Fin.val h; simp [ι, x] at this; omega
  let f' := f ⟨n - 1, hn1_mem⟩
  have hex := extend_one_leaf hu1 hp1u1 e f' (hfinj _) ι hx_ne
  let gn : Fin n → Fin n := fun w => if h : w = u₁ then x else ι (f' (e ⟨w, h⟩))
  let q := ι (f' (e ⟨p₁, hp1u1⟩))
  have hq_ne : q ≠ x := hx_ne _
  let A : Finset (Fin n) := (Finset.univ.erase x).erase q
  have hcardA : n - 1 - 1 ≤ A.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨fn1, hfn1_inj, hfn1_edge⟩ := exists_star_emb c x A
    (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl) hcardA
  refine ⟨fun k =>
      if h1 : (k : ℕ) = n then gn ∘ Fin.cast h1
      else if h2 : (k : ℕ) = n - 1 then fn1 ∘ Fin.cast h2
      else ι ∘ f ⟨k, ⟨k.2.1, by have := k.2.2; omega⟩⟩, ?_, ?_⟩
  · intro k; dsimp only
    by_cases h1 : (k : ℕ) = n
    · rw [dif_pos h1]; exact hex.1.comp (Fin.cast_injective h1)
    · by_cases h2 : (k : ℕ) = n - 1
      · rw [dif_neg h1, dif_pos h2]; exact hfn1_inj.comp (Fin.cast_injective h2)
      · rw [dif_neg h1, dif_neg h2]; exact ι.injective.comp (hfinj _)
  · rintro ⟨k, hkmem⟩ ⟨l, hlmem⟩ hkl
    dsimp only at hkl ⊢
    have hk1 : k ≠ n := by have := hlmem.2; omega
    by_cases hl1 : l = n
    · subst l
      by_cases hk2 : k = n - 1
      · subst k
        rw [dif_neg hk1, dif_pos rfl, dif_pos rfl, hc]
        simp only [Fin.cast_refl, Function.comp_id]
        refine disjoint_of_adj fun u v h1 h2 => ?_
        rcases hfn1_edge u v h1 with ⟨rfl, hvA⟩ | ⟨rfl, huA⟩ <;>
        rcases hex.2 _ _ h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3
        · exact (Finset.mem_erase.mp hvA).1 h4
        · exact hq_ne h3.symm
        · obtain ⟨_, i, _, _, hi, _⟩ := (T'.map_adj' _ _ _).mp h3; exact hx_ne _ hi
        · exact hq_ne h4.symm
        · exact (Finset.mem_erase.mp huA).1 h3
        · obtain ⟨_, _, j, _, _, hj⟩ := (T'.map_adj' _ _ _).mp h3; exact hx_ne _ hj
      · rw [dif_neg hk1, dif_neg hk2, dif_pos rfl]
        simp only [Fin.cast_refl, Function.comp_id]
        have hk_lt : k < n - 1 := by have := hkmem.2; omega
        have hdis := disjoint_map_comp ι
          (hfdisj ⟨k, ⟨hkmem.1, hk_lt.le⟩⟩ ⟨n - 1, hn1_mem⟩ hk_lt)
        have hTk : Ts k = T k := by simp [Ts, hk2]
        have hTn1' : Ts (n - 1) = T' := by simp [Ts]
        rw [hTk, hTn1'] at hdis
        refine disjoint_of_adj fun u v h1 h2 => ?_
        rcases hex.2 u v h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ | h3
        · obtain ⟨_, i, _, _, hi, _⟩ := ((T k).map_adj' _ _ _).mp h1; exact hx_ne _ hi
        · obtain ⟨_, _, j, _, _, hj⟩ := ((T k).map_adj' _ _ _).mp h1; exact hx_ne _ hj
        · exact not_adj_of_disjoint hdis h1 h3
    · by_cases hl2 : l = n - 1
      · subst l
        have hk2 : k ≠ n - 1 := hkl.ne
        rw [dif_neg hk1, dif_neg hk2, dif_neg hl1, dif_pos rfl, hc]
        simp only [Fin.cast_refl, Function.comp_id]
        refine disjoint_of_adj fun u v h1 h2 => ?_
        obtain ⟨_, a', b', _, rfl, rfl⟩ := ((T k).map_adj' _ u v).mp h1
        rcases hfn1_edge _ _ h2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hx_ne _ h
        · exact hx_ne _ h
      · have hl_le : l ≤ n - 1 := by have := hlmem.2; omega
        have hk2 : k ≠ n - 1 := by omega
        rw [dif_neg hk1, dif_neg hk2, dif_neg hl1, dif_neg hl2]
        have hdis := disjoint_map_comp ι
          (hfdisj ⟨k, ⟨hkmem.1, hkl.le.trans hl_le⟩⟩ ⟨l, ⟨hlmem.1, hl_le⟩⟩ hkl)
        have hTk : Ts k = T k := by simp [Ts, hk2]
        have hTl : Ts l = T l := by simp [Ts, hl2]
        rw [hTk, hTl] at hdis
        exact hdis

private lemma pack_case_C {n : ℕ} (hn5 : 5 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hall_star : ∀ k ∈ Set.Icc 2 (n - 2), ∃ c : Fin k, T k = starGraph c)
    {u₁ u₂ p₁ p₂ : Fin n} (hu12 : u₁ ≠ u₂) (hp12 : p₁ ≠ p₂)
    (hp1u1 : p₁ ≠ u₁) (hp1u2 : p₁ ≠ u₂) (hp2u1 : p₂ ≠ u₁) (hp2u2 : p₂ ≠ u₂)
    (hu1 : ∀ w, (T n).Adj u₁ w ↔ w = p₁) (hu2 : ∀ w, (T n).Adj u₂ w ↔ w = p₂)
    {v₁ v₂ q₁ q₂ : Fin (n - 1)} (hv12 : v₁ ≠ v₂) (hq12 : q₁ ≠ q₂)
    (hq1v1 : q₁ ≠ v₁) (hq1v2 : q₁ ≠ v₂) (hq2v1 : q₂ ≠ v₁) (hq2v2 : q₂ ≠ v₂)
    (hv1 : ∀ w, (T (n - 1)).Adj v₁ w ↔ w = q₁) (hv2 : ∀ w, (T (n - 1)).Adj v₂ w ↔ w = q₂)
    (ih : ∀ T' : (k : ℕ) → SimpleGraph (Fin k),
      (∀ k ∈ Set.Icc 2 (n - 2), (T' k).IsTree) →
      (∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 2), k ≠ a → k ≠ b → ∃ c : Fin k, T' k = starGraph c) →
      IsPacking (n - 2) (Set.Icc 2 (n - 2)) T') :
    IsPacking n (Set.Icc 2 n) T := by
  have hTn : (T n).IsTree := hT n ⟨by omega, le_rfl⟩
  have hTn1 : (T (n - 1)).IsTree := hT (n - 1) ⟨by omega, by omega⟩
  have hn2_mem : n - 2 ∈ Set.Icc 2 (n - 2) := ⟨by omega, le_rfl⟩
  have hn3_mem : n - 3 ∈ Set.Icc 2 (n - 2) := ⟨by omega, by omega⟩
  have hn3_lt : n - 3 < n - 2 := by omega
  have hn3_ne : n - 3 ≠ n - 2 := by omega
  have hn2_le : n - 2 ≤ n := by omega
  have hn2_lt : n - 2 < n := by omega
  have hn1_lt : n - 1 < n := by omega
  have hcardA' : Fintype.card ↑(({⟨u₂, hu12.symm⟩}ᶜ : Set ↑({u₁}ᶜ : Set (Fin n)))) = n - 2 := by
    rw [card_compl_singleton, card_compl_singleton, Fintype.card_fin]; omega
  have hcardB' : Fintype.card ↑(({⟨v₂, hv12.symm⟩}ᶜ : Set ↑({v₁}ᶜ : Set (Fin (n - 1))))) = n - 3 := by
    rw [card_compl_singleton, card_compl_singleton, Fintype.card_fin]; omega
  obtain ⟨eA⟩ : Nonempty (↑(({⟨u₂, hu12.symm⟩}ᶜ : Set ↑({u₁}ᶜ : Set (Fin n)))) ≃ Fin (n - 2)) :=
    ⟨Fintype.equivFinOfCardEq hcardA'⟩
  obtain ⟨eB⟩ : Nonempty (↑(({⟨v₂, hv12.symm⟩}ᶜ : Set ↑({v₁}ᶜ : Set (Fin (n - 1))))) ≃ Fin (n - 3)) :=
    ⟨Fintype.equivFinOfCardEq hcardB'⟩
  let A' : SimpleGraph (Fin (n - 2)) :=
    (((T n).induce {u₁}ᶜ).induce {⟨u₂, hu12.symm⟩}ᶜ).map eA
  let B' : SimpleGraph (Fin (n - 3)) :=
    (((T (n - 1)).induce {v₁}ᶜ).induce {⟨v₂, hv12.symm⟩}ᶜ).map eB
  have hA'_tree : A'.IsTree :=
    (SimpleGraph.Iso.map eA _).isTree_iff.mp
      (isTree_induce_compl (isTree_induce_compl hTn hu1) (p := ⟨p₂, hp2u1⟩)
        (fun ⟨w, _⟩ => by simpa [Subtype.ext_iff] using hu2 w))
  have hB'_tree : B'.IsTree :=
    (SimpleGraph.Iso.map eB _).isTree_iff.mp
      (isTree_induce_compl (isTree_induce_compl hTn1 hv1) (p := ⟨q₂, hq2v1⟩)
        (fun ⟨w, _⟩ => by simpa [Subtype.ext_iff] using hv2 w))
  let Ts : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
    if h1 : k = n - 2 then h1 ▸ A'
    else if h2 : k = n - 3 then h2 ▸ B'
    else T k
  have hTs_tree : ∀ k ∈ Set.Icc 2 (n - 2), (Ts k).IsTree := fun k hk => by
    by_cases h1 : k = n - 2
    · subst k; simpa [Ts] using hA'_tree
    · by_cases h2 : k = n - 3
      · subst k; simpa [Ts, h1] using hB'_tree
      · simp only [Ts, h1, h2, ↓reduceDIte]; exact hT k ⟨hk.1, hk.2.trans hn2_le⟩
  have hTs_star : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 2), k ≠ a → k ≠ b →
      ∃ c : Fin k, Ts k = starGraph c :=
    ⟨n - 2, n - 3, fun k hk h1 h2 => by simp only [Ts, h1, h2, ↓reduceDIte]; exact hall_star k hk⟩
  obtain ⟨f, hfinj, hfdisj⟩ := ih Ts hTs_tree hTs_star
  let ι : Fin (n - 2) ↪ Fin n := ⟨Fin.castLE hn2_le, Fin.castLE_injective _⟩
  let x : Fin n := ⟨n - 2, hn2_lt⟩
  let y : Fin n := ⟨n - 1, hn1_lt⟩
  have hxy : x ≠ y := fun h => by
    have hv : n - 2 = n - 1 := congrArg Fin.val h; exact absurd hv (by clear * - hn5; omega)
  have hx_ne : ∀ i : Fin (n - 2), ι i ≠ x := fun i h => by
    have hi := i.isLt; have hv : i.val = n - 2 := congrArg Fin.val h; exact Nat.ne_of_lt hi hv
  have hy_ne : ∀ i : Fin (n - 2), ι i ≠ y := fun i h => by
    have hi := i.isLt; have hv : i.val = n - 1 := congrArg Fin.val h
    exact absurd hv (by clear * - hi hn5; omega)
  let fA := f ⟨n - 2, hn2_mem⟩
  let fB := f ⟨n - 3, hn3_mem⟩
  let ap₁ := ι (fA (eA ⟨⟨p₁, hp1u1⟩, fun h => hp1u2 (congrArg Subtype.val h)⟩))
  let ap₂ := ι (fA (eA ⟨⟨p₂, hp2u1⟩, fun h => hp2u2 (congrArg Subtype.val h)⟩))
  let bq₁ := ι (fB (eB ⟨⟨q₁, hq1v1⟩, fun h => hq1v2 (congrArg Subtype.val h)⟩))
  let bq₂ := ι (fB (eB ⟨⟨q₂, hq2v1⟩, fun h => hq2v2 (congrArg Subtype.val h)⟩))
  have hap12 : ap₁ ≠ ap₂ := fun h =>
    hp12 (congrArg (fun z => z.1.1) (eA.injective (hfinj _ (ι.injective h))))
  have hbq12 : bq₁ ≠ bq₂ := fun h =>
    hq12 (congrArg (fun z => z.1.1) (eB.injective (hfinj _ (ι.injective h))))
  have hexA := extend_two_leaves hu1 hu2 hu12 hp1u1 hp1u2 hp2u1 hp2u2 eA fA (hfinj _) ι hxy hx_ne hy_ne
  let gn : Fin n → Fin n := fun w =>
    if h1 : w = u₁ then x
    else if h2 : w = u₂ then y
    else ι (fA (eA ⟨⟨w, h1⟩, fun h => h2 (congrArg Subtype.val h)⟩))
  have hswap : ∃ (gn1 : Fin (n - 1) → Fin n) (qx qy : Fin n),
      Function.Injective gn1 ∧ ap₁ ≠ qx ∧ ap₂ ≠ qy ∧
      qx ≠ x ∧ qx ≠ y ∧ qy ≠ x ∧ qy ≠ y ∧
      ∀ a b, ((T (n - 1)).map gn1).Adj a b →
        (a = x ∧ b = qx) ∨ (a = qx ∧ b = x) ∨
        (a = y ∧ b = qy) ∨ (a = qy ∧ b = y) ∨
        (B'.map (ι ∘ fB)).Adj a b := by
    by_cases hgood : ap₁ ≠ bq₁ ∧ ap₂ ≠ bq₂
    · have hexB := extend_two_leaves hv1 hv2 hv12 hq1v1 hq1v2 hq2v1 hq2v2
        eB fB (hfinj _) ι hxy hx_ne hy_ne
      exact ⟨_, bq₁, bq₂, hexB.1, hgood.1, hgood.2, hx_ne _, hy_ne _, hx_ne _, hy_ne _, hexB.2⟩
    · have hgood' : ap₁ ≠ bq₂ ∧ ap₂ ≠ bq₁ := by
        by_cases h1 : ap₁ = bq₁
        · exact ⟨h1 ▸ hbq12, fun h => hap12 (h1.trans h.symm)⟩
        · have h2 : ap₂ = bq₂ := by tauto
          exact ⟨fun h => hap12 (h.trans h2.symm), h2 ▸ hbq12.symm⟩
      have hexB := extend_two_leaves hv1 hv2 hv12 hq1v1 hq1v2 hq2v1 hq2v2
        eB fB (hfinj _) ι hxy.symm hy_ne hx_ne
      refine ⟨_, bq₂, bq₁, hexB.1, hgood'.1, hgood'.2, hx_ne _, hy_ne _, hx_ne _, hy_ne _, ?_⟩
      intro a b hab
      rcases hexB.2 a b hab with h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨gn1, qx, qy, hgn1_inj, hap_qx, hap_qy, hqx_x, hqx_y, hqy_x, hqy_y, hgn1_edge⟩ := hswap
  obtain ⟨c2, hc2⟩ := hall_star (n - 2) hn2_mem
  obtain ⟨c3, hc3⟩ := hall_star (n - 3) hn3_mem
  let A1 : Finset (Fin n) := ((Finset.univ.erase x).erase ap₁).erase qx
  have hcardA1 : n - 2 - 1 ≤ A1.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hap_qx.symm, Finset.mem_erase.mpr ⟨hqx_x, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx_ne _, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    clear * - hn5; omega
  obtain ⟨fn2, hfn2_inj, hfn2_edge⟩ := exists_star_emb c2 x A1
    (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl) hcardA1
  let A2 : Finset (Fin n) := (((Finset.univ.erase x).erase y).erase ap₂).erase qy
  have hcardA2 : n - 3 - 1 ≤ A2.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hap_qy.symm, Finset.mem_erase.mpr ⟨hqy_y, Finset.mem_erase.mpr ⟨hqy_x, Finset.mem_univ _⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy_ne _, Finset.mem_erase.mpr ⟨hx_ne _, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    clear * - hn5; omega
  obtain ⟨fn3, hfn3_inj, hfn3_edge⟩ := exists_star_emb c3 y A2
    (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl) hcardA2
  have hA1_not : ap₁ ∉ A1 ∧ qx ∉ A1 ∧ x ∉ A1 :=
    ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
      fun h => (Finset.mem_erase.mp h).1 rfl,
      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl⟩
  have hA2_not : ap₂ ∉ A2 ∧ qy ∉ A2 ∧ y ∉ A2 ∧ x ∉ A2 :=
    ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
      fun h => (Finset.mem_erase.mp h).1 rfl,
      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl,
      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2).1 rfl⟩
  have hdis_AB : Disjoint ((B'.map fB).map ι).edgeSet ((A'.map fA).map ι).edgeSet := by
    have h := disjoint_map_comp ι (hfdisj ⟨n - 3, hn3_mem⟩ ⟨n - 2, hn2_mem⟩ hn3_lt)
    have h1 : Ts (n - 3) = B' := by simp [Ts, hn3_ne]
    have h2 : Ts (n - 2) = A' := by simp [Ts]
    rw [h1, h2, map_comp_eq, map_comp_eq] at h
    exact h
  have hexA' : ∀ a b, ((T n).map gn).Adj a b → (a = x ∧ b = ap₁) ∨ (a = ap₁ ∧ b = x) ∨
      (a = y ∧ b = ap₂) ∨ (a = ap₂ ∧ b = y) ∨ ((A'.map fA).map ι).Adj a b := fun a b h => by
    rw [← map_comp_eq]; exact hexA.2 a b h
  have hgn1' : ∀ a b, ((T (n - 1)).map gn1).Adj a b → (a = x ∧ b = qx) ∨ (a = qx ∧ b = x) ∨
      (a = y ∧ b = qy) ∨ (a = qy ∧ b = y) ∨ ((B'.map fB).map ι).Adj a b := fun a b h => by
    rw [← map_comp_eq]; exact hgn1_edge a b h
  have hsmall_le : ∀ {k : ℕ}, k ≤ n → k ≠ n → k ≠ n - 1 → k ≠ n - 2 → k ≠ n - 3 → k < n - 3 :=
    fun {k} h0 h1 h2 h3 h4 => by clear * - hn5 h0 h1 h2 h3 h4; omega
  refine ⟨fun k =>
      if h1 : (k : ℕ) = n then gn ∘ Fin.cast h1
      else if h2 : (k : ℕ) = n - 1 then gn1 ∘ Fin.cast h2
      else if h3 : (k : ℕ) = n - 2 then fn2 ∘ Fin.cast h3
      else if h4 : (k : ℕ) = n - 3 then fn3 ∘ Fin.cast h4
      else ι ∘ f ⟨k, ⟨k.2.1, (hsmall_le k.2.2 h1 h2 h3 h4).le.trans hn3_lt.le⟩⟩, ?_, ?_⟩
  · intro k; dsimp only
    by_cases h1 : (k : ℕ) = n
    · rw [dif_pos h1]; exact hexA.1.comp (Fin.cast_injective h1)
    · by_cases h2 : (k : ℕ) = n - 1
      · rw [dif_neg h1, dif_pos h2]; exact hgn1_inj.comp (Fin.cast_injective h2)
      · by_cases h3 : (k : ℕ) = n - 2
        · rw [dif_neg h1, dif_neg h2, dif_pos h3]; exact hfn2_inj.comp (Fin.cast_injective h3)
        · by_cases h4 : (k : ℕ) = n - 3
          · rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]; exact hfn3_inj.comp (Fin.cast_injective h4)
          · rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]; exact ι.injective.comp (hfinj _)
  · rintro ⟨k, hkmem⟩ ⟨l, hlmem⟩ hkl
    dsimp only at hkl ⊢
    have hk1 : k ≠ n := Nat.ne_of_lt (Nat.lt_of_lt_of_le hkl hlmem.2)
    by_cases hl1 : l = n
    · subst l
      by_cases hk2 : k = n - 1
      · subst k
        rw [dif_neg hk1, dif_pos rfl, dif_pos rfl]
        simp only [Fin.cast_refl, Function.comp_id]
        exact disjoint_two_leaf_graphs ι hxy hap_qx.symm hap_qy.symm
          hqx_x hqx_y hqy_x hqy_y (hx_ne _) (hy_ne _) (hx_ne _) (hy_ne _)
          hx_ne hy_ne hdis_AB hgn1' hexA'
      · by_cases hk3 : k = n - 2
        · subst k
          rw [dif_neg hk1, dif_neg hk2, dif_pos rfl, dif_pos rfl, hc2]
          simp only [Fin.cast_refl, Function.comp_id]
          exact disjoint_star_two_leaf ι (Or.inl rfl) hxy hx_ne hy_ne
            (hx_ne _) (hy_ne _) (hx_ne _) (hy_ne _)
            (fun _ => ⟨hA1_not.1, hA1_not.2.2⟩) (fun h => absurd h hxy) hfn2_edge hexA'
        · by_cases hk4 : k = n - 3
          · subst k
            rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_pos rfl, dif_pos rfl, hc3]
            simp only [Fin.cast_refl, Function.comp_id]
            exact disjoint_star_two_leaf ι (Or.inr rfl) hxy hx_ne hy_ne
              (hx_ne _) (hy_ne _) (hx_ne _) (hy_ne _)
              (fun h => absurd h hxy.symm) (fun _ => ⟨hA2_not.1, hA2_not.2.2.1, hA2_not.2.2.2⟩)
              hfn3_edge hexA'
          · rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_neg hk4, dif_pos rfl]
            simp only [Fin.cast_refl, Function.comp_id]
            have hk_lt3 := hsmall_le hkmem.2 hk1 hk2 hk3 hk4
            have hdis := disjoint_map_comp ι
              (hfdisj ⟨k, ⟨hkmem.1, hk_lt3.le.trans hn3_lt.le⟩⟩ ⟨n - 2, hn2_mem⟩ (hk_lt3.trans hn3_lt))
            have hTk : Ts k = T k := by simp [Ts, hk3, hk4]
            have hTA : Ts (n - 2) = A' := by simp [Ts]
            rw [hTk, hTA] at hdis
            refine disjoint_of_adj fun u v h1 h2 => ?_
            rcases hexA.2 u v h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | h3
            · obtain ⟨_, i, _, _, hi, _⟩ := ((T k).map_adj' _ _ _).mp h1; exact hx_ne _ hi
            · obtain ⟨_, _, j, _, _, hj⟩ := ((T k).map_adj' _ _ _).mp h1; exact hx_ne _ hj
            · obtain ⟨_, i, _, _, hi, _⟩ := ((T k).map_adj' _ _ _).mp h1; exact hy_ne _ hi
            · obtain ⟨_, _, j, _, _, hj⟩ := ((T k).map_adj' _ _ _).mp h1; exact hy_ne _ hj
            · exact not_adj_of_disjoint hdis h1 h3
    · by_cases hl2 : l = n - 1
      · subst l
        have hk2 : k ≠ n - 1 := hkl.ne
        by_cases hk3 : k = n - 2
        · subst k
          rw [dif_neg hk1, dif_neg hk2, dif_pos rfl, dif_neg hl1, dif_pos rfl, hc2]
          simp only [Fin.cast_refl, Function.comp_id]
          exact disjoint_star_two_leaf ι (Or.inl rfl) hxy hx_ne hy_ne
            hqx_x hqx_y hqy_x hqy_y
            (fun _ => ⟨hA1_not.2.1, hA1_not.2.2⟩) (fun h => absurd h hxy) hfn2_edge hgn1'
        · by_cases hk4 : k = n - 3
          · subst k
            rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_pos rfl, dif_neg hl1, dif_pos rfl, hc3]
            simp only [Fin.cast_refl, Function.comp_id]
            exact disjoint_star_two_leaf ι (Or.inr rfl) hxy hx_ne hy_ne
              hqx_x hqx_y hqy_x hqy_y
              (fun h => absurd h hxy.symm) (fun _ => ⟨hA2_not.2.1, hA2_not.2.2.1, hA2_not.2.2.2⟩)
              hfn3_edge hgn1'
          · rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_neg hk4, dif_neg hl1, dif_pos rfl]
            simp only [Fin.cast_refl, Function.comp_id]
            have hk_lt3 := hsmall_le hkmem.2 hk1 hk2 hk3 hk4
            have hdis := disjoint_map_comp ι
              (hfdisj ⟨k, ⟨hkmem.1, hk_lt3.le.trans hn3_lt.le⟩⟩ ⟨n - 3, hn3_mem⟩ hk_lt3)
            have hTk : Ts k = T k := by simp [Ts, hk3, hk4]
            have hTB : Ts (n - 3) = B' := by simp [Ts, hn3_ne]
            rw [hTk, hTB] at hdis
            refine disjoint_of_adj fun u v h1 h2 => ?_
            rcases hgn1_edge u v h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | h3
            · obtain ⟨_, i, _, _, hi, _⟩ := ((T k).map_adj' _ _ _).mp h1; exact hx_ne _ hi
            · obtain ⟨_, _, j, _, _, hj⟩ := ((T k).map_adj' _ _ _).mp h1; exact hx_ne _ hj
            · obtain ⟨_, i, _, _, hi, _⟩ := ((T k).map_adj' _ _ _).mp h1; exact hy_ne _ hi
            · obtain ⟨_, _, j, _, _, hj⟩ := ((T k).map_adj' _ _ _).mp h1; exact hy_ne _ hj
            · exact not_adj_of_disjoint hdis h1 h3
      · have hl_le2 : l ≤ n - 2 := by have := hlmem.2; clear * - this hl1 hl2 hn5; omega
        have hk2 : k ≠ n - 1 := Nat.ne_of_lt (hkl.trans_le (hl_le2.trans (by clear * - hn5; omega)))
        by_cases hl3 : l = n - 2
        · subst l
          have hk3 : k ≠ n - 2 := hkl.ne
          by_cases hk4 : k = n - 3
          · subst k
            rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_pos rfl, dif_neg hl1, dif_neg hl2,
              dif_pos rfl, hc2, hc3]
            simp only [Fin.cast_refl, Function.comp_id]
            refine disjoint_of_adj fun u v h1 h2 => ?_
            rcases hfn3_edge u v h1 with ⟨rfl, hvA⟩ | ⟨rfl, huA⟩ <;>
            rcases hfn2_edge _ _ h2 with ⟨h3, _⟩ | ⟨h3, _⟩
            · exact hxy.symm h3
            · exact hA2_not.2.2.2 (h3 ▸ hvA)
            · exact hA2_not.2.2.2 (h3 ▸ huA)
            · exact hxy.symm h3
          · rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_neg hk4, dif_neg hl1, dif_neg hl2,
              dif_pos rfl, hc2]
            simp only [Fin.cast_refl, Function.comp_id]
            refine disjoint_of_adj fun u v h1 h2 => ?_
            obtain ⟨_, a', b', _, rfl, rfl⟩ := ((T k).map_adj' _ u v).mp h1
            rcases hfn2_edge _ _ h2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hx_ne _ h
            · exact hx_ne _ h
        · have hk3 : k ≠ n - 2 := Nat.ne_of_lt (hkl.trans_le hl_le2)
          by_cases hl4 : l = n - 3
          · subst l
            have hk4 : k ≠ n - 3 := hkl.ne
            rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_neg hk4, dif_neg hl1, dif_neg hl2,
              dif_neg hl3, dif_pos rfl, hc3]
            simp only [Fin.cast_refl, Function.comp_id]
            refine disjoint_of_adj fun u v h1 h2 => ?_
            obtain ⟨_, a', b', _, rfl, rfl⟩ := ((T k).map_adj' _ u v).mp h1
            rcases hfn3_edge _ _ h2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hy_ne _ h
            · exact hy_ne _ h
          · have hl_lt3 := hsmall_le hlmem.2 hl1 hl2 hl3 hl4
            have hk4 : k ≠ n - 3 := Nat.ne_of_lt (hkl.trans hl_lt3)
            rw [dif_neg hk1, dif_neg hk2, dif_neg hk3, dif_neg hk4, dif_neg hl1, dif_neg hl2,
              dif_neg hl3, dif_neg hl4]
            have hdis := disjoint_map_comp ι
              (hfdisj ⟨k, ⟨hkmem.1, hkl.le.trans hl_le2⟩⟩ ⟨l, ⟨hlmem.1, hl_le2⟩⟩ hkl)
            have hTk : Ts k = T k := by simp [Ts, hk3, hk4]
            have hTl : Ts l = T l := by simp [Ts, hl3, hl4]
            rw [hTk, hTl] at hdis
            exact hdis

private lemma pack_all_but_two (n : ℕ) :
    ∀ T : (k : ℕ) → SimpleGraph (Fin k),
      (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
      (∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c) →
      IsPacking n (Set.Icc 2 n) T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT hstar
    by_cases hn2 : n < 2
    · exact ⟨fun k => False.elim (by have := k.2; simp only [Set.mem_Icc] at this; omega),
        fun k => False.elim (by have := k.2; simp only [Set.mem_Icc] at this; omega),
        fun k => False.elim (by have := k.2; simp only [Set.mem_Icc] at this; omega)⟩
    push Not at hn2
    have hTn : (T n).IsTree := hT n ⟨hn2, le_rfl⟩
    by_cases hTn_star : ∃ c : Fin n, T n = starGraph c
    · obtain ⟨c, hc⟩ := hTn_star
      obtain ⟨a, b, hab⟩ := hstar
      obtain ⟨f, hfinj, hfdisj⟩ := ih (n - 1) (by omega) T
        (fun k hk => hT k ⟨hk.1, by have := hk.2; omega⟩)
        ⟨a, b, fun k hk ha hb => hab k ⟨hk.1, by have := hk.2; omega⟩ ha hb⟩
      let ι : Fin (n - 1) ↪ Fin n := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
      let x : Fin n := ⟨n - 1, by omega⟩
      have hx_ne : ∀ i : Fin (n - 1), ι i ≠ x := fun i h => by
        have := congrArg Fin.val h; simp [ι, x] at this; omega
      have hcardA : n - 1 ≤ (Finset.univ.erase x).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      obtain ⟨fn, hfn_inj, hfn_edge⟩ :=
        exists_star_emb c x (Finset.univ.erase x) (Finset.notMem_erase _ _) hcardA
      refine ⟨fun k => if hk : (k : ℕ) = n then fn ∘ Fin.cast hk
          else ι ∘ f ⟨k, ⟨k.2.1, by have := k.2.2; omega⟩⟩, ?_, ?_⟩
      · intro k; dsimp only
        by_cases hk : (k : ℕ) = n
        · rw [dif_pos hk]; exact hfn_inj.comp (Fin.cast_injective hk)
        · rw [dif_neg hk]; exact ι.injective.comp (hfinj _)
      · rintro ⟨k, hkmem⟩ ⟨l, hlmem⟩ hkl
        dsimp only at hkl ⊢
        have hk_ne : k ≠ n := by have := hlmem.2; omega
        by_cases hl : l = n
        · subst l
          rw [dif_neg hk_ne, dif_pos rfl, Fin.cast_refl, Function.comp_id, hc]
          refine disjoint_of_adj fun u v h1 h2 => ?_
          obtain ⟨_, a', b', _, rfl, rfl⟩ := ((T k).map_adj' _ u v).mp h1
          rcases hfn_edge _ _ h2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hx_ne _ h
          · exact hx_ne _ h
        · rw [dif_neg hk_ne, dif_neg hl]
          exact disjoint_map_comp ι (hfdisj ⟨k, ⟨hkmem.1, by have := hkmem.2; omega⟩⟩
            ⟨l, ⟨hlmem.1, by have := hlmem.2; omega⟩⟩ hkl)
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨u₁, u₂, p₁, p₂, hu12, hp12, hp1u1, hp1u2, hp2u1, hp2u2, hu1, hu2⟩ :=
        non_star_has_two_leaves hTn (fun c hc => hTn_star ⟨c, hc⟩)
      have hn4 : 4 ≤ n := by
        have hsub : ({u₁, u₂, p₁, p₂} : Finset (Fin n)).card ≤ Fintype.card (Fin n) :=
          Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [hu12, hp1u1.symm, hp2u1.symm]),
          Finset.card_insert_of_notMem (by simp [hp1u2.symm, hp2u2.symm]),
          Finset.card_insert_of_notMem (by simp [hp12]), Finset.card_singleton,
          Fintype.card_fin] at hsub
        exact hsub
      have hTn1 : (T (n - 1)).IsTree := hT (n - 1) ⟨by omega, by omega⟩
      by_cases hTn1_star : ∃ c : Fin (n - 1), T (n - 1) = starGraph c
      · obtain ⟨c, hc⟩ := hTn1_star
        exact pack_case_B hn4 T hT hstar hTn_star hc hp1u1 hu1 (ih (n - 1) (by omega))
      · have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
        obtain ⟨v₁, v₂, q₁, q₂, hv12, hq12, hq1v1, hq1v2, hq2v1, hq2v2, hv1, hv2⟩ :=
          non_star_has_two_leaves hTn1 (fun c hc => hTn1_star ⟨c, hc⟩)
        have hn5 : 5 ≤ n := by
          have hsub : ({v₁, v₂, q₁, q₂} : Finset (Fin (n - 1))).card ≤ Fintype.card (Fin (n - 1)) :=
            Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hv12, hq1v1.symm, hq2v1.symm]),
            Finset.card_insert_of_notMem (by simp [hq1v2.symm, hq2v2.symm]),
            Finset.card_insert_of_notMem (by simp [hq12]), Finset.card_singleton,
            Fintype.card_fin] at hsub
          omega
        have hall_star : ∀ k ∈ Set.Icc 2 (n - 2), ∃ c : Fin k, T k = starGraph c := by
          obtain ⟨a, b, hab⟩ := hstar
          have hna : n = a ∨ n = b := by
            by_contra h; push Not at h; exact hTn_star (hab n ⟨hn2, le_rfl⟩ h.1 h.2)
          have hn1a : n - 1 = a ∨ n - 1 = b := by
            by_contra h; push Not at h; exact hTn1_star (hab (n - 1) ⟨by omega, by omega⟩ h.1 h.2)
          intro k hk
          exact hab k ⟨hk.1, by have := hk.2; omega⟩ (by have := hk.2; omega) (by have := hk.2; omega)
        exact pack_case_C hn5 T hT hall_star hu12 hp12 hp1u1 hp1u2 hp2u1 hp2u2 hu1 hu2
          hv12 hq12 hq1v1 hq1v2 hq2v1 hq2v2 hv1 hv2 (ih (n - 2) (by omega))

end OMA_Erdos743_AllButTwoStars

theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.all_but_two_stars :=
  OMA_Erdos743_AllButTwoStars.pack_all_but_two
