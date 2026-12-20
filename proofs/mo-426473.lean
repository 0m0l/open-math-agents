import OMAStatements.S_mo_426473

namespace OMA.P_mo_426473

open OMA.S_mo_426473

/-! ## Section 1: Finite Graphs, Simple Paths, and Trees -/

section GraphTheory

private lemma reachable_trans {V : Finset ℕ} {adj : ℕ → ℕ → Prop} {u v w : ℕ}
    (h1 : Reachable V adj u v) (h2 : Reachable V adj v w) : Reachable V adj u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hv huv _ ih => exact Reachable.step hu hv huv (ih h2)

private lemma reachable_symm {V : Finset ℕ} {adj : ℕ → ℕ → Prop}
    (hsym : ∀ a b, adj a b → adj b a) {u v : ℕ}
    (h : Reachable V adj u v) : Reachable V adj v u := by
  induction h with
  | refl hu => exact Reachable.refl hu
  | step hu hv huv _ ih =>
    exact reachable_trans ih (Reachable.step hv hu (hsym _ _ huv) (Reachable.refl hu))

private lemma reachable_mono {V : Finset ℕ} {adj₁ adj₂ : ℕ → ℕ → Prop}
    (hsub : ∀ a b, a ∈ V → b ∈ V → adj₁ a b → adj₂ a b) {u v : ℕ}
    (h : Reachable V adj₁ u v) : Reachable V adj₂ u v := by
  induction h with
  | refl hu => exact Reachable.refl hu
  | step hu hv huv _ ih => exact Reachable.step hu hv (hsub _ _ hu hv huv) ih

private lemma removeEdge_symm {adj : ℕ → ℕ → Prop} (hsym : ∀ a b, adj a b → adj b a)
    (x y u v : ℕ) (h : removeEdge adj x y u v) : removeEdge adj x y v u := by
  refine ⟨hsym _ _ h.1, ?_⟩
  intro hEq
  apply h.2
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private lemma removeEdge_swap {adj : ℕ → ℕ → Prop} {a b u v : ℕ}
    (h : removeEdge adj a b u v) : removeEdge adj b a u v := by
  refine ⟨h.1, ?_⟩
  intro hEq
  apply h.2
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- A vertex-simple path in `(V, adj)` represented as a `Nodup` list of vertices. -/
private inductive SimplePath (V : Finset ℕ) (adj : ℕ → ℕ → Prop) : ℕ → ℕ → List ℕ → Prop where
  | single {u : ℕ} (hu : u ∈ V) : SimplePath V adj u u [u]
  | cons {u v w : ℕ} {rest : List ℕ} (hu : u ∈ V) (hv : v ∈ V) (huv : adj u v)
      (hnot : u ∉ v :: rest) (hrest : SimplePath V adj v w (v :: rest)) :
      SimplePath V adj u w (u :: v :: rest)

private lemma simplePath_suffix {V : Finset ℕ} {adj : ℕ → ℕ → Prop} {u v x : ℕ} {p : List ℕ}
    (hp : SimplePath V adj u v p) (hx : x ∈ p) :
    ∃ q : List ℕ, SimplePath V adj x v q ∧ q ⊆ p := by
  induction hp with
  | single hu =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨[_], SimplePath.single hu, List.Subset.refl _⟩
  | cons hu hv huv hnot hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, SimplePath.cons hu hv huv hnot hrest, List.Subset.refl _⟩
    · obtain ⟨q, hq, hsub⟩ := ih hx
      exact ⟨q, hq, fun z hz => List.mem_cons_of_mem _ (hsub hz)⟩

private lemma reachable_to_simplePath {V : Finset ℕ} {adj : ℕ → ℕ → Prop} {u v : ℕ}
    (h : Reachable V adj u v) : ∃ p : List ℕ, SimplePath V adj u v p := by
  induction h with
  | refl hu => exact ⟨[_], SimplePath.single hu⟩
  | @step a b _ hu hv huv _ ih =>
    obtain ⟨p, hp⟩ := ih
    cases hp with
    | single hv' =>
      by_cases heq : a = b
      · subst heq; exact ⟨[a], SimplePath.single hu⟩
      · exact ⟨[a, b], SimplePath.cons hu hv' huv (by simp [heq]) (SimplePath.single hv')⟩
    | @cons _ w _ r hv' hw hvw hnot hrest =>
      by_cases hmem : a ∈ b :: w :: r
      · obtain ⟨q, hq, _⟩ := simplePath_suffix (SimplePath.cons hv' hw hvw hnot hrest) hmem
        exact ⟨q, hq⟩
      · exact ⟨a :: b :: w :: r, SimplePath.cons hu hv' huv hmem (SimplePath.cons hv' hw hvw hnot hrest)⟩

private lemma simplePath_erase_vertex {V : Finset ℕ} {adj : ℕ → ℕ → Prop} {u v a : ℕ} {p : List ℕ}
    (hp : SimplePath V adj u v p) (ha : a ∉ p) :
    Reachable (V.erase a) adj u v := by
  induction hp with
  | single hu =>
    have hne : _ ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    exact Reachable.refl (Finset.mem_erase.mpr ⟨hne, hu⟩)
  | cons hu hv huv _ _ ih =>
    have hne1 : _ ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hne2 : _ ≠ a := fun h => ha (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    have ha' : a ∉ _ :: _ := fun h => ha (List.mem_cons_of_mem _ h)
    exact Reachable.step (Finset.mem_erase.mpr ⟨hne1, hu⟩)
      (Finset.mem_erase.mpr ⟨hne2, hv⟩) huv (ih ha')

/-- Contracting edge `(b₁, b₂)` in `adj` (merging `b₂` into `b₁`) reflects `IsTree`
    provided `b₁` and `b₂` share no common neighbor in `V`. -/
private lemma tree_uncontract_edge {V : Finset ℕ} {adj adj' : ℕ → ℕ → Prop} {b₁ b₂ : ℕ}
    (hsym : ∀ a b, adj a b → adj b a)
    (hsym' : ∀ a b, adj' a b → adj' b a)
    (hirr : ∀ a, ¬ adj a a)
    (hb₁ : b₁ ∈ V) (hb₂ : b₂ ∈ V) (hne : b₁ ≠ b₂) (hadj : adj b₁ b₂)
    (hno_common : ∀ w ∈ V, ¬ (adj b₁ w ∧ adj b₂ w))
    (hadj' : ∀ u ∈ V.erase b₂, ∀ v ∈ V.erase b₂,
      adj' u v ↔ u ≠ v ∧ (adj u v ∨ (u = b₁ ∧ adj b₂ v) ∨ (v = b₁ ∧ adj u b₂)))
    (htree' : IsTree (V.erase b₂) adj') :
    IsTree V adj := by
  let proj : ℕ → ℕ := fun x => if x = b₂ then b₁ else x
  have hproj_mem : ∀ x ∈ V, proj x ∈ V.erase b₂ := by
    intro x hx
    dsimp [proj]
    split_ifs with h
    · exact Finset.mem_erase.mpr ⟨hne, hb₁⟩
    · exact Finset.mem_erase.mpr ⟨h, hx⟩
  have hproj_adj : ∀ {x y}, x ∈ V → y ∈ V → adj x y → proj x ≠ proj y → adj' (proj x) (proj y) := by
    intro x y hx hy hxy hne_p
    rw [hadj' _ (hproj_mem x hx) _ (hproj_mem y hy)]
    refine ⟨hne_p, ?_⟩
    dsimp [proj] at hne_p ⊢
    by_cases h1 : x = b₂ <;> by_cases h2 : y = b₂ <;>
      simp only [h1, h2, if_true, if_false] at hne_p ⊢
    · exact absurd trivial hne_p
    · exact Or.inr (Or.inl ⟨trivial, h1 ▸ hxy⟩)
    · exact Or.inr (Or.inr ⟨trivial, h2 ▸ hxy⟩)
    · exact Or.inl hxy
  have hreach_b₁_b₂ : Reachable V adj b₁ b₂ :=
    Reachable.step hb₁ hb₂ hadj (Reachable.refl hb₂)
  have hreach_b₂_b₁ : Reachable V adj b₂ b₁ :=
    Reachable.step hb₂ hb₁ (hsym _ _ hadj) (Reachable.refl hb₁)
  have hlift : ∀ {u v}, Reachable (V.erase b₂) adj' u v → Reachable V adj u v := by
    intro u v hr
    induction hr with
    | refl hu => exact Reachable.refl (Finset.mem_of_mem_erase hu)
    | step hu hv huv _ ih =>
      have huV : _ ∈ V := Finset.mem_of_mem_erase hu
      have hvV : _ ∈ V := Finset.mem_of_mem_erase hv
      have h' := (hadj' _ hu _ hv).mp huv
      rcases h'.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact Reachable.step huV hvV h1 ih
      · exact reachable_trans hreach_b₁_b₂ (Reachable.step hb₂ hvV h2 ih)
      · exact Reachable.step huV hb₂ h3 (reachable_trans hreach_b₂_b₁ ih)
  refine ⟨⟨b₁, hb₁⟩, ?_, ?_⟩
  · intro u hu v hv
    have hpu : Reachable V adj u (proj u) := by
      dsimp [proj]
      split_ifs with h
      · subst h; exact hreach_b₂_b₁
      · exact Reachable.refl hu
    have hpv : Reachable V adj (proj v) v := by
      dsimp [proj]
      split_ifs with h
      · subst h; exact hreach_b₁_b₂
      · exact Reachable.refl hv
    exact reachable_trans hpu (reachable_trans (hlift (htree'.2.1 _ (hproj_mem u hu) _ (hproj_mem v hv))) hpv)
  · intro u hu v hv huv hloop
    by_cases hcase : (u = b₁ ∧ v = b₂) ∨ (u = b₂ ∧ v = b₁)
    · have hpath : Reachable V (removeEdge adj b₁ b₂) b₁ b₂ := by
        rcases hcase with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
        · subst u v; exact hloop
        · subst u v
          exact reachable_symm (removeEdge_symm hsym b₁ b₂)
            (reachable_mono (fun _ _ _ _ h => removeEdge_swap h) hloop)
      obtain ⟨p, hp⟩ := reachable_to_simplePath hpath
      cases hp with
      | single => exact hne rfl
      | @cons _ w _ rest _ hw h1w hnotb₁ hrest =>
        have hwb₁ : w ≠ b₁ := fun h => hirr b₁ (h ▸ h1w.1)
        have hwb₂ : w ≠ b₂ := fun h => h1w.2 (Or.inl ⟨rfl, h⟩)
        have hw' : w ∈ V.erase b₂ := Finset.mem_erase.mpr ⟨hwb₂, hw⟩
        have hb₁' : b₁ ∈ V.erase b₂ := Finset.mem_erase.mpr ⟨hne, hb₁⟩
        have hadj'_b₁w : adj' b₁ w := (hadj' _ hb₁' _ hw').mpr ⟨hwb₁.symm, Or.inl h1w.1⟩
        have hproj_rest : ∀ {x y q}, SimplePath V (removeEdge adj b₁ b₂) x y q → b₁ ∉ q →
            Reachable (V.erase b₂) (removeEdge adj' b₁ w) (proj x) (proj y) := by
          intro x y q hq hnb
          induction hq with
          | single hx => exact Reachable.refl (hproj_mem _ hx)
          | @cons a c d r hx hy hxy _ _ ih =>
            have ha_ne : a ≠ b₁ := fun h => hnb (h ▸ List.mem_cons_self)
            have hc_ne : c ≠ b₁ := fun h => hnb (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnb' : b₁ ∉ c :: r := fun h => hnb (List.mem_cons_of_mem _ h)
            have hne_p : proj a ≠ proj c := by
              dsimp [proj]
              by_cases h1 : a = b₂ <;> by_cases h2 : c = b₂ <;> simp only [h1, h2, if_true, if_false]
              · subst a c; exact absurd hxy.1 (hirr b₂)
              · exact Ne.symm hc_ne
              · exact ha_ne
              · exact fun h => hirr a (h ▸ hxy.1)
            have hnot_bw : ¬ ((proj a = b₁ ∧ proj c = w) ∨ (proj a = w ∧ proj c = b₁)) := by
              intro hEq
              dsimp [proj] at hEq
              rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ha2 : a = b₂ := by split_ifs at h1 with h; exact h; exact absurd h1 ha_ne
                have hc2 : c = w := by
                  split_ifs at h2 with h
                  · exact absurd h2 hwb₁.symm
                  · exact h2
                exact hno_common w hw ⟨h1w.1, ha2 ▸ hc2 ▸ hxy.1⟩
              · have hc2 : c = b₂ := by split_ifs at h2 with h; exact h; exact absurd h2 hc_ne
                have ha2 : a = w := by
                  split_ifs at h1 with h
                  · exact absurd h1 hwb₁.symm
                  · exact h1
                exact hno_common w hw ⟨h1w.1, hsym _ _ (ha2 ▸ hc2 ▸ hxy.1)⟩
            exact Reachable.step (hproj_mem a hx) (hproj_mem c hy)
              ⟨hproj_adj hx hy hxy.1 hne_p, hnot_bw⟩ (ih hnb')
        have hcontr := hproj_rest hrest hnotb₁
        have hpw : proj w = w := if_neg hwb₂
        have hpb2 : proj b₂ = b₁ := if_pos rfl
        rw [hpw, hpb2] at hcontr
        exact htree'.2.2 b₁ hb₁' w hw' hadj'_b₁w
          (reachable_symm (removeEdge_symm hsym' b₁ w) hcontr)
    · have hne_p : proj u ≠ proj v := by
        intro heq
        dsimp [proj] at heq
        by_cases h1 : u = b₂ <;> by_cases h2 : v = b₂ <;>
          simp only [h1, h2, if_true, if_false] at heq
        · subst u v; exact hirr b₂ huv
        · exact hcase (Or.inr ⟨h1, heq.symm⟩)
        · exact hcase (Or.inl ⟨heq, h2⟩)
        · exact hirr u (heq ▸ huv)
      have huv' : adj' (proj u) (proj v) := hproj_adj hu hv huv hne_p
      have hproj_loop : ∀ {x y}, Reachable V (removeEdge adj u v) x y →
          Reachable (V.erase b₂) (removeEdge adj' (proj u) (proj v)) (proj x) (proj y) := by
        intro x y hr
        induction hr with
        | refl hx => exact Reachable.refl (hproj_mem _ hx)
        | @step a c d hx hy hxy _ ih =>
          by_cases heq : proj a = proj c
          · rw [heq]; exact ih
          · refine Reachable.step (hproj_mem a hx) (hproj_mem c hy) ⟨hproj_adj hx hy hxy.1 heq, ?_⟩ ih
            intro hEq
            have hsame : ∀ {p q}, p ∈ V → q ∈ V → adj p q → ¬ (p = u ∧ q = v) →
                proj p = proj u → proj q = proj v → False := by
              intro p q hp hq hpq hne_pq hpu hqv
              by_cases h1 : p = u
              · subst p
                by_cases h2 : q = v
                · exact hne_pq ⟨rfl, h2⟩
                · dsimp [proj] at hqv
                  by_cases hqb : q = b₂ <;> by_cases hvb : v = b₂ <;>
                    simp only [hqb, hvb, if_true, if_false] at hqv
                  · exact h2 (hqb.trans hvb.symm)
                  · exact hno_common u hp ⟨hsym _ _ (hqv ▸ huv), hsym _ _ (hqb ▸ hpq)⟩
                  · exact hno_common u hp ⟨hsym _ _ (hqv.symm ▸ hpq), hsym _ _ (hvb ▸ huv)⟩
                  · exact h2 hqv
              · by_cases h2 : q = v
                · subst q
                  dsimp [proj] at hpu
                  by_cases hpb : p = b₂ <;> by_cases hub : u = b₂ <;>
                    simp only [hpb, hub, if_true, if_false] at hpu
                  · exact h1 (hpb.trans hub.symm)
                  · exact hno_common v hq ⟨hpu ▸ huv, hpb ▸ hpq⟩
                  · exact hno_common v hq ⟨hpu.symm ▸ hpq, hub ▸ huv⟩
                  · exact h1 hpu
                · have hu1 : proj u = b₁ := by
                    dsimp [proj] at hpu ⊢
                    by_cases hpb : p = b₂ <;> by_cases hub : u = b₂ <;>
                      simp only [hpb, hub, if_true, if_false] at hpu ⊢
                    · exact hpu.symm
                    · exact absurd hpu h1
                  have hv1 : proj v = b₁ := by
                    dsimp [proj] at hqv ⊢
                    by_cases hqb : q = b₂ <;> by_cases hvb : v = b₂ <;>
                      simp only [hqb, hvb, if_true, if_false] at hqv ⊢
                    · exact hqv.symm
                    · exact absurd hqv h2
                  exact hne_p (hu1.trans hv1.symm)
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hsame hx hy hxy.1 (fun h => hxy.2 (Or.inl h)) h1 h2
            · exact hsame hy hx (hsym _ _ hxy.1) (fun ⟨h1', h2'⟩ => hxy.2 (Or.inr ⟨h2', h1'⟩)) h2 h1
      exact htree'.2.2 _ (hproj_mem u hu) _ (hproj_mem v hv) huv' (hproj_loop hloop)

/-- Contracting an edge `(b₁, b₂)` of a finite tree `(V, adj)` preserves `IsTree`. -/
private lemma tree_contract_edge {V : Finset ℕ} {adj adj' : ℕ → ℕ → Prop} {b₁ b₂ : ℕ}
    (hsym : ∀ a b, adj a b → adj b a)
    (hsym' : ∀ a b, adj' a b → adj' b a)
    (hb₁ : b₁ ∈ V) (hb₂ : b₂ ∈ V) (hne : b₁ ≠ b₂) (hadj : adj b₁ b₂)
    (hadj' : ∀ u ∈ V.erase b₂, ∀ v ∈ V.erase b₂,
      adj' u v ↔ u ≠ v ∧ (adj u v ∨ (u = b₁ ∧ adj b₂ v) ∨ (v = b₁ ∧ adj u b₂)))
    (htree : IsTree V adj) :
    IsTree (V.erase b₂) adj' := by
  let proj : ℕ → ℕ := fun x => if x = b₂ then b₁ else x
  have hproj_mem : ∀ x ∈ V, proj x ∈ V.erase b₂ := by
    intro x hx
    dsimp [proj]
    split_ifs with h
    · exact Finset.mem_erase.mpr ⟨hne, hb₁⟩
    · exact Finset.mem_erase.mpr ⟨h, hx⟩
  have hproj_adj : ∀ {x y}, x ∈ V → y ∈ V → adj x y → proj x ≠ proj y → adj' (proj x) (proj y) := by
    intro x y hx hy hxy hne_p
    rw [hadj' _ (hproj_mem x hx) _ (hproj_mem y hy)]
    refine ⟨hne_p, ?_⟩
    dsimp [proj] at hne_p ⊢
    by_cases h1 : x = b₂ <;> by_cases h2 : y = b₂ <;>
      simp only [h1, h2, if_true, if_false] at hne_p ⊢
    · exact absurd trivial hne_p
    · exact Or.inr (Or.inl ⟨trivial, h1 ▸ hxy⟩)
    · exact Or.inr (Or.inr ⟨trivial, h2 ▸ hxy⟩)
    · exact Or.inl hxy
  have hproj_reach : ∀ {x y}, Reachable V adj x y → Reachable (V.erase b₂) adj' (proj x) (proj y) := by
    intro x y hr
    induction hr with
    | refl hx => exact Reachable.refl (hproj_mem _ hx)
    | @step a c _ hx hy hxy _ ih =>
      by_cases heq : proj a = proj c
      · rw [heq]; exact ih
      · exact Reachable.step (hproj_mem a hx) (hproj_mem c hy) (hproj_adj hx hy hxy heq) ih
  have hbridge_b2 : ∀ v ∈ V.erase b₂, b₁ ≠ v → adj b₂ v →
      ¬ Reachable (V.erase b₂) (removeEdge adj' b₁ v) b₁ v := by
    intro v hv hne_v hb2v hloop
    have hvV : v ∈ V := Finset.mem_of_mem_erase hv
    have hv_ne2 : v ≠ b₂ := (Finset.mem_erase.mp hv).1
    have hlift : ∀ {x y}, Reachable (V.erase b₂) (removeEdge adj' b₁ v) x y →
        Reachable V (removeEdge adj b₂ v) x y := by
      intro x y hr
      induction hr with
      | refl hx => exact Reachable.refl (Finset.mem_of_mem_erase hx)
      | @step a c d hx hy hxy _ ih =>
        have haV : a ∈ V := Finset.mem_of_mem_erase hx
        have hcV : c ∈ V := Finset.mem_of_mem_erase hy
        have ha_ne2 : a ≠ b₂ := (Finset.mem_erase.mp hx).1
        have hc_ne2 : c ≠ b₂ := (Finset.mem_erase.mp hy).1
        have hstep_b1b2 : removeEdge adj b₂ v b₁ b₂ := by
          refine ⟨hadj, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hne h1
          · exact hne_v h1
        have hstep_b2b1 : removeEdge adj b₂ v b₂ b₁ := removeEdge_symm hsym b₂ v b₁ b₂ hstep_b1b2
        rcases ((hadj' a hx c hy).mp hxy.1).2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · refine Reachable.step haV hcV ⟨h1, ?_⟩ ih
          rintro (⟨hEq, _⟩ | ⟨_, hEq⟩)
          · exact ha_ne2 hEq
          · exact hc_ne2 hEq
        · have hc_nev : c ≠ v := fun h => hxy.2 (Or.inl ⟨rfl, h⟩)
          refine Reachable.step hb₁ hb₂ hstep_b1b2 (Reachable.step hb₂ hcV ⟨h2, ?_⟩ ih)
          rintro (⟨_, hEq⟩ | ⟨hEq, _⟩)
          · exact hc_nev hEq
          · exact hv_ne2 hEq.symm
        · have ha_nev : a ≠ v := fun h => hxy.2 (Or.inr ⟨h, rfl⟩)
          refine Reachable.step haV hb₂ ⟨h3, ?_⟩ (Reachable.step hb₂ hb₁ hstep_b2b1 ih)
          rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
          · exact ha_ne2 hEq
          · exact ha_nev hEq
    have hstep_b2b1 : removeEdge adj b₂ v b₂ b₁ := by
      refine ⟨hsym _ _ hadj, ?_⟩
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hne_v h2
      · exact hv_ne2 h1.symm
    exact htree.2.2 b₂ hb₂ v hvV hb2v (Reachable.step hb₂ hb₁ hstep_b2b1 (hlift hloop))
  refine ⟨⟨b₁, Finset.mem_erase.mpr ⟨hne, hb₁⟩⟩, ?_, ?_⟩
  · intro u hu v hv
    have hr := hproj_reach (htree.2.1 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
    have hpu : proj u = u := if_neg (Finset.mem_erase.mp hu).1
    have hpv : proj v = v := if_neg (Finset.mem_erase.mp hv).1
    rwa [hpu, hpv] at hr
  · intro u hu v hv huv' hloop
    obtain ⟨huv_ne, hcases⟩ := (hadj' u hu v hv).mp huv'
    rcases hcases with huv | ⟨rfl, hb2v⟩ | ⟨rfl, hub2⟩
    · have huV : u ∈ V := Finset.mem_of_mem_erase hu
      have hvV : v ∈ V := Finset.mem_of_mem_erase hv
      have hu_ne2 : u ≠ b₂ := (Finset.mem_erase.mp hu).1
      have hv_ne2 : v ≠ b₂ := (Finset.mem_erase.mp hv).1
      have hlift : ∀ {x y}, Reachable (V.erase b₂) (removeEdge adj' u v) x y →
          Reachable V (removeEdge adj u v) x y := by
        intro x y hr
        induction hr with
        | refl hx => exact Reachable.refl (Finset.mem_of_mem_erase hx)
        | @step a c d hx hy hxy _ ih =>
          have haV : a ∈ V := Finset.mem_of_mem_erase hx
          have hcV : c ∈ V := Finset.mem_of_mem_erase hy
          have hstep_b1b2 : removeEdge adj u v b₁ b₂ := by
            refine ⟨hadj, ?_⟩
            rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · exact hv_ne2 h2.symm
            · exact hu_ne2 h2.symm
          have hstep_b2b1 : removeEdge adj u v b₂ b₁ := removeEdge_symm hsym u v b₁ b₂ hstep_b1b2
          rcases ((hadj' a hx c hy).mp hxy.1).2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
          · exact Reachable.step haV hcV ⟨h1, hxy.2⟩ ih
          · refine Reachable.step hb₁ hb₂ hstep_b1b2 (Reachable.step hb₂ hcV ⟨h2, ?_⟩ ih)
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hu_ne2 h1.symm
            · exact hv_ne2 h1.symm
          · refine Reachable.step haV hb₂ ⟨h3, ?_⟩ (Reachable.step hb₂ hb₁ hstep_b2b1 ih)
            rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · exact hv_ne2 h2.symm
            · exact hu_ne2 h2.symm
      exact htree.2.2 u huV v hvV huv (hlift hloop)
    · exact hbridge_b2 v hv huv_ne hb2v hloop
    · exact hbridge_b2 u hu huv_ne.symm (hsym _ _ hub2)
        (reachable_symm (removeEdge_symm hsym' v u)
          (reachable_mono (fun _ _ _ _ h => removeEdge_swap h) hloop))

end GraphTheory

/-! ## Section 2: Cyclic Rotations, Adjacency, and Planar Splicing -/

section CyclicList

private lemma cyclicRot_refl (L : List Port) : CyclicRot L L :=
  ⟨[], L, rfl, by simp⟩

private lemma cyclicRot_symm {L₁ L₂ : List Port} (h : CyclicRot L₁ L₂) : CyclicRot L₂ L₁ := by
  rcases h with ⟨a, b, rfl, rfl⟩
  exact ⟨b, a, rfl, rfl⟩

private lemma cyclicRot_trans {L₁ L₂ L₃ : List Port}
    (h1 : CyclicRot L₁ L₂) (h2 : CyclicRot L₂ L₃) : CyclicRot L₁ L₃ := by
  rcases h1 with ⟨a, b, rfl, rfl⟩
  rcases h2 with ⟨c, d, hEq, rfl⟩
  rcases List.append_eq_append_iff.mp hEq with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact ⟨m, d ++ b, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · exact ⟨a ++ c, m, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma cyclicRot_mem_iff {L₁ L₂ : List Port} (h : CyclicRot L₁ L₂) {x : Port} :
    x ∈ L₁ ↔ x ∈ L₂ := by
  rcases h with ⟨a, b, rfl, rfl⟩
  simp [or_comm]

private lemma cyclicRot_nodup_iff {L₁ L₂ : List Port} (h : CyclicRot L₁ L₂) :
    L₁.Nodup ↔ L₂.Nodup := by
  rcases h with ⟨a, b, rfl, rfl⟩
  simp only [List.nodup_append, and_left_comm]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, fun x hx y hy => h3 y hy x hx ∘ Eq.symm⟩
  · exact ⟨h1, h2, fun x hx y hy => h3 y hy x hx ∘ Eq.symm⟩

private lemma cyclicRot_length {L₁ L₂ : List Port} (h : CyclicRot L₁ L₂) :
    L₁.length = L₂.length := by
  rcases h with ⟨a, b, rfl, rfl⟩
  simp [Nat.add_comm]

private lemma rotate_to_head {L : List Port} {x : Port} (hx : x ∈ L) :
    ∃ rest : List Port, CyclicRot L (x :: rest) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  exact ⟨b ++ a, ⟨a, x :: b, rfl, rfl⟩⟩

private lemma cyclicAdj_of_cyclicRot {L₁ L₂ : List Port} {p q : Port}
    (hrot : CyclicRot L₁ L₂) (hadj : CyclicAdj L₁ p q) : CyclicAdj L₂ p q := by
  rcases hadj with ⟨L', h1, rest, rfl⟩
  exact ⟨p :: q :: rest, cyclicRot_trans (cyclicRot_symm hrot) h1, rest, rfl⟩

private lemma cyclicAdj_map {L : List Port} {p q : Port} (f : Port → Port)
    (h : CyclicAdj L p q) : CyclicAdj (L.map f) (f p) (f q) := by
  rcases h with ⟨_, ⟨a, b, rfl, h2⟩, rest, rfl⟩
  refine ⟨f p :: f q :: rest.map f, ⟨a.map f, b.map f, by simp, ?_⟩, rest.map f, rfl⟩
  rw [← List.map_append, ← h2]
  rfl

private lemma cyclicAdj_map_reflect {L : List Port} {p q : Port} (f : Port → Port)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (hp : p ∈ L) (hq : q ∈ L) (h : CyclicAdj (L.map f) (f p) (f q)) :
    CyclicAdj L p q := by
  rcases h with ⟨_, ⟨a', b', h1, h2⟩, rest', rfl⟩
  let a := L.take a'.length
  let b := L.drop a'.length
  have hab : L = a ++ b := (List.take_append_drop _ _).symm
  have ha' : a.map f = a' := by
    have hmap := congrArg (List.take a'.length) h1
    rw [List.take_left, ← List.map_take] at hmap
    exact hmap
  have hb' : b.map f = b' := by
    have hmap := congrArg (List.drop a'.length) h1
    rw [List.drop_left, ← List.map_drop] at hmap
    exact hmap
  have hba : (b ++ a).map f = f p :: f q :: rest' := by
    rw [List.map_append, hb', ha', h2]
  cases hba_l : b ++ a with
  | nil => rw [hba_l] at hba; simp at hba
  | cons x t =>
    cases t with
    | nil => rw [hba_l] at hba; simp at hba
    | cons y rest =>
      rw [hba_l] at hba
      simp only [List.map_cons, List.cons.injEq] at hba
      have hx_mem : x ∈ L := by
        rw [hab]
        have : x ∈ b ++ a := by rw [hba_l]; exact List.mem_cons_self
        simpa [or_comm] using this
      have hy_mem : y ∈ L := by
        rw [hab]
        have : y ∈ b ++ a := by rw [hba_l]; exact List.mem_cons_of_mem _ List.mem_cons_self
        simpa [or_comm] using this
      have hxp : x = p := hinj x hx_mem p hp hba.1
      have hyq : y = q := hinj y hy_mem q hq hba.2.1
      subst hxp hyq
      exact ⟨x :: y :: rest, ⟨a, b, hab, hba_l.symm⟩, rest, rfl⟩

/-- Characterize `CyclicAdj L p q` via list decomposition when `L.Nodup`. -/
private lemma cyclicAdj_of_cons_split {x : Port} {rest : List Port} {p q : Port}
    (hadj : CyclicAdj (x :: rest) p q) :
    (p = x ∧ ∃ r, rest = q :: r) ∨
    (q = x ∧ ∃ r, rest = r ++ [p]) ∨
    (∃ u v, rest = u ++ p :: q :: v) := by
  rcases hadj with ⟨_, ⟨a, b, h1, h2⟩, r, rfl⟩
  cases a with
  | nil =>
    simp only [List.nil_append, List.append_nil] at h1 h2
    rw [← h1] at h2
    cases rest with
    | nil => simp at h2
    | cons y ys =>
      simp only [List.cons.injEq] at h2
      exact Or.inl ⟨h2.1, ys, by rw [h2.2.1]⟩
  | cons a₀ a' =>
    simp only [List.cons_append, List.cons.injEq] at h1
    rcases h1 with ⟨rfl, hrest⟩
    cases b with
    | nil =>
      simp only [List.append_nil] at hrest
      simp only [List.nil_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, h2'⟩
      cases a' with
      | nil => simp at h2'
      | cons y ys =>
        simp only [List.cons.injEq] at h2'
        exact Or.inl ⟨rfl, ys, by rw [hrest, h2'.1]⟩
    | cons b₀ b' =>
      cases b' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl, _⟩
        exact Or.inr (Or.inl ⟨rfl, a', by rw [hrest]⟩)
      | cons b₁ b'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl, _⟩
        exact Or.inr (Or.inr ⟨a', b'', by rw [hrest]⟩)

/-- Splicing joins a port immediately before `x` in `L₁` with a port immediately after `y` in `L₂`. -/
private lemma cyclicAdj_splice_join {L₁ L₂ rest₁ rest₂ : List Port} {x y p q : Port}
    (hrot₁ : CyclicRot L₁ (x :: rest₁)) (hrot₂ : CyclicRot L₂ (y :: rest₂))
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hpx : p ≠ x) (hqy : q ≠ y)
    (hadj₁ : CyclicAdj L₁ p x) (hadj₂ : CyclicAdj L₂ y q) :
    CyclicAdj (rest₁ ++ rest₂) p q := by
  have hnd₁' := (cyclicRot_nodup_iff hrot₁).mp hnd₁
  have hnd₂' := (cyclicRot_nodup_iff hrot₂).mp hnd₂
  have h1 := cyclicAdj_of_cons_split (cyclicAdj_of_cyclicRot hrot₁ hadj₁)
  have h2 := cyclicAdj_of_cons_split (cyclicAdj_of_cyclicRot hrot₂ hadj₂)
  have hrest₁ : ∃ r₁, rest₁ = r₁ ++ [p] := by
    rcases h1 with ⟨rfl, _⟩ | ⟨_, r₁, hr₁⟩ | ⟨u, v, hr₁⟩
    · exact absurd rfl hpx
    · exact ⟨r₁, hr₁⟩
    · exfalso
      have hxm : x ∈ rest₁ := by rw [hr₁]; simp
      exact (List.nodup_cons.mp hnd₁').1 hxm
  have hrest₂ : ∃ r₂, rest₂ = q :: r₂ := by
    rcases h2 with ⟨_, r₂, hr₂⟩ | ⟨rfl, _⟩ | ⟨u, v, hr₂⟩
    · exact ⟨r₂, hr₂⟩
    · exact absurd rfl hqy
    · exfalso
      have hym : y ∈ rest₂ := by rw [hr₂]; simp
      exact (List.nodup_cons.mp hnd₂').1 hym
  rcases hrest₁ with ⟨r₁, hr₁⟩
  rcases hrest₂ with ⟨r₂, hr₂⟩
  rw [hr₁, hr₂]
  exact ⟨p :: q :: (r₂ ++ r₁),
    ⟨r₁, p :: q :: r₂, by simp [List.append_assoc], by simp⟩,
    r₂ ++ r₁, rfl⟩

/-- Reflecting `CyclicAdj` across a non-empty planar splice `rest₁ ++ rest₂`. -/
private lemma cyclicAdj_splice_reflect {L₁ L₂ rest₁ rest₂ : List Port} {x y p q : Port}
    (hrot₁ : CyclicRot L₁ (x :: rest₁)) (hrot₂ : CyclicRot L₂ (y :: rest₂))
    (hne₁ : rest₁ ≠ []) (hne₂ : rest₂ ≠ [])
    (hadj : CyclicAdj (rest₁ ++ rest₂) p q) :
    (p ∈ rest₁ ∧ q ∈ rest₁ ∧ CyclicAdj L₁ p q) ∨
    (p ∈ rest₂ ∧ q ∈ rest₂ ∧ CyclicAdj L₂ p q) ∨
    (p ∈ rest₁ ∧ q ∈ rest₂ ∧ CyclicAdj L₁ p x ∧ CyclicAdj L₂ y q) ∨
    (p ∈ rest₂ ∧ q ∈ rest₁ ∧ CyclicAdj L₂ p y ∧ CyclicAdj L₁ x q) := by
  have hcons_adj_in : ∀ (L r : List Port) (z a b : Port), CyclicRot L (z :: r) →
      (∃ u v, r = u ++ a :: b :: v) → CyclicAdj L a b := by
    intro L r z a b hrot ⟨u, v, hr⟩
    refine cyclicAdj_of_cyclicRot (cyclicRot_symm hrot) ?_
    rw [hr]
    exact ⟨a :: b :: (v ++ z :: u),
      ⟨z :: u, a :: b :: v, by simp, by simp⟩,
      v ++ z :: u, rfl⟩
  have hlast_adj : ∀ (L r : List Port) (z a : Port), CyclicRot L (z :: r) →
      (∃ u, r = u ++ [a]) → CyclicAdj L a z := by
    intro L r z a hrot ⟨u, hr⟩
    refine cyclicAdj_of_cyclicRot (cyclicRot_symm hrot) ?_
    rw [hr]
    exact ⟨a :: z :: u, ⟨z :: u, [a], by simp, by simp⟩, u, rfl⟩
  have hhead_adj : ∀ (L r : List Port) (z b : Port), CyclicRot L (z :: r) →
      (∃ v, r = b :: v) → CyclicAdj L z b := by
    intro L r z b hrot ⟨v, hr⟩
    refine cyclicAdj_of_cyclicRot (cyclicRot_symm hrot) ?_
    rw [hr]
    exact ⟨z :: b :: v, cyclicRot_refl _, v, rfl⟩
  rcases hadj with ⟨_, ⟨a, b, h1, h2⟩, rest, rfl⟩
  rcases List.append_eq_append_iff.mp h1 with ⟨m, rfl, hbm⟩ | ⟨m, hrm, rfl⟩
  · cases b with
    | nil =>
      simp only [List.append_nil] at hbm
      simp only [List.nil_append] at h2
      subst hbm
      cases h1' : rest₁ with
      | nil => exact absurd h1' hne₁
      | cons r₀ r' =>
        rw [h1'] at h2
        cases r' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at h2
          cases h2' : rest₂ with
          | nil => exact absurd h2' hne₂
          | cons s₀ s' =>
            rw [h2'] at h2
            simp only [List.cons.injEq] at h2
            rcases h2 with ⟨hp_eq, hq_eq, _⟩
            subst p q
            exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp,
              hlast_adj L₁ rest₁ x r₀ hrot₁ ⟨[], by simp [h1']⟩,
              hhead_adj L₂ rest₂ y s₀ hrot₂ ⟨s', h2'⟩⟩))
        | cons r₁ r'' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          rcases h2 with ⟨hp_eq, hq_eq, _⟩
          subst p q
          exact Or.inl ⟨by simp, by simp,
            hcons_adj_in L₁ rest₁ x r₀ r₁ hrot₁ ⟨[], r'', h1'⟩⟩
    | cons b₀ b' =>
      cases b' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        rcases h2 with ⟨hp_eq, h2'⟩
        subst p
        cases h1' : rest₁ with
        | nil => exact absurd h1' hne₁
        | cons r₀ r' =>
          rw [h1'] at h2'
          simp only [List.cons_append, List.cons.injEq] at h2'
          rcases h2' with ⟨hq_eq, _⟩
          subst q
          exact Or.inr (Or.inr (Or.inr ⟨by rw [hbm]; simp, by simp,
            hlast_adj L₂ rest₂ y b₀ hrot₂ ⟨m, hbm⟩,
            hhead_adj L₁ rest₁ x r₀ hrot₁ ⟨r', h1'⟩⟩))
      | cons b₁ b'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨hp_eq, hq_eq, _⟩
        subst p q
        exact Or.inr (Or.inl ⟨by rw [hbm]; simp, by rw [hbm]; simp,
          hcons_adj_in L₂ rest₂ y b₀ b₁ hrot₂ ⟨m, b'', hbm⟩⟩)
  · cases m with
    | nil =>
      simp only [List.append_nil] at hrm
      simp only [List.nil_append] at h2
      subst a
      cases h2' : rest₂ with
      | nil => exact absurd h2' hne₂
      | cons s₀ s' =>
        rw [h2'] at h2
        cases s' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at h2
          cases h1' : rest₁ with
          | nil => exact absurd h1' hne₁
          | cons r₀ r' =>
            rw [h1'] at h2
            simp only [List.cons.injEq] at h2
            rcases h2 with ⟨hp_eq, hq_eq, _⟩
            subst p q
            exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp,
              hlast_adj L₂ rest₂ y s₀ hrot₂ ⟨[], by simp [h2']⟩,
              hhead_adj L₁ rest₁ x r₀ hrot₁ ⟨r', h1'⟩⟩))
        | cons s₁ s'' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          rcases h2 with ⟨hp_eq, hq_eq, _⟩
          subst p q
          exact Or.inr (Or.inl ⟨by simp, by simp,
            hcons_adj_in L₂ rest₂ y s₀ s₁ hrot₂ ⟨[], s'', h2'⟩⟩)
    | cons m₀ m' =>
      cases m' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at h2
        cases h2' : rest₂ with
        | nil => exact absurd h2' hne₂
        | cons s₀ s' =>
          rw [h2'] at h2
          simp only [List.cons_append, List.cons.injEq] at h2
          rcases h2 with ⟨hp_eq, hq_eq, _⟩
          subst p q
          exact Or.inr (Or.inr (Or.inl ⟨by rw [hrm]; simp, by simp,
            hlast_adj L₁ rest₁ x m₀ hrot₁ ⟨a, hrm⟩,
            hhead_adj L₂ rest₂ y s₀ hrot₂ ⟨s', h2'⟩⟩))
      | cons m₁ m'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨hp_eq, hq_eq, _⟩
        subst p q
        exact Or.inl ⟨by rw [hrm]; simp, by rw [hrm]; simp,
          hcons_adj_in L₁ rest₁ x m₀ m₁ hrot₁ ⟨a, m'', hrm⟩⟩

end CyclicList

/-! ## Section 3: Part 1 — Soundness of Planar and Non-Planar Sequentialization -/

section Soundness

private lemma switchingAdj_symm (C : ProofCircuit) (σ : ℕ → Bool) (u v : ℕ)
    (h : switchingAdj C σ u v) : switchingAdj C σ v u := by
  rcases h with h1 | h2 | h3
  · exact Or.inl (C.boxEdge_symm _ _ h1)
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

private lemma switchingAdj_irrefl (C : ProofCircuit) (σ : ℕ → Bool) (u : ℕ) :
    ¬ switchingAdj C σ u u := by
  rintro (h1 | ⟨hu, hsw, h2⟩ | ⟨hu, hsw, h2⟩)
  · exact C.boxEdge_irrefl u h1
  · have hend := C.sw_endpoints u hu hsw
    rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact hend.2.2.2.1 h.symm
    · exact hend.2.2.2.2.1 h.symm
    · exact hend.2.2.2.2.2.1 h.symm
  · have hend := C.sw_endpoints u hu hsw
    rcases h2 with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact hend.2.2.2.1 h.symm
    · exact hend.2.2.2.2.1 h.symm
    · exact hend.2.2.2.2.2.1 h.symm

private lemma isSequential_planar_to_nonplanar (C : ProofCircuit)
    (h : IsSequential true C) : IsSequential false C := by
  induction h with
  | single hcard hboxes => exact IsSequential.single hcard hboxes
  | step hstep _ ih =>
    refine IsSequential.step ?_ ih
    rcases hstep with ⟨b₁, b₂, hcut⟩ | ⟨s, b, habs⟩
    · left
      exact ⟨b₁, b₂, hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1,
        hcut.2.2.2.2.2.1, fun h => by simp at h⟩
    · right
      exact ⟨s, b, habs.1, habs.2.1, habs.2.2.1, habs.2.2.2.1, habs.2.2.2.2.1,
        habs.2.2.2.2.2.1, habs.2.2.2.2.2.2.1, habs.2.2.2.2.2.2.2.1, habs.2.2.2.2.2.2.2.2.1,
        habs.2.2.2.2.2.2.2.2.2.1, habs.2.2.2.2.2.2.2.2.2.2.1, habs.2.2.2.2.2.2.2.2.2.2.2.1,
        habs.2.2.2.2.2.2.2.2.2.2.2.2.1, fun h => by simp at h⟩

private lemma cutStep_reflects_dr {C C' : ProofCircuit} {b₁ b₂ : ℕ}
    (hcut : IsCutStep false C C' b₁ b₂) (hdr' : IsDRNet C') : IsDRNet C := by
  rcases hcut with ⟨hedge, hno_box, hnodes, hisSw, hsw_end, hbox', _⟩
  obtain ⟨hb₁, hb₂, hb₁_box, hb₂_box⟩ := C.boxEdge_mem b₁ b₂ hedge
  have hne : b₁ ≠ b₂ := fun h => C.boxEdge_irrefl b₁ (h ▸ hedge)
  intro σ
  have hno_common : ∀ w ∈ C.nodes, ¬ (switchingAdj C σ b₁ w ∧ switchingAdj C σ b₂ w) := by
    intro w hw ⟨h1, h2⟩
    by_cases hw_sw : C.isSwitch w = true
    · have hw_ne : w ≠ b₂ := fun h => by rw [h, hb₂_box] at hw_sw; simp at hw_sw
      have hw' : w ∈ C'.nodes := by rw [hnodes]; exact Finset.mem_erase.mpr ⟨hw_ne, hw⟩
      have hw_sw' : C'.isSwitch w = true := by rw [hisSw w hw']; exact hw_sw
      have hend' := C'.sw_endpoints w hw' hw_sw'
      have hmap := hsw_end w hw' hw_sw'
      have hb1_sw : b₁ = C.prin w ∨ (σ w = false ∧ b₁ = C.auxL w) ∨ (σ w = true ∧ b₁ = C.auxR w) := by
        rcases h1 with hb | ⟨_, hsw, _⟩ | ⟨_, _, h⟩
        · exact absurd (C.boxEdge_mem _ _ hb).2.2.2 (by rw [hw_sw]; decide)
        · rw [hb₁_box] at hsw; simp at hsw
        · exact h
      have hb2_sw : b₂ = C.prin w ∨ (σ w = false ∧ b₂ = C.auxL w) ∨ (σ w = true ∧ b₂ = C.auxR w) := by
        rcases h2 with hb | ⟨_, hsw, _⟩ | ⟨_, _, h⟩
        · exact absurd (C.boxEdge_mem _ _ hb).2.2.2 (by rw [hw_sw]; decide)
        · rw [hb₂_box] at hsw; simp at hsw
        · exact h
      rcases hb1_sw with h1p | ⟨hσ1, h1l⟩ | ⟨hσ1, h1r⟩ <;>
      rcases hb2_sw with h2p | ⟨hσ2, h2l⟩ | ⟨hσ2, h2r⟩
      · exact hne (h1p.trans h2p.symm)
      · exact hend'.2.2.2.2.2.2.1 (by rw [hmap.1, hmap.2.1, ← h1p, ← h2l, if_neg hne, if_pos rfl])
      · exact hend'.2.2.2.2.2.2.2 (by rw [hmap.1, hmap.2.2, ← h1p, ← h2r, if_neg hne, if_pos rfl])
      · exact hend'.2.2.2.2.2.2.1 (by rw [hmap.1, hmap.2.1, ← h2p, ← h1l, if_pos rfl, if_neg hne])
      · exact hne (h1l.trans h2l.symm)
      · rw [hσ1] at hσ2; simp at hσ2
      · exact hend'.2.2.2.2.2.2.2 (by rw [hmap.1, hmap.2.2, ← h2p, ← h1r, if_pos rfl, if_neg hne])
      · rw [hσ1] at hσ2; simp at hσ2
      · exact hne (h1r.trans h2r.symm)
    · have hw_box : C.isSwitch w = false := Bool.eq_false_iff.mpr hw_sw
      have h1b : C.boxEdge b₁ w := by
        rcases h1 with hb | ⟨_, hsw, _⟩ | ⟨_, hsw, _⟩
        · exact hb
        · rw [hb₁_box] at hsw; simp at hsw
        · rw [hw_box] at hsw; simp at hsw
      have h2b : C.boxEdge b₂ w := by
        rcases h2 with hb | ⟨_, hsw, _⟩ | ⟨_, hsw, _⟩
        · exact hb
        · rw [hb₂_box] at hsw; simp at hsw
        · rw [hw_box] at hsw; simp at hsw
      exact hno_box w ⟨h1b, h2b⟩
  have hadj'_iff : ∀ u ∈ C.nodes.erase b₂, ∀ v ∈ C.nodes.erase b₂,
      switchingAdj C' σ u v ↔ u ≠ v ∧
        (switchingAdj C σ u v ∨ (u = b₁ ∧ switchingAdj C σ b₂ v) ∨ (v = b₁ ∧ switchingAdj C σ u b₂)) := by
    intro u hu v hv
    have hu' : u ∈ C'.nodes := hnodes ▸ hu
    have hv' : v ∈ C'.nodes := hnodes ▸ hv
    have hu_ne : u ≠ b₂ := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ b₂ := (Finset.mem_erase.mp hv).1
    have huC : u ∈ C.nodes := Finset.mem_of_mem_erase hu
    have hvC : v ∈ C.nodes := Finset.mem_of_mem_erase hv
    constructor
    · intro h
      have huv_ne : u ≠ v := fun heq => switchingAdj_irrefl C' σ u (heq ▸ h)
      refine ⟨huv_ne, ?_⟩
      rcases h with hb | ⟨_, hsw, hdir⟩ | ⟨_, hsw, hdir⟩
      · rcases ((hbox' u v).mp hb).2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl ⟨rfl, Or.inl h2⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl h3⟩)
      · have hmap := hsw_end u hu' hsw
        have hswC : C.isSwitch u = true := (hisSw u hu').symm.trans hsw
        rcases hdir with h1 | ⟨hσ, h1⟩ | ⟨hσ, h1⟩
        · rw [hmap.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hswC, Or.inl hEq.symm⟩)⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨huC, hswC, Or.inl h1⟩))
        · rw [hmap.2.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inl ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inl ⟨hσ, h1⟩)⟩))
        · rw [hmap.2.2] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inr ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inr ⟨hσ, h1⟩)⟩))
      · have hmap := hsw_end v hv' hsw
        have hswC : C.isSwitch v = true := (hisSw v hv').symm.trans hsw
        rcases hdir with h1 | ⟨hσ, h1⟩ | ⟨hσ, h1⟩
        · rw [hmap.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hswC, Or.inl hEq.symm⟩)⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hvC, hswC, Or.inl h1⟩))
        · rw [hmap.2.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inl ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inl ⟨hσ, h1⟩)⟩))
        · rw [hmap.2.2] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inr ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inr ⟨hσ, h1⟩)⟩))
    · rintro ⟨huv_ne, h⟩
      rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · rcases h1 with hb | ⟨_, hsw, hdir⟩ | ⟨_, hsw, hdir⟩
        · exact Or.inl ((hbox' u v).mpr ⟨hu', hv', huv_ne, Or.inl hb⟩)
        · have hsw' : C'.isSwitch u = true := (hisSw u hu').trans hsw
          have hmap := hsw_end u hu' hsw'
          refine Or.inr (Or.inl ⟨hu', hsw', ?_⟩)
          rcases hdir with rfl | ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
          · exact Or.inl (by rw [hmap.1, if_neg hv_ne])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_neg hv_ne]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_neg hv_ne]⟩)
        · have hsw' : C'.isSwitch v = true := (hisSw v hv').trans hsw
          have hmap := hsw_end v hv' hsw'
          refine Or.inr (Or.inr ⟨hv', hsw', ?_⟩)
          rcases hdir with rfl | ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
          · exact Or.inl (by rw [hmap.1, if_neg hu_ne])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_neg hu_ne]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_neg hu_ne]⟩)
      · rcases h2 with hb | ⟨_, hsw, _⟩ | ⟨_, hsw, hdir⟩
        · exact Or.inl ((hbox' u v).mpr ⟨hu', hv', huv_ne, Or.inr (Or.inl ⟨rfl, hb⟩)⟩)
        · rw [hb₂_box] at hsw; simp at hsw
        · have hsw' : C'.isSwitch v = true := (hisSw v hv').trans hsw
          have hmap := hsw_end v hv' hsw'
          refine Or.inr (Or.inr ⟨hv', hsw', ?_⟩)
          rcases hdir with hEq | ⟨hσ, hEq⟩ | ⟨hσ, hEq⟩
          · exact Or.inl (by rw [hmap.1, if_pos hEq.symm])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_pos hEq.symm]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_pos hEq.symm]⟩)
      · rcases h3 with hb | ⟨_, hsw, hdir⟩ | ⟨_, hsw, _⟩
        · exact Or.inl ((hbox' u v).mpr ⟨hu', hv', huv_ne, Or.inr (Or.inr ⟨rfl, hb⟩)⟩)
        · have hsw' : C'.isSwitch u = true := (hisSw u hu').trans hsw
          have hmap := hsw_end u hu' hsw'
          refine Or.inr (Or.inl ⟨hu', hsw', ?_⟩)
          rcases hdir with hEq | ⟨hσ, hEq⟩ | ⟨hσ, hEq⟩
          · exact Or.inl (by rw [hmap.1, if_pos hEq.symm])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_pos hEq.symm]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_pos hEq.symm]⟩)
        · rw [hb₂_box] at hsw; simp at hsw
  have htree' := hdr' σ
  rw [hnodes] at htree'
  exact tree_uncontract_edge (switchingAdj_symm C σ) (switchingAdj_symm C' σ)
    (switchingAdj_irrefl C σ) hb₁ hb₂ hne (Or.inl hedge) hno_common hadj'_iff htree'

private lemma swAbsorbStep_reflects_dr {C C' : ProofCircuit} {s b : ℕ}
    (habs : IsSwAbsorbStep false C C' s b) (hdr' : IsDRNet C') : IsDRNet C := by
  rcases habs with ⟨hs, hs_sw, hb, hb_box, hL, hR, hpb, hp_box, hnbp, hnodes, hisSw, hsw_end, hbox', _⟩
  let p := C.prin s
  have hbs : b ≠ s := fun h => by rw [h, hs_sw] at hb_box; simp at hb_box
  intro σ
  have hadj_bs : switchingAdj C σ b s := by
    refine Or.inr (Or.inr ⟨hs, hs_sw, ?_⟩)
    cases hσ : σ s
    · exact Or.inr (Or.inl ⟨rfl, hL.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, hR.symm⟩)
  have hno_common : ∀ w ∈ C.nodes, ¬ (switchingAdj C σ b w ∧ switchingAdj C σ s w) := by
    intro w hw ⟨h1, h2⟩
    by_cases hwp : w = p
    · subst hwp; exact hnbp σ h1
    · by_cases hw_sw : C.isSwitch w = true
      · have hw_ne : w ≠ s := fun h => switchingAdj_irrefl C σ s (h ▸ h2)
        have hw' : w ∈ C'.nodes := by rw [hnodes]; exact Finset.mem_erase.mpr ⟨hw_ne, hw⟩
        have hw_sw' : C'.isSwitch w = true := by rw [hisSw w hw']; exact hw_sw
        have hend' := C'.sw_endpoints w hw' hw_sw'
        have hmap := hsw_end w hw' hw_sw'
        have hb_sw : b = C.prin w ∨ (σ w = false ∧ b = C.auxL w) ∨ (σ w = true ∧ b = C.auxR w) := by
          rcases h1 with hbe | ⟨_, hsw, _⟩ | ⟨_, _, h⟩
          · exact absurd (C.boxEdge_mem _ _ hbe).2.2.2 (by rw [hw_sw]; decide)
          · rw [hb_box] at hsw; simp at hsw
          · exact h
        have hs_sw_dir : s = C.prin w ∨ (σ w = false ∧ s = C.auxL w) ∨ (σ w = true ∧ s = C.auxR w) := by
          rcases h2 with hbe | ⟨_, _, hdir⟩ | ⟨_, _, h⟩
          · exact absurd (C.boxEdge_mem _ _ hbe).2.2.1 (by rw [hs_sw]; decide)
          · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hwp
            · rw [hL, hb_box] at hw_sw; simp at hw_sw
            · rw [hR, hb_box] at hw_sw; simp at hw_sw
          · exact h
        rcases hb_sw with h1p | ⟨hσ1, h1l⟩ | ⟨hσ1, h1r⟩ <;>
        rcases hs_sw_dir with h2p | ⟨hσ2, h2l⟩ | ⟨hσ2, h2r⟩
        · exact hbs (h1p.trans h2p.symm)
        · exact hend'.2.2.2.2.2.2.1 (by rw [hmap.1, hmap.2.1, ← h1p, ← h2l, if_neg hbs, if_pos rfl])
        · exact hend'.2.2.2.2.2.2.2 (by rw [hmap.1, hmap.2.2, ← h1p, ← h2r, if_neg hbs, if_pos rfl])
        · exact hend'.2.2.2.2.2.2.1 (by rw [hmap.1, hmap.2.1, ← h2p, ← h1l, if_pos rfl, if_neg hbs])
        · exact hbs (h1l.trans h2l.symm)
        · rw [hσ1] at hσ2; simp at hσ2
        · exact hend'.2.2.2.2.2.2.2 (by rw [hmap.1, hmap.2.2, ← h2p, ← h1r, if_pos rfl, if_neg hbs])
        · rw [hσ1] at hσ2; simp at hσ2
        · exact hbs (h1r.trans h2r.symm)
      · have hw_box : C.isSwitch w = false := Bool.eq_false_iff.mpr hw_sw
        rcases h2 with hbe | ⟨_, _, hdir⟩ | ⟨_, hsw, _⟩
        · exact absurd (C.boxEdge_mem _ _ hbe).2.2.1 (by rw [hs_sw]; decide)
        · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hwp rfl
          · exact switchingAdj_irrefl C σ b (hL ▸ h1)
          · exact switchingAdj_irrefl C σ b (hR ▸ h1)
        · rw [hw_box] at hsw; simp at hsw
  have hadj'_iff : ∀ u ∈ C.nodes.erase s, ∀ v ∈ C.nodes.erase s,
      switchingAdj C' σ u v ↔ u ≠ v ∧
        (switchingAdj C σ u v ∨ (u = b ∧ switchingAdj C σ s v) ∨ (v = b ∧ switchingAdj C σ u s)) := by
    intro u hu v hv
    have hu' : u ∈ C'.nodes := hnodes ▸ hu
    have hv' : v ∈ C'.nodes := hnodes ▸ hv
    have hu_ne : u ≠ s := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ s := (Finset.mem_erase.mp hv).1
    have huC : u ∈ C.nodes := Finset.mem_of_mem_erase hu
    have hvC : v ∈ C.nodes := Finset.mem_of_mem_erase hv
    constructor
    · intro h
      have huv_ne : u ≠ v := fun heq => switchingAdj_irrefl C' σ u (heq ▸ h)
      refine ⟨huv_ne, ?_⟩
      rcases h with hbe | ⟨_, hsw, hdir⟩ | ⟨_, hsw, hdir⟩
      · rcases ((hbox' u v).mp hbe).2.2 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨hs, hs_sw, Or.inl rfl⟩)⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨hs, hs_sw, Or.inl rfl⟩)⟩)
      · have hmap := hsw_end u hu' hsw
        have hswC : C.isSwitch u = true := (hisSw u hu').symm.trans hsw
        rcases hdir with h1 | ⟨hσ, h1⟩ | ⟨hσ, h1⟩
        · rw [hmap.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hswC, Or.inl hEq.symm⟩)⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨huC, hswC, Or.inl h1⟩))
        · rw [hmap.2.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inl ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inl ⟨hσ, h1⟩)⟩))
        · rw [hmap.2.2] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inr ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inl ⟨huC, hswC, Or.inr (Or.inr ⟨hσ, h1⟩)⟩))
      · have hmap := hsw_end v hv' hsw
        have hswC : C.isSwitch v = true := (hisSw v hv').symm.trans hsw
        rcases hdir with h1 | ⟨hσ, h1⟩ | ⟨hσ, h1⟩
        · rw [hmap.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hswC, Or.inl hEq.symm⟩)⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hvC, hswC, Or.inl h1⟩))
        · rw [hmap.2.1] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inl ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inl ⟨hσ, h1⟩)⟩))
        · rw [hmap.2.2] at h1
          split_ifs at h1 with hEq
          · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inr ⟨hσ, hEq.symm⟩)⟩)⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hvC, hswC, Or.inr (Or.inr ⟨hσ, h1⟩)⟩))
    · rintro ⟨huv_ne, h⟩
      rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · rcases h1 with hbe | ⟨_, hsw, hdir⟩ | ⟨_, hsw, hdir⟩
        · exact Or.inl ((hbox' u v).mpr ⟨hu', hv', Or.inl hbe⟩)
        · have hsw' : C'.isSwitch u = true := (hisSw u hu').trans hsw
          have hmap := hsw_end u hu' hsw'
          refine Or.inr (Or.inl ⟨hu', hsw', ?_⟩)
          rcases hdir with rfl | ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
          · exact Or.inl (by rw [hmap.1, if_neg hv_ne])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_neg hv_ne]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_neg hv_ne]⟩)
        · have hsw' : C'.isSwitch v = true := (hisSw v hv').trans hsw
          have hmap := hsw_end v hv' hsw'
          refine Or.inr (Or.inr ⟨hv', hsw', ?_⟩)
          rcases hdir with rfl | ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
          · exact Or.inl (by rw [hmap.1, if_neg hu_ne])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_neg hu_ne]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_neg hu_ne]⟩)
      · rcases h2 with hbe | ⟨_, _, hdir⟩ | ⟨_, hsw, hdir⟩
        · exact absurd (C.boxEdge_mem _ _ hbe).2.2.1 (by rw [hs_sw]; decide)
        · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl ((hbox' u (C.prin s)).mpr ⟨hu', hv', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
          · exact absurd hL.symm huv_ne
          · exact absurd hR.symm huv_ne
        · have hsw' : C'.isSwitch v = true := (hisSw v hv').trans hsw
          have hmap := hsw_end v hv' hsw'
          refine Or.inr (Or.inr ⟨hv', hsw', ?_⟩)
          rcases hdir with hEq | ⟨hσ, hEq⟩ | ⟨hσ, hEq⟩
          · exact Or.inl (by rw [hmap.1, if_pos hEq.symm])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_pos hEq.symm]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_pos hEq.symm]⟩)
      · rcases h3 with hbe | ⟨_, hsw, hdir⟩ | ⟨_, _, hdir⟩
        · exact absurd (C.boxEdge_mem _ _ hbe).2.2.2 (by rw [hs_sw]; decide)
        · have hsw' : C'.isSwitch u = true := (hisSw u hu').trans hsw
          have hmap := hsw_end u hu' hsw'
          refine Or.inr (Or.inl ⟨hu', hsw', ?_⟩)
          rcases hdir with hEq | ⟨hσ, hEq⟩ | ⟨hσ, hEq⟩
          · exact Or.inl (by rw [hmap.1, if_pos hEq.symm])
          · exact Or.inr (Or.inl ⟨hσ, by rw [hmap.2.1, if_pos hEq.symm]⟩)
          · exact Or.inr (Or.inr ⟨hσ, by rw [hmap.2.2, if_pos hEq.symm]⟩)
        · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl ((hbox' (C.prin s) v).mpr ⟨hu', hv', Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
          · exact absurd hL huv_ne
          · exact absurd hR huv_ne
  have htree' := hdr' σ
  rw [hnodes] at htree'
  exact tree_uncontract_edge (switchingAdj_symm C σ) (switchingAdj_symm C' σ)
    (switchingAdj_irrefl C σ) hb hs hbs hadj_bs hno_common hadj'_iff htree'

private lemma isSequential_sound (C : ProofCircuit) (h : IsSequential false C) : IsDRNet C := by
  induction h with
  | single hcard hboxes =>
    intro σ
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
    refine ⟨⟨v₀, by rw [hv₀]; simp⟩, ?_, ?_⟩
    · intro u hu v hv
      rw [hv₀, Finset.mem_singleton] at hu hv
      subst hu hv
      exact Reachable.refl (by rw [hv₀]; simp)
    · intro u hu v hv huv _
      rw [hv₀, Finset.mem_singleton] at hu hv
      subst u v
      exact switchingAdj_irrefl _ σ v₀ huv
  | step hstep _ ih =>
    rcases hstep with ⟨b₁, b₂, hcut⟩ | ⟨s, b, habs⟩
    · exact cutStep_reflects_dr hcut ih
    · exact swAbsorbStep_reflects_dr habs ih

end Soundness

/-! ## Section 4: Cut Construction and Part 2 — Switching-Free Completeness -/

section CutAndSwitchingFree

/-- Construct the planar box-cut reduction merging `b₂` into `b₁` along `C.boxEdge b₁ b₂`
    in any Danos–Regnier net `C`. -/
private lemma mkCutCircuit {C : ProofCircuit} {b₁ b₂ : ℕ}
    (hdr : IsDRNet C) (hedge : C.boxEdge b₁ b₂) :
    ∃ C' : ProofCircuit, IsCutStep true C C' b₁ b₂ ∧ IsDRNet C' := by
  obtain ⟨hb₁, hb₂, hb₁_box, hb₂_box⟩ := C.boxEdge_mem b₁ b₂ hedge
  have hne : b₁ ≠ b₂ := fun h => C.boxEdge_irrefl b₁ (h ▸ hedge)
  have hno_box : ∀ w, ¬ (C.boxEdge b₁ w ∧ C.boxEdge b₂ w) := by
    intro w ⟨h1, h2⟩
    have hw : w ∈ C.nodes := (C.boxEdge_mem b₁ w h1).2.1
    have hw_ne1 : w ≠ b₁ := fun h => C.boxEdge_irrefl b₁ (h ▸ h1)
    have hw_ne2 : w ≠ b₂ := fun h => C.boxEdge_irrefl b₂ (h ▸ h2)
    have hstep1 : removeEdge (switchingAdj C (fun _ => false)) b₁ b₂ b₁ w := by
      refine ⟨Or.inl h1, ?_⟩
      rintro (⟨_, hEq⟩ | ⟨hEq, _⟩)
      · exact hw_ne2 hEq
      · exact hne hEq
    have hstep2 : removeEdge (switchingAdj C (fun _ => false)) b₁ b₂ w b₂ := by
      refine ⟨Or.inl (C.boxEdge_symm _ _ h2), ?_⟩
      rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
      · exact hw_ne1 hEq
      · exact hw_ne2 hEq
    exact (hdr (fun _ => false)).2.2 b₁ hb₁ b₂ hb₂ (Or.inl hedge)
      (Reachable.step hb₁ hw hstep1 (Reachable.step hw hb₂ hstep2 (Reachable.refl hb₂)))
  obtain ⟨rest₁, hrot₁⟩ := rotate_to_head ((C.boundary_boxW b₁ hb₁ hb₁_box b₂).mpr hedge)
  obtain ⟨rest₂, hrot₂⟩ := rotate_to_head
    ((C.boundary_boxW b₂ hb₂ hb₂_box b₁).mpr (C.boxEdge_symm _ _ hedge))
  have hnd₁ : (Port.boxW b₂ :: rest₁).Nodup :=
    (cyclicRot_nodup_iff hrot₁).mp (C.boundary_nodup b₁ hb₁ hb₁_box)
  have hnd₂ : (Port.boxW b₁ :: rest₂).Nodup :=
    (cyclicRot_nodup_iff hrot₂).mp (C.boundary_nodup b₂ hb₂ hb₂_box)
  have hmem₁ : ∀ p, p ∈ rest₁ ↔ p ∈ C.boundary b₁ ∧ p ≠ Port.boxW b₂ := by
    intro p
    constructor
    · intro hp
      refine ⟨(cyclicRot_mem_iff hrot₁).mpr (List.mem_cons_of_mem _ hp), ?_⟩
      rintro rfl
      exact (List.nodup_cons.mp hnd₁).1 hp
    · rintro ⟨hp, hpne⟩
      have h := (cyclicRot_mem_iff hrot₁).mp hp
      simp only [List.mem_cons] at h
      exact h.resolve_left hpne
  have hmem₂ : ∀ p, p ∈ rest₂ ↔ p ∈ C.boundary b₂ ∧ p ≠ Port.boxW b₁ := by
    intro p
    constructor
    · intro hp
      refine ⟨(cyclicRot_mem_iff hrot₂).mpr (List.mem_cons_of_mem _ hp), ?_⟩
      rintro rfl
      exact (List.nodup_cons.mp hnd₂).1 hp
    · rintro ⟨hp, hpne⟩
      have h := (cyclicRot_mem_iff hrot₂).mp hp
      simp only [List.mem_cons] at h
      exact h.resolve_left hpne
  have hdisj : ∀ p ∈ rest₁, p ∉ rest₂ := by
    intro p hp1 hp2
    have h1 := (hmem₁ p).mp hp1
    have h2 := (hmem₂ p).mp hp2
    obtain ⟨w, rfl⟩ := C.boundary_disjoint b₁ hb₁ hb₁_box b₂ hb₂ hb₂_box hne p h1.1 h2.1
    exact hno_box w ⟨(C.boundary_boxW b₁ hb₁ hb₁_box w).mp h1.1,
      (C.boundary_boxW b₂ hb₂ hb₂_box w).mp h2.1⟩
  have hno_sw_tri : ∀ s ∈ C.nodes, C.isSwitch s = true → ∀ σ : ℕ → Bool,
      ¬ (switchingAdj C σ s b₁ ∧ switchingAdj C σ s b₂) := by
    intro s hs hs_sw σ ⟨h1, h2⟩
    have hs_ne1 : s ≠ b₁ := fun h => by rw [h, hb₁_box] at hs_sw; simp at hs_sw
    have hs_ne2 : s ≠ b₂ := fun h => by rw [h, hb₂_box] at hs_sw; simp at hs_sw
    have hstep1 : removeEdge (switchingAdj C σ) b₁ b₂ b₁ s := by
      refine ⟨switchingAdj_symm C σ _ _ h1, ?_⟩
      rintro (⟨_, hEq⟩ | ⟨hEq, _⟩)
      · exact hs_ne2 hEq
      · exact hne hEq
    have hstep2 : removeEdge (switchingAdj C σ) b₁ b₂ s b₂ := by
      refine ⟨h2, ?_⟩
      rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
      · exact hs_ne1 hEq
      · exact hs_ne2 hEq
    exact (hdr σ).2.2 b₁ hb₁ b₂ hb₂ (Or.inl hedge)
      (Reachable.step hb₁ hs hstep1 (Reachable.step hs hb₂ hstep2 (Reachable.refl hb₂)))
  let boxEdge' : ℕ → ℕ → Prop := fun u v =>
    u ∈ C.nodes.erase b₂ ∧ v ∈ C.nodes.erase b₂ ∧ u ≠ v ∧
    (C.boxEdge u v ∨ (u = b₁ ∧ C.boxEdge b₂ v) ∨ (v = b₁ ∧ C.boxEdge u b₂))
  let C' : ProofCircuit := {
    nodes := C.nodes.erase b₂
    isSwitch := C.isSwitch
    prin := fun s => if C.prin s = b₂ then b₁ else C.prin s
    auxL := fun s => if C.auxL s = b₂ then b₁ else C.auxL s
    auxR := fun s => if C.auxR s = b₂ then b₁ else C.auxR s
    boxEdge := boxEdge'
    boundary := fun c => if c = b₁ then rest₁ ++ rest₂ else (C.boundary c).map (renameBoxPort b₁ b₂)
    boxEdge_symm := by
      rintro u v ⟨hu, hv, huv, h⟩
      refine ⟨hv, hu, huv.symm, ?_⟩
      rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact Or.inl (C.boxEdge_symm _ _ h1)
      · exact Or.inr (Or.inr ⟨rfl, C.boxEdge_symm _ _ h2⟩)
      · exact Or.inr (Or.inl ⟨rfl, C.boxEdge_symm _ _ h3⟩)
    boxEdge_irrefl := by rintro u ⟨_, _, hne', _⟩; exact hne' rfl
    boxEdge_mem := by
      rintro u v ⟨hu, hv, _, h⟩
      refine ⟨hu, hv, ?_, ?_⟩
      · rcases h with h1 | ⟨rfl, _⟩ | ⟨_, h3⟩
        · exact (C.boxEdge_mem _ _ h1).2.2.1
        · exact hb₁_box
        · exact (C.boxEdge_mem _ _ h3).2.2.1
      · rcases h with h1 | ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact (C.boxEdge_mem _ _ h1).2.2.2
        · exact (C.boxEdge_mem _ _ h2).2.2.2
        · exact hb₁_box
    sw_endpoints := by
      intro s hs hs_sw
      have hsC : s ∈ C.nodes := Finset.mem_of_mem_erase hs
      have hend := C.sw_endpoints s hsC hs_sw
      have hs_ne1 : s ≠ b₁ := fun h => by rw [h, hb₁_box] at hs_sw; simp at hs_sw
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · split_ifs with h
        · exact Finset.mem_erase.mpr ⟨hne, hb₁⟩
        · exact Finset.mem_erase.mpr ⟨h, hend.1⟩
      · split_ifs with h
        · exact Finset.mem_erase.mpr ⟨hne, hb₁⟩
        · exact Finset.mem_erase.mpr ⟨h, hend.2.1⟩
      · split_ifs with h
        · exact Finset.mem_erase.mpr ⟨hne, hb₁⟩
        · exact Finset.mem_erase.mpr ⟨h, hend.2.2.1⟩
      · split_ifs; exact hs_ne1.symm; exact hend.2.2.2.1
      · split_ifs; exact hs_ne1.symm; exact hend.2.2.2.2.1
      · split_ifs; exact hs_ne1.symm; exact hend.2.2.2.2.2.1
      · intro hEq
        by_cases h1 : C.prin s = b₂ <;> by_cases h2 : C.auxL s = b₂ <;>
          simp only [h1, h2, if_true, if_false] at hEq
        · exact hend.2.2.2.2.2.2.1 (h1.trans h2.symm)
        · exact hno_sw_tri s hsC hs_sw (fun _ => false)
            ⟨Or.inr (Or.inl ⟨hsC, hs_sw, Or.inr (Or.inl ⟨rfl, hEq⟩)⟩),
             Or.inr (Or.inl ⟨hsC, hs_sw, Or.inl h1.symm⟩)⟩
        · exact hno_sw_tri s hsC hs_sw (fun _ => false)
            ⟨Or.inr (Or.inl ⟨hsC, hs_sw, Or.inl hEq.symm⟩),
             Or.inr (Or.inl ⟨hsC, hs_sw, Or.inr (Or.inl ⟨rfl, h2.symm⟩)⟩)⟩
        · exact hend.2.2.2.2.2.2.1 hEq
      · intro hEq
        by_cases h1 : C.prin s = b₂ <;> by_cases h2 : C.auxR s = b₂ <;>
          simp only [h1, h2, if_true, if_false] at hEq
        · exact hend.2.2.2.2.2.2.2 (h1.trans h2.symm)
        · exact hno_sw_tri s hsC hs_sw (fun _ => true)
            ⟨Or.inr (Or.inl ⟨hsC, hs_sw, Or.inr (Or.inr ⟨rfl, hEq⟩)⟩),
             Or.inr (Or.inl ⟨hsC, hs_sw, Or.inl h1.symm⟩)⟩
        · exact hno_sw_tri s hsC hs_sw (fun _ => true)
            ⟨Or.inr (Or.inl ⟨hsC, hs_sw, Or.inl hEq.symm⟩),
             Or.inr (Or.inl ⟨hsC, hs_sw, Or.inr (Or.inr ⟨rfl, h2.symm⟩)⟩)⟩
        · exact hend.2.2.2.2.2.2.2 hEq
    boundary_nodup := by
      intro c hc hc_box
      split_ifs with hcb1
      · exact List.nodup_append.mpr ⟨(List.nodup_cons.mp hnd₁).2, (List.nodup_cons.mp hnd₂).2,
          fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
      · have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
        refine List.Nodup.map_on ?_ (C.boundary_nodup c hcC hc_box)
        intro x hx y hy hxy
        cases x <;> cases y <;> simp only [renameBoxPort] at hxy
        all_goals first | exact hxy | (split_ifs at hxy <;> simp at hxy; done) | skip
        rename_i v₁ v₂
        by_cases h1 : v₁ = b₂ <;> by_cases h2 : v₂ = b₂ <;> simp only [h1, h2, if_true, if_false] at hxy
        · subst v₁ v₂; rfl
        · exfalso
          simp only [Port.boxW.injEq] at hxy
          subst v₁ v₂
          exact hno_box c ⟨C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hc_box b₁).mp hy),
            C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hc_box b₂).mp hx)⟩
        · exfalso
          simp only [Port.boxW.injEq] at hxy
          subst v₁ v₂
          exact hno_box c ⟨C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hc_box b₁).mp hx),
            C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hc_box b₂).mp hy)⟩
        · exact hxy
    boundary_boxW := by
      intro c hc hc_box v
      have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
      have hc_ne2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
      split_ifs with hcb1
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_boxW b₁ hb₁ hb₁_box,
          C.boundary_boxW b₂ hb₂ hb₂_box, ne_eq, Port.boxW.injEq, boxEdge']
        constructor
        · rintro (⟨h1, hv2⟩ | ⟨h2, hv1⟩)
          · exact ⟨hc, Finset.mem_erase.mpr ⟨hv2, (C.boxEdge_mem _ _ h1).2.1⟩,
              fun h => C.boxEdge_irrefl b₁ (h ▸ h1), Or.inl h1⟩
          · exact ⟨hc, Finset.mem_erase.mpr ⟨fun h => C.boxEdge_irrefl b₂ (h ▸ h2),
              (C.boxEdge_mem _ _ h2).2.1⟩, Ne.symm hv1, Or.inr (Or.inl ⟨trivial, h2⟩)⟩
        · rintro ⟨_, hv', hne', h1 | ⟨_, h2⟩ | ⟨hvb1, _⟩⟩
          · exact Or.inl ⟨h1, (Finset.mem_erase.mp hv').1⟩
          · exact Or.inr ⟨h2, Ne.symm hne'⟩
          · exact absurd hvb1.symm hne'
      · simp only [List.mem_map, boxEdge']
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | boxW w =>
            simp only [renameBoxPort] at hEq
            have hcw : C.boxEdge c w := (C.boundary_boxW c hcC hc_box w).mp hp
            split_ifs at hEq with hw2
            · subst hw2
              simp only [Port.boxW.injEq] at hEq
              subst hEq
              exact ⟨hc, Finset.mem_erase.mpr ⟨hne, hb₁⟩, hcb1, Or.inr (Or.inr ⟨rfl, hcw⟩)⟩
            · simp only [Port.boxW.injEq] at hEq
              subst hEq
              exact ⟨hc, Finset.mem_erase.mpr ⟨hw2, (C.boxEdge_mem _ _ hcw).2.1⟩,
                fun h => C.boxEdge_irrefl c (h ▸ hcw), Or.inl hcw⟩
          | ext _ | swP _ | swL _ | swR _ => simp [renameBoxPort] at hEq
        · rintro ⟨_, hv', hne', h1 | ⟨hEq, _⟩ | ⟨rfl, h3⟩⟩
          · refine ⟨Port.boxW v, (C.boundary_boxW c hcC hc_box v).mpr h1, ?_⟩
            simp [renameBoxPort, (Finset.mem_erase.mp hv').1]
          · exact absurd hEq hcb1
          · refine ⟨Port.boxW b₂, (C.boundary_boxW c hcC hc_box b₂).mpr h3, ?_⟩
            simp [renameBoxPort]
    boundary_swP := by
      intro s hs hs_sw c hc hc_box
      have hsC : s ∈ C.nodes := Finset.mem_of_mem_erase hs
      have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
      have hc_ne2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
      by_cases hcb1 : c = b₁ <;> by_cases hpb2 : C.prin s = b₂ <;> simp only [hcb1, hpb2, if_true, if_false]
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_swP s hsC hs_sw b₁ hb₁ hb₁_box,
          C.boundary_swP s hsC hs_sw b₂ hb₂ hb₂_box, ne_eq, reduceCtorEq, not_false_eq_true,
          and_true, hpb2, or_true]
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_swP s hsC hs_sw b₁ hb₁ hb₁_box,
          C.boundary_swP s hsC hs_sw b₂ hb₂ hb₂_box, ne_eq, reduceCtorEq, not_false_eq_true,
          and_true, hpb2, or_false]
      · simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | swP s' =>
            simp only [renameBoxPort, Port.swP.injEq] at hEq
            subst s'
            have := (C.boundary_swP s hsC hs_sw c hcC hc_box).mp hp
            exact absurd (hpb2.symm.trans this) hc_ne2.symm
          | boxW w => by_cases hw : w = b₂ <;> simp [renameBoxPort, hw] at hEq
          | ext _ | swL _ | swR _ => simp [renameBoxPort] at hEq
        · intro hEq; exact absurd hEq.symm hcb1
      · simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | swP s' =>
            simp only [renameBoxPort, Port.swP.injEq] at hEq
            subst s'
            exact (C.boundary_swP s hsC hs_sw c hcC hc_box).mp hp
          | boxW w => by_cases hw : w = b₂ <;> simp [renameBoxPort, hw] at hEq
          | ext _ | swL _ | swR _ => simp [renameBoxPort] at hEq
        · intro hEq
          exact ⟨Port.swP s, (C.boundary_swP s hsC hs_sw c hcC hc_box).mpr hEq, rfl⟩
    boundary_swL := by
      intro s hs hs_sw c hc hc_box
      have hsC : s ∈ C.nodes := Finset.mem_of_mem_erase hs
      have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
      have hc_ne2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
      by_cases hcb1 : c = b₁ <;> by_cases hlb2 : C.auxL s = b₂ <;> simp only [hcb1, hlb2, if_true, if_false]
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_swL s hsC hs_sw b₁ hb₁ hb₁_box,
          C.boundary_swL s hsC hs_sw b₂ hb₂ hb₂_box, ne_eq, reduceCtorEq, not_false_eq_true,
          and_true, hlb2, or_true]
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_swL s hsC hs_sw b₁ hb₁ hb₁_box,
          C.boundary_swL s hsC hs_sw b₂ hb₂ hb₂_box, ne_eq, reduceCtorEq, not_false_eq_true,
          and_true, hlb2, or_false]
      · simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | swL s' =>
            simp only [renameBoxPort, Port.swL.injEq] at hEq
            subst s'
            have := (C.boundary_swL s hsC hs_sw c hcC hc_box).mp hp
            exact absurd (hlb2.symm.trans this) hc_ne2.symm
          | boxW w => by_cases hw : w = b₂ <;> simp [renameBoxPort, hw] at hEq
          | ext _ | swP _ | swR _ => simp [renameBoxPort] at hEq
        · intro hEq; exact absurd hEq.symm hcb1
      · simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | swL s' =>
            simp only [renameBoxPort, Port.swL.injEq] at hEq
            subst s'
            exact (C.boundary_swL s hsC hs_sw c hcC hc_box).mp hp
          | boxW w => by_cases hw : w = b₂ <;> simp [renameBoxPort, hw] at hEq
          | ext _ | swP _ | swR _ => simp [renameBoxPort] at hEq
        · intro hEq
          exact ⟨Port.swL s, (C.boundary_swL s hsC hs_sw c hcC hc_box).mpr hEq, rfl⟩
    boundary_swR := by
      intro s hs hs_sw c hc hc_box
      have hsC : s ∈ C.nodes := Finset.mem_of_mem_erase hs
      have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
      have hc_ne2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
      by_cases hcb1 : c = b₁ <;> by_cases hrb2 : C.auxR s = b₂ <;> simp only [hcb1, hrb2, if_true, if_false]
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_swR s hsC hs_sw b₁ hb₁ hb₁_box,
          C.boundary_swR s hsC hs_sw b₂ hb₂ hb₂_box, ne_eq, reduceCtorEq, not_false_eq_true,
          and_true, hrb2, or_true]
      · subst c
        simp only [List.mem_append, hmem₁, hmem₂, C.boundary_swR s hsC hs_sw b₁ hb₁ hb₁_box,
          C.boundary_swR s hsC hs_sw b₂ hb₂ hb₂_box, ne_eq, reduceCtorEq, not_false_eq_true,
          and_true, hrb2, or_false]
      · simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | swR s' =>
            simp only [renameBoxPort, Port.swR.injEq] at hEq
            subst s'
            have := (C.boundary_swR s hsC hs_sw c hcC hc_box).mp hp
            exact absurd (hrb2.symm.trans this) hc_ne2.symm
          | boxW w => by_cases hw : w = b₂ <;> simp [renameBoxPort, hw] at hEq
          | ext _ | swP _ | swL _ => simp [renameBoxPort] at hEq
        · intro hEq; exact absurd hEq.symm hcb1
      · simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, hEq⟩
          cases p with
          | swR s' =>
            simp only [renameBoxPort, Port.swR.injEq] at hEq
            subst s'
            exact (C.boundary_swR s hsC hs_sw c hcC hc_box).mp hp
          | boxW w => by_cases hw : w = b₂ <;> simp [renameBoxPort, hw] at hEq
          | ext _ | swP _ | swL _ => simp [renameBoxPort] at hEq
        · intro hEq
          exact ⟨Port.swR s, (C.boundary_swR s hsC hs_sw c hcC hc_box).mpr hEq, rfl⟩
    boundary_disjoint := by
      intro c₁ hc₁ hc₁_box c₂ hc₂ hc₂_box hne_c p hp₁ hp₂
      have hc₁C : c₁ ∈ C.nodes := Finset.mem_of_mem_erase hc₁
      have hc₂C : c₂ ∈ C.nodes := Finset.mem_of_mem_erase hc₂
      have hc₁_ne2 : c₁ ≠ b₂ := (Finset.mem_erase.mp hc₁).1
      have hc₂_ne2 : c₂ ≠ b₂ := (Finset.mem_erase.mp hc₂).1
      have hmap_nonbox : ∀ {c : ℕ} {q : Port}, q ∈ (C.boundary c).map (renameBoxPort b₁ b₂) →
          (∃ v, q = Port.boxW v) ∨ q ∈ C.boundary c := by
        intro c q hq
        rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
        cases x with
        | boxW v =>
          left
          dsimp [renameBoxPort]
          split_ifs
          · exact ⟨b₁, rfl⟩
          · exact ⟨v, rfl⟩
        | ext _ | swP _ | swL _ | swR _ => right; exact hx
      split_ifs at hp₁ hp₂ with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hne_c
      · subst c₁
        rcases hmap_nonbox hp₂ with hbox | hp₂'
        · exact hbox
        · rcases List.mem_append.mp hp₁ with h | h
          · exact C.boundary_disjoint b₁ hb₁ hb₁_box c₂ hc₂C hc₂_box hne_c p ((hmem₁ p).mp h).1 hp₂'
          · exact C.boundary_disjoint b₂ hb₂ hb₂_box c₂ hc₂C hc₂_box hc₂_ne2.symm p ((hmem₂ p).mp h).1 hp₂'
      · subst c₂
        rcases hmap_nonbox hp₁ with hbox | hp₁'
        · exact hbox
        · rcases List.mem_append.mp hp₂ with h | h
          · exact C.boundary_disjoint c₁ hc₁C hc₁_box b₁ hb₁ hb₁_box hne_c p hp₁' ((hmem₁ p).mp h).1
          · exact C.boundary_disjoint c₁ hc₁C hc₁_box b₂ hb₂ hb₂_box hc₁_ne2 p hp₁' ((hmem₂ p).mp h).1
      · rcases hmap_nonbox hp₁ with hbox | hp₁'
        · exact hbox
        · rcases hmap_nonbox hp₂ with hbox | hp₂'
          · exact hbox
          · exact C.boundary_disjoint c₁ hc₁C hc₁_box c₂ hc₂C hc₂_box hne_c p hp₁' hp₂'
  }
  have hcut : IsCutStep true C C' b₁ b₂ := by
    refine ⟨hedge, hno_box, rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ _ => Iff.rfl, fun _ => ⟨⟨rest₁, rest₂, hrot₁, hrot₂, ?_⟩, ?_⟩⟩
    · simp only [C', if_true]
      exact cyclicRot_refl _
    · intro c _ _ hcne
      simp only [C', if_neg hcne]
  have hdr' : IsDRNet C' := by
    intro σ
    have hadj'_iff : ∀ u ∈ C.nodes.erase b₂, ∀ v ∈ C.nodes.erase b₂,
        switchingAdj C' σ u v ↔ u ≠ v ∧
          (switchingAdj C σ u v ∨ (u = b₁ ∧ switchingAdj C σ b₂ v) ∨ (v = b₁ ∧ switchingAdj C σ u b₂)) := by
      intro u hu v hv
      have hu_ne : u ≠ b₂ := (Finset.mem_erase.mp hu).1
      have hv_ne : v ≠ b₂ := (Finset.mem_erase.mp hv).1
      have huC : u ∈ C.nodes := Finset.mem_of_mem_erase hu
      have hvC : v ∈ C.nodes := Finset.mem_of_mem_erase hv
      constructor
      · intro h
        have huv_ne : u ≠ v := fun heq => switchingAdj_irrefl C' σ u (heq ▸ h)
        refine ⟨huv_ne, ?_⟩
        rcases h with hb | ⟨_, hsw, hdir⟩ | ⟨_, hsw, hdir⟩
        · rcases hb.2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl ⟨rfl, Or.inl h2⟩)
          · exact Or.inr (Or.inr ⟨rfl, Or.inl h3⟩)
        · dsimp [C'] at hdir
          rcases hdir with h1 | ⟨hσ, h1⟩ | ⟨hσ, h1⟩
          · split_ifs at h1 with hEq
            · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hsw, Or.inl hEq.symm⟩)⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨huC, hsw, Or.inl h1⟩))
          · split_ifs at h1 with hEq
            · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hsw, Or.inr (Or.inl ⟨hσ, hEq.symm⟩)⟩)⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨huC, hsw, Or.inr (Or.inl ⟨hσ, h1⟩)⟩))
          · split_ifs at h1 with hEq
            · subst h1; exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨huC, hsw, Or.inr (Or.inr ⟨hσ, hEq.symm⟩)⟩)⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨huC, hsw, Or.inr (Or.inr ⟨hσ, h1⟩)⟩))
        · dsimp [C'] at hdir
          rcases hdir with h1 | ⟨hσ, h1⟩ | ⟨hσ, h1⟩
          · split_ifs at h1 with hEq
            · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hsw, Or.inl hEq.symm⟩)⟩)
            · exact Or.inl (Or.inr (Or.inr ⟨hvC, hsw, Or.inl h1⟩))
          · split_ifs at h1 with hEq
            · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hsw, Or.inr (Or.inl ⟨hσ, hEq.symm⟩)⟩)⟩)
            · exact Or.inl (Or.inr (Or.inr ⟨hvC, hsw, Or.inr (Or.inl ⟨hσ, h1⟩)⟩))
          · split_ifs at h1 with hEq
            · subst h1; exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hvC, hsw, Or.inr (Or.inr ⟨hσ, hEq.symm⟩)⟩)⟩)
            · exact Or.inl (Or.inr (Or.inr ⟨hvC, hsw, Or.inr (Or.inr ⟨hσ, h1⟩)⟩))
      · rintro ⟨huv_ne, h⟩
        rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · rcases h1 with hb | ⟨_, hsw, hdir⟩ | ⟨_, hsw, hdir⟩
          · exact Or.inl ⟨hu, hv, huv_ne, Or.inl hb⟩
          · refine Or.inr (Or.inl ⟨hu, hsw, ?_⟩)
            dsimp [C']
            rcases hdir with rfl | ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
            · exact Or.inl (if_neg hv_ne).symm
            · exact Or.inr (Or.inl ⟨hσ, (if_neg hv_ne).symm⟩)
            · exact Or.inr (Or.inr ⟨hσ, (if_neg hv_ne).symm⟩)
          · refine Or.inr (Or.inr ⟨hv, hsw, ?_⟩)
            dsimp [C']
            rcases hdir with rfl | ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩
            · exact Or.inl (if_neg hu_ne).symm
            · exact Or.inr (Or.inl ⟨hσ, (if_neg hu_ne).symm⟩)
            · exact Or.inr (Or.inr ⟨hσ, (if_neg hu_ne).symm⟩)
        · rcases h2 with hb | ⟨_, hsw, _⟩ | ⟨_, hsw, hdir⟩
          · exact Or.inl ⟨hu, hv, huv_ne, Or.inr (Or.inl ⟨rfl, hb⟩)⟩
          · rw [hb₂_box] at hsw; simp at hsw
          · refine Or.inr (Or.inr ⟨hv, hsw, ?_⟩)
            dsimp [C']
            rcases hdir with hEq | ⟨hσ, hEq⟩ | ⟨hσ, hEq⟩
            · exact Or.inl (if_pos hEq.symm).symm
            · exact Or.inr (Or.inl ⟨hσ, (if_pos hEq.symm).symm⟩)
            · exact Or.inr (Or.inr ⟨hσ, (if_pos hEq.symm).symm⟩)
        · rcases h3 with hb | ⟨_, hsw, hdir⟩ | ⟨_, hsw, _⟩
          · exact Or.inl ⟨hu, hv, huv_ne, Or.inr (Or.inr ⟨rfl, hb⟩)⟩
          · refine Or.inr (Or.inl ⟨hu, hsw, ?_⟩)
            dsimp [C']
            rcases hdir with hEq | ⟨hσ, hEq⟩ | ⟨hσ, hEq⟩
            · exact Or.inl (if_pos hEq.symm).symm
            · exact Or.inr (Or.inl ⟨hσ, (if_pos hEq.symm).symm⟩)
            · exact Or.inr (Or.inr ⟨hσ, (if_pos hEq.symm).symm⟩)
          · rw [hb₂_box] at hsw; simp at hsw
    exact tree_contract_edge (switchingAdj_symm C σ) (switchingAdj_symm C' σ)
      hb₁ hb₂ hne (Or.inl hedge) hadj'_iff (hdr σ)
  exact ⟨C', hcut, hdr'⟩

private lemma switchingFree_complete (C : ProofCircuit)
    (hboxes : ∀ v ∈ C.nodes, C.isSwitch v = false) :
    IsSequential true C ↔ IsDRNet C := by
  constructor
  · intro hseq
    exact isSequential_sound C (isSequential_planar_to_nonplanar C hseq)
  · intro hdr
    induction hcard : C.nodes.card using Nat.strong_induction_on generalizing C with
    | h n ih =>
      have hne : C.nodes.Nonempty := (hdr (fun _ => false)).1
      have hpos : 0 < n := hcard ▸ Finset.card_pos.mpr hne
      by_cases h1 : n = 1
      · exact IsSequential.single (hcard.trans h1) hboxes
      · have hgt : 1 < C.nodes.card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨p, hp⟩ := reachable_to_simplePath ((hdr (fun _ => false)).2.1 x hx y hy)
        cases hp with
        | single => exact absurd rfl hxy
        | @cons _ v _ rest hx' hv huv _ _ =>
          have hedge : C.boxEdge x v := by
            rcases huv with hbe | ⟨_, hsw, _⟩ | ⟨_, hsw, _⟩
            · exact hbe
            · rw [hboxes x hx'] at hsw; simp at hsw
            · rw [hboxes v hv] at hsw; simp at hsw
          obtain ⟨C', hcut, hdr'⟩ := mkCutCircuit hdr hedge
          have hcard' : C'.nodes.card < n := by
            rw [hcut.2.2.1, ← hcard]
            exact Finset.card_erase_lt_of_mem hv
          have hboxes' : ∀ w ∈ C'.nodes, C'.isSwitch w = false := by
            intro w hw
            rw [hcut.2.2.2.1 w hw]
            exact hboxes w (Finset.mem_of_mem_erase (hcut.2.2.1 ▸ hw))
          exact IsSequential.step (Or.inl ⟨x, v, hcut⟩) (ih C'.nodes.card hcard' C' hboxes' hdr' rfl)

end CutAndSwitchingFree

/-! ## Section 5: Part 3 — The BCST Planar Counterexample -/

section Counterexample

/-- The Blute–Cockett–Seely–Trimble planar counterexample (JPAA 1996, Section 2.2, p. 20):
    two sequent boxes `0, 1` and one switching link `2` (`auxL 2 = auxR 2 = 0`, `prin 2 = 1`),
    with `boundary 0 = [swL 2, ext 0, swR 2, ext 1]` trapping `ext 0` and `ext 1` between
    the two auxiliary ports of `2`, and `boundary 1 = [swP 2, ext 2]`. -/
private def bcstNet : ProofCircuit where
  nodes := {0, 1, 2}
  isSwitch := fun v => decide (v = 2)
  prin := fun _ => 1
  auxL := fun _ => 0
  auxR := fun _ => 0
  boxEdge := fun _ _ => False
  boundary := fun b =>
    if b = 0 then [Port.swL 2, Port.ext 0, Port.swR 2, Port.ext 1]
    else if b = 1 then [Port.swP 2, Port.ext 2]
    else []
  boxEdge_symm := fun _ _ h => h
  boxEdge_irrefl := fun _ h => h
  boxEdge_mem := fun _ _ h => h.elim
  sw_endpoints := by
    intro s hs hsw
    have hs2 : s = 2 := by simpa using hsw
    subst hs2
    decide
  boundary_nodup := by
    intro b hb hbox
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  boundary_boxW := by
    intro b hb hbox v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simp
    · simp
    · simp at hbox
  boundary_swP := by
    intro s hs hsw b hb hbox
    have hs2 : s = 2 := by simpa using hsw
    subst hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp
  boundary_swL := by
    intro s hs hsw b hb hbox
    have hs2 : s = 2 := by simpa using hsw
    subst hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp
  boundary_swR := by
    intro s hs hsw b hb hbox
    have hs2 : s = 2 := by simpa using hsw
    subst hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp
  boundary_disjoint := by
    intro b₁ hb₁ hbox₁ b₂ hb₂ hbox₂ hne p hp₁ hp₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
    rcases hb₁ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals try (simp at hbox₁)
    all_goals try (simp at hbox₂)
    · simp at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl | rfl <;> simp at hp₂
    · simp at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> simp at hp₂

private def bcstAfterAbsorb : ProofCircuit where
  nodes := {0, 1}
  isSwitch := fun _ => false
  prin := fun _ => 0
  auxL := fun _ => 0
  auxR := fun _ => 0
  boxEdge := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  boundary := fun b =>
    if b = 0 then [Port.boxW 1, Port.ext 0, Port.ext 1]
    else if b = 1 then [Port.boxW 0, Port.ext 2]
    else []
  boxEdge_symm := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  boxEdge_irrefl := by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp at h
  boxEdge_mem := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  sw_endpoints := by intro s _ hsw; simp at hsw
  boundary_nodup := by
    intro b hb _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide
  boundary_boxW := by
    intro b hb _ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp
  boundary_swP := by intro s _ hsw; simp at hsw
  boundary_swL := by intro s _ hsw; simp at hsw
  boundary_swR := by intro s _ hsw; simp at hsw
  boundary_disjoint := by
    intro b₁ hb₁ _ b₂ hb₂ _ hne p hp₁ hp₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
    · exact absurd rfl hne
    · simp at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl <;> simp at hp₂
    · simp at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> simp at hp₂
    · exact absurd rfl hne

private def bcstFinal : ProofCircuit where
  nodes := {0}
  isSwitch := fun _ => false
  prin := fun _ => 0
  auxL := fun _ => 0
  auxR := fun _ => 0
  boxEdge := fun _ _ => False
  boundary := fun _ => [Port.ext 0, Port.ext 1, Port.ext 2]
  boxEdge_symm := fun _ _ h => h
  boxEdge_irrefl := fun _ h => h
  boxEdge_mem := fun _ _ h => h.elim
  sw_endpoints := by intro s _ hsw; simp at hsw
  boundary_nodup := by intro _ _ _; decide
  boundary_boxW := by intro _ _ _ _; simp
  boundary_swP := by intro s _ hsw; simp at hsw
  boundary_swL := by intro s _ hsw; simp at hsw
  boundary_swR := by intro s _ hsw; simp at hsw
  boundary_disjoint := by
    intro b₁ hb₁ _ b₂ hb₂ _ hne
    simp only [Finset.mem_singleton] at hb₁ hb₂
    exact absurd (hb₁.trans hb₂.symm) hne

private lemma bcstNet_counterexample :
    NoDeadEndBox bcstNet ∧ IsDRNet bcstNet ∧
    IsSequential false bcstNet ∧ ¬ IsSequential true bcstNet := by
  have hnd : NoDeadEndBox bcstNet := by
    intro b hb hbox
    simp only [bcstNet, Finset.mem_insert, Finset.mem_singleton] at hb hbox ⊢
    rcases hb with rfl | rfl | rfl
    · left; decide
    · left; decide
    · simp at hbox
  have hseq_np : IsSequential false bcstNet := by
    have habs : IsSwAbsorbStep false bcstNet bcstAfterAbsorb 2 0 := by
      refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide,
        ?_, by decide, ?_, ?_, ?_, fun h => by simp at h⟩
      · intro σ h
        rcases h with hb | ⟨_, hsw, _⟩ | ⟨_, hsw, _⟩
        · exact hb
        · simp [bcstNet] at hsw
        · simp [bcstNet] at hsw
      · intro v hv
        simp only [bcstAfterAbsorb, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> decide
      · intro u hu hsw
        simp [bcstAfterAbsorb] at hsw
      · intro u v
        simp only [bcstAfterAbsorb, bcstNet, Finset.mem_insert, Finset.mem_singleton, false_or]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        · rintro ⟨_, _, h⟩; exact h
    have hcut : IsCutStep false bcstAfterAbsorb bcstFinal 0 1 := by
      refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, by decide, ?_, ?_, ?_, fun h => by simp at h⟩
      · rintro w ⟨h1, h2⟩
        rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩
        · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
        · simp at h
      · intro _ _; rfl
      · intro u _ hsw; simp [bcstFinal] at hsw
      · intro u v
        simp only [bcstFinal, bcstAfterAbsorb, Finset.mem_singleton, false_iff, not_and]
        intro hu hv huv _
        subst hu hv
        exact huv rfl
    exact IsSequential.step (Or.inr ⟨2, 0, habs⟩)
      (IsSequential.step (Or.inl ⟨0, 1, hcut⟩)
        (IsSequential.single (by decide) (fun _ _ => rfl)))
  have hdr : IsDRNet bcstNet := isSequential_sound bcstNet hseq_np
  have hnot_planar : ¬ IsSequential true bcstNet := by
    intro hseq
    cases hseq with
    | single hcard _ =>
      have : (bcstNet.nodes).card = 3 := by decide
      omega
    | step hstep _ =>
      rcases hstep with ⟨b₁, b₂, hcut⟩ | ⟨s, b, habs⟩
      · exact hcut.1
      · have hs2 : s = 2 := by
          have := habs.2.1
          simpa [bcstNet] using this
        have hb0 : b = 0 := habs.2.2.2.2.1.symm
        subst hs2 hb0
        have hadj : CyclicAdj [Port.swL 2, Port.ext 0, Port.swR 2, Port.ext 1]
            (Port.swL 2) (Port.swR 2) := by
          simpa [bcstNet] using habs.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
        rcases cyclicAdj_of_cons_split hadj with ⟨_, r, hr⟩ | ⟨hEq, _⟩ | ⟨u, v, hr⟩
        · simp at hr
        · simp at hEq
        · have hmem : Port.swL 2 ∈ [Port.ext 0, Port.swR 2, Port.ext 1] := by
            rw [hr]; simp
          simp at hmem
  exact ⟨hnd, hdr, hseq_np, hnot_planar⟩

end Counterexample

/-! ## Section 6: Part 4 — Exact Graph-Theoretic Criterion for Single-Switch Circuits -/

section SingleSwitch

/-- In a single-switch Danos–Regnier net with unique switch `s`, `auxL s` and `auxR s` lie in the
    same connected component of the box-wire graph `(C.nodes.erase s, C.boxEdge)`. -/
private lemma singleSwitch_aux_box_reachable {C : ProofCircuit} {s : ℕ}
    (hs : s ∈ C.nodes) (huniq : ∀ v ∈ C.nodes, C.isSwitch v = true ↔ v = s)
    (hdr : IsDRNet C) :
    Reachable (C.nodes.erase s) C.boxEdge (C.auxL s) (C.auxR s) := by
  have hs_sw : C.isSwitch s = true := (huniq s hs).mpr rfl
  have hend := C.sw_endpoints s hs hs_sw
  obtain ⟨p, hp⟩ := reachable_to_simplePath
    ((hdr (fun _ => false)).2.1 (C.auxR s) hend.2.2.1 (C.auxL s) hend.2.1)
  have hstep_to_box : ∀ {x y : ℕ}, x ∈ C.nodes.erase s → y ∈ C.nodes.erase s →
      switchingAdj C (fun _ => false) x y → C.boxEdge x y := by
    intro x y hx hy hxy
    have hx_ne : x ≠ s := (Finset.mem_erase.mp hx).1
    have hy_ne : y ≠ s := (Finset.mem_erase.mp hy).1
    rcases hxy with hbe | ⟨hxC, hsw, _⟩ | ⟨hyC, hsw, _⟩
    · exact hbe
    · exact absurd ((huniq x hxC).mp hsw) hx_ne
    · exact absurd ((huniq y hyC).mp hsw) hy_ne
  by_cases hs_in : s ∈ p
  · have hsplit : ∀ {u w q}, SimplePath C.nodes (switchingAdj C (fun _ => false)) u w q →
        u ≠ s → s ∈ q →
        ∃ z ∈ C.nodes.erase s, Reachable (C.nodes.erase s) C.boxEdge u z ∧
          (z = C.prin s ∨ z = C.auxL s) := by
      intro u w q hq hu_ne hs_mem
      induction hq with
      | single _ =>
        simp only [List.mem_singleton] at hs_mem
        exact absurd hs_mem.symm hu_ne
      | @cons a b _ rest hx hv hxv _ _ ih =>
        by_cases hbs : b = s
        · subst hbs
          refine ⟨a, Finset.mem_erase.mpr ⟨hu_ne, hx⟩,
            Reachable.refl (Finset.mem_erase.mpr ⟨hu_ne, hx⟩), ?_⟩
          rcases hxv with hbe | ⟨_, hsw, _⟩ | ⟨_, _, hdir⟩
          · exact absurd (C.boxEdge_mem _ _ hbe).2.2.2 (by rw [hs_sw]; decide)
          · exact absurd ((huniq a hx).mp hsw) hu_ne
          · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨hσ, _⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp at hσ
        · have hs_in_rest : s ∈ b :: rest := by
            simp only [List.mem_cons] at hs_mem ⊢
            exact hs_mem.resolve_left (Ne.symm hu_ne)
          obtain ⟨z, hz, hbz, hzd⟩ := ih hbs hs_in_rest
          have ha' : a ∈ C.nodes.erase s := Finset.mem_erase.mpr ⟨hu_ne, hx⟩
          have hb' : b ∈ C.nodes.erase s := Finset.mem_erase.mpr ⟨hbs, hv⟩
          exact ⟨z, hz, Reachable.step ha' hb' (hstep_to_box ha' hb' hxv) hbz, hzd⟩
    obtain ⟨z, _, hrz, hzd⟩ := hsplit hp hend.2.2.2.2.2.1 hs_in
    rcases hzd with rfl | rfl
    · exfalso
      have hstep : Reachable C.nodes (removeEdge (switchingAdj C (fun _ => true)) s (C.prin s))
          (C.auxR s) (C.prin s) := by
        have hlift : ∀ {a c}, Reachable (C.nodes.erase s) C.boxEdge a c →
            Reachable C.nodes (removeEdge (switchingAdj C (fun _ => true)) s (C.prin s)) a c := by
          intro a c hr
          induction hr with
          | refl hu => exact Reachable.refl (Finset.mem_of_mem_erase hu)
          | step hu hv hbe _ ih =>
            have hu_ne : _ ≠ s := (Finset.mem_erase.mp hu).1
            have hv_ne : _ ≠ s := (Finset.mem_erase.mp hv).1
            refine Reachable.step (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
              ⟨Or.inl hbe, ?_⟩ ih
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hu_ne h1
            · exact hv_ne h2
        exact hlift hrz
      have hs_auxR : removeEdge (switchingAdj C (fun _ => true)) s (C.prin s) s (C.auxR s) := by
        refine ⟨Or.inr (Or.inl ⟨hs, hs_sw, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩), ?_⟩
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hend.2.2.2.2.2.2.2 h2.symm
        · exact hend.2.2.2.1 h1.symm
      exact (hdr (fun _ => true)).2.2 s hs (C.prin s) hend.1
        (Or.inr (Or.inl ⟨hs, hs_sw, Or.inl rfl⟩))
        (Reachable.step hs hend.2.2.1 hs_auxR hstep)
    · exact reachable_symm C.boxEdge_symm hrz
  · have hr_er := simplePath_erase_vertex hp hs_in
    exact reachable_symm C.boxEdge_symm (reachable_mono (fun a b ha hb hab => hstep_to_box ha hb hab) hr_er)

/-- Construct the switching-link absorption circuit `C'` for a unique switch `s` with
    `auxL s = auxR s = b` in a Danos–Regnier net `C`. -/
private lemma mkSwAbsorb {C : ProofCircuit} {s b : ℕ}
    (hs : s ∈ C.nodes) (huniq : ∀ v ∈ C.nodes, C.isSwitch v = true ↔ v = s)
    (hdr : IsDRNet C) (hL : C.auxL s = b) (hR : C.auxR s = b) :
    ∃ C' : ProofCircuit, IsSwAbsorbStep false C C' s b ∧
      IsDRNet C' ∧ (∀ v ∈ C'.nodes, C'.isSwitch v = false) := by
  have hs_sw : C.isSwitch s = true := (huniq s hs).mpr rfl
  have hend := C.sw_endpoints s hs hs_sw
  let p := C.prin s
  have hb : b ∈ C.nodes := hL ▸ hend.2.1
  have hp : p ∈ C.nodes := hend.1
  have hbs : b ≠ s := hL ▸ hend.2.2.2.2.1
  have hps : p ≠ s := hend.2.2.2.1
  have hpb : p ≠ b := hL ▸ hend.2.2.2.2.2.2.1
  have hb_box : C.isSwitch b = false := Bool.eq_false_iff.mpr (fun h => hbs ((huniq b hb).mp h))
  have hp_box : C.isSwitch p = false := Bool.eq_false_iff.mpr (fun h => hps ((huniq p hp).mp h))
  have hnbp : ∀ σ : ℕ → Bool, ¬ switchingAdj C σ b p := by
    intro σ hbp
    have hstep1 : removeEdge (switchingAdj C σ) b p b s := by
      refine ⟨Or.inr (Or.inr ⟨hs, hs_sw, ?_⟩), ?_⟩
      · cases hσ : σ s
        · exact Or.inr (Or.inl ⟨rfl, hL.symm⟩)
        · exact Or.inr (Or.inr ⟨rfl, hR.symm⟩)
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hps h2.symm
        · exact hpb h1.symm
    have hstep2 : removeEdge (switchingAdj C σ) b p s p := by
      refine ⟨Or.inr (Or.inl ⟨hs, hs_sw, Or.inl rfl⟩), ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hbs h1.symm
      · exact hps h1.symm
    exact (hdr σ).2.2 b hb p hp hbp (Reachable.step hb hs hstep1 (Reachable.step hs hp hstep2 (Reachable.refl hp)))
  have hnbp_box : ¬ C.boxEdge b p := fun h => hnbp (fun _ => false) (Or.inl h)
  have hnpb_box : ¬ C.boxEdge p b := fun h => hnbp_box (C.boxEdge_symm _ _ h)
  let boxEdge' : ℕ → ℕ → Prop := fun u v =>
    u ∈ C.nodes.erase s ∧ v ∈ C.nodes.erase s ∧
    (C.boxEdge u v ∨ (u = b ∧ v = p) ∨ (u = p ∧ v = b))
  let C' : ProofCircuit := {
    nodes := C.nodes.erase s
    isSwitch := fun _ => false
    prin := fun _ => 0
    auxL := fun _ => 0
    auxR := fun _ => 0
    boxEdge := boxEdge'
    boundary := fun c =>
      if c = b then Port.boxW p :: (C.boundary b).filter (fun q => decide (q ≠ Port.swL s ∧ q ≠ Port.swR s))
      else if c = p then Port.boxW b :: (C.boundary p).filter (fun q => decide (q ≠ Port.swP s))
      else C.boundary c
    boxEdge_symm := by
      rintro u v ⟨hu, hv, h⟩
      refine ⟨hv, hu, ?_⟩
      rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (C.boxEdge_symm _ _ h1)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    boxEdge_irrefl := by
      rintro u ⟨_, _, h1 | ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · exact C.boxEdge_irrefl u h1
      · exact hpb h2.symm
      · exact hpb h2
    boxEdge_mem := by rintro u v ⟨hu, hv, _⟩; exact ⟨hu, hv, rfl, rfl⟩
    sw_endpoints := by intro _ _ hsw; simp at hsw
    boundary_nodup := by
      intro c hc _
      have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
      have hc_ne : c ≠ s := (Finset.mem_erase.mp hc).1
      have hc_box : C.isSwitch c = false := Bool.eq_false_iff.mpr (fun h => hc_ne ((huniq c hcC).mp h))
      split_ifs with hcb hcp
      · refine List.nodup_cons.mpr ⟨?_, List.Nodup.filter _ (C.boundary_nodup b hb hb_box)⟩
        intro hmem
        have hmem' := (List.mem_filter.mp hmem).1
        exact hnbp_box ((C.boundary_boxW b hb hb_box p).mp hmem')
      · refine List.nodup_cons.mpr ⟨?_, List.Nodup.filter _ (C.boundary_nodup p hp hp_box)⟩
        intro hmem
        have hmem' := (List.mem_filter.mp hmem).1
        exact hnpb_box ((C.boundary_boxW p hp hp_box b).mp hmem')
      · exact C.boundary_nodup c hcC hc_box
    boundary_boxW := by
      intro c hc _ v
      have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase hc
      have hc_ne : c ≠ s := (Finset.mem_erase.mp hc).1
      have hc_box : C.isSwitch c = false := Bool.eq_false_iff.mpr (fun h => hc_ne ((huniq c hcC).mp h))
      split_ifs with hcb hcp
      · subst c
        simp only [List.mem_cons, Port.boxW.injEq, List.mem_filter, decide_eq_true_eq,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_true,
          C.boundary_boxW b hb hb_box, boxEdge']
        constructor
        · rintro (rfl | hbe)
          · exact ⟨hc, Finset.mem_erase.mpr ⟨hps, hp⟩, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
          · have hvC := (C.boxEdge_mem _ _ hbe).2.1
            have hv_ne : v ≠ s := fun h => by
              have := (C.boxEdge_mem _ _ hbe).2.2.2; rw [h, hs_sw] at this; simp at this
            exact ⟨hc, Finset.mem_erase.mpr ⟨hv_ne, hvC⟩, Or.inl hbe⟩
        · rintro ⟨_, _, hbe | ⟨_, rfl⟩ | ⟨hEq, _⟩⟩
          · exact Or.inr hbe
          · exact Or.inl rfl
          · exact absurd hEq.symm hpb
      · subst c
        simp only [List.mem_cons, Port.boxW.injEq, List.mem_filter, decide_eq_true_eq,
          ne_eq, reduceCtorEq, not_false_eq_true, and_true,
          C.boundary_boxW p hp hp_box, boxEdge']
        constructor
        · rintro (rfl | hbe)
          · exact ⟨hc, Finset.mem_erase.mpr ⟨hbs, hb⟩, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩
          · have hvC := (C.boxEdge_mem _ _ hbe).2.1
            have hv_ne : v ≠ s := fun h => by
              have := (C.boxEdge_mem _ _ hbe).2.2.2; rw [h, hs_sw] at this; simp at this
            exact ⟨hc, Finset.mem_erase.mpr ⟨hv_ne, hvC⟩, Or.inl hbe⟩
        · rintro ⟨_, _, hbe | ⟨hEq, _⟩ | ⟨_, rfl⟩⟩
          · exact Or.inr hbe
          · exact absurd hEq hpb
          · exact Or.inl rfl
      · simp only [C.boundary_boxW c hcC hc_box, boxEdge']
        constructor
        · intro hbe
          have hvC := (C.boxEdge_mem _ _ hbe).2.1
          have hv_ne : v ≠ s := fun h => by
            have := (C.boxEdge_mem _ _ hbe).2.2.2; rw [h, hs_sw] at this; simp at this
          exact ⟨hc, Finset.mem_erase.mpr ⟨hv_ne, hvC⟩, Or.inl hbe⟩
        · rintro ⟨_, _, hbe | ⟨hEq, _⟩ | ⟨hEq, _⟩⟩
          · exact hbe
          · exact absurd hEq hcb
          · exact absurd hEq hcp
    boundary_swP := by intro _ _ hsw; simp at hsw
    boundary_swL := by intro _ _ hsw; simp at hsw
    boundary_swR := by intro _ _ hsw; simp at hsw
    boundary_disjoint := by
      intro c₁ hc₁ _ c₂ hc₂ _ hne_c q hq₁ hq₂
      have hc₁C : c₁ ∈ C.nodes := Finset.mem_of_mem_erase hc₁
      have hc₂C : c₂ ∈ C.nodes := Finset.mem_of_mem_erase hc₂
      have hc₁_box : C.isSwitch c₁ = false :=
        Bool.eq_false_iff.mpr (fun h => (Finset.mem_erase.mp hc₁).1 ((huniq c₁ hc₁C).mp h))
      have hc₂_box : C.isSwitch c₂ = false :=
        Bool.eq_false_iff.mpr (fun h => (Finset.mem_erase.mp hc₂).1 ((huniq c₂ hc₂C).mp h))
      have hsub : ∀ {c : ℕ} {x : Port},
          x ∈ (if c = b then Port.boxW p :: (C.boundary b).filter (fun q => decide (q ≠ Port.swL s ∧ q ≠ Port.swR s))
               else if c = p then Port.boxW b :: (C.boundary p).filter (fun q => decide (q ≠ Port.swP s))
               else C.boundary c) →
          (∃ v, x = Port.boxW v) ∨ x ∈ C.boundary c := by
        intro c x hx
        split_ifs at hx with h1 h2
        · subst h1
          rcases List.mem_cons.mp hx with rfl | h
          · exact Or.inl ⟨p, rfl⟩
          · exact Or.inr (List.mem_filter.mp h).1
        · subst h2
          rcases List.mem_cons.mp hx with rfl | h
          · exact Or.inl ⟨b, rfl⟩
          · exact Or.inr (List.mem_filter.mp h).1
        · exact Or.inr hx
      rcases hsub hq₁ with h | h1
      · exact h
      · rcases hsub hq₂ with h | h2
        · exact h
        · exact C.boundary_disjoint c₁ hc₁C hc₁_box c₂ hc₂C hc₂_box hne_c q h1 h2
  }
  have habs : IsSwAbsorbStep false C C' s b := by
    refine ⟨hs, hs_sw, hb, hb_box, hL, hR, hpb, hp_box, hnbp, rfl, ?_, ?_, fun _ _ => Iff.rfl,
      fun h => by simp at h⟩
    · intro v hv
      have hvC : v ∈ C.nodes := Finset.mem_of_mem_erase hv
      have hv_ne : v ≠ s := (Finset.mem_erase.mp hv).1
      exact (Bool.eq_false_iff.mpr (fun h => hv_ne ((huniq v hvC).mp h))).symm
    · intro _ _ hsw; simp [C'] at hsw
  have hdr' : IsDRNet C' := by
    intro σ
    have hadj_bs : switchingAdj C σ b s := by
      refine Or.inr (Or.inr ⟨hs, hs_sw, ?_⟩)
      cases hσ : σ s
      · exact Or.inr (Or.inl ⟨rfl, hL.symm⟩)
      · exact Or.inr (Or.inr ⟨rfl, hR.symm⟩)
    have hadj'_iff : ∀ u ∈ C.nodes.erase s, ∀ v ∈ C.nodes.erase s,
        switchingAdj C' σ u v ↔ u ≠ v ∧
          (switchingAdj C σ u v ∨ (u = b ∧ switchingAdj C σ s v) ∨ (v = b ∧ switchingAdj C σ u s)) := by
      intro u hu v hv
      have hu_ne : u ≠ s := (Finset.mem_erase.mp hu).1
      have hv_ne : v ≠ s := (Finset.mem_erase.mp hv).1
      have huC : u ∈ C.nodes := Finset.mem_of_mem_erase hu
      have hvC : v ∈ C.nodes := Finset.mem_of_mem_erase hv
      have hu_box : C.isSwitch u = false := Bool.eq_false_iff.mpr (fun h => hu_ne ((huniq u huC).mp h))
      have hv_box : C.isSwitch v = false := Bool.eq_false_iff.mpr (fun h => hv_ne ((huniq v hvC).mp h))
      constructor
      · intro h
        have huv_ne : u ≠ v := fun heq => switchingAdj_irrefl C' σ u (heq ▸ h)
        refine ⟨huv_ne, ?_⟩
        rcases h with ⟨_, _, h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, hsw, _⟩ | ⟨_, hsw, _⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨hs, hs_sw, Or.inl rfl⟩)⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨hs, hs_sw, Or.inl rfl⟩)⟩)
        · simp [C'] at hsw
        · simp [C'] at hsw
      · rintro ⟨huv_ne, h⟩
        refine Or.inl ⟨hu, hv, ?_⟩
        rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · rcases h1 with hbe | ⟨_, hsw, _⟩ | ⟨_, hsw, _⟩
          · exact Or.inl hbe
          · rw [hu_box] at hsw; simp at hsw
          · rw [hv_box] at hsw; simp at hsw
        · rcases h2 with hbe | ⟨_, _, hdir⟩ | ⟨_, hsw, _⟩
          · exact absurd (C.boxEdge_mem _ _ hbe).2.2.1 (by rw [hs_sw]; decide)
          · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact absurd hL.symm huv_ne
            · exact absurd hR.symm huv_ne
          · rw [hv_box] at hsw; simp at hsw
        · rcases h3 with hbe | ⟨_, hsw, _⟩ | ⟨_, _, hdir⟩
          · exact absurd (C.boxEdge_mem _ _ hbe).2.2.2 (by rw [hs_sw]; decide)
          · rw [hu_box] at hsw; simp at hsw
          · rcases hdir with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd hL huv_ne
            · exact absurd hR huv_ne
    exact tree_contract_edge (switchingAdj_symm C σ) (switchingAdj_symm C' σ)
      hb hs hbs hadj_bs hadj'_iff (hdr σ)
  exact ⟨C', habs, hdr', fun _ _ => rfl⟩

/-- Non-planar sequentialization for single-switch circuits is equivalent to `IsDRNet`. -/
private lemma singleSwitch_nonplanar_iff {C : ProofCircuit} {s : ℕ}
    (hs : s ∈ C.nodes) (huniq : ∀ v ∈ C.nodes, C.isSwitch v = true ↔ v = s) :
    IsSequential false C ↔ IsDRNet C := by
  constructor
  · exact isSequential_sound C
  · intro hdr
    induction hcard : C.nodes.card using Nat.strong_induction_on generalizing C with
    | h n ih =>
      by_cases heq : C.auxL s = C.auxR s
      · obtain ⟨C', habs, hdr', hboxes'⟩ := mkSwAbsorb hs huniq hdr rfl heq.symm
        have hseq' : IsSequential false C' :=
          isSequential_planar_to_nonplanar C' ((switchingFree_complete C' hboxes').mpr hdr')
        exact IsSequential.step (Or.inr ⟨s, C.auxL s, habs⟩) hseq'
      · obtain ⟨p, hp⟩ := reachable_to_simplePath (singleSwitch_aux_box_reachable hs huniq hdr)
        generalize hL_eq : C.auxL s = xL at hp heq
        generalize hR_eq : C.auxR s = xR at hp heq
        cases hp with
        | single => exact absurd rfl heq
        | @cons _ u _ rest _ hu hedge _ _ =>
          subst hL_eq hR_eq
          obtain ⟨C', hcut, hdr'⟩ := mkCutCircuit hdr hedge
          have huC : u ∈ C.nodes := Finset.mem_of_mem_erase hu
          have hs_ne_u : s ≠ u := (Finset.mem_erase.mp hu).1.symm
          have hs' : s ∈ C'.nodes := by
            rw [hcut.2.2.1]; exact Finset.mem_erase.mpr ⟨hs_ne_u, hs⟩
          have huniq' : ∀ v ∈ C'.nodes, C'.isSwitch v = true ↔ v = s := by
            intro v hv
            rw [hcut.2.2.2.1 v hv]
            exact huniq v (Finset.mem_of_mem_erase (hcut.2.2.1 ▸ hv))
          have hcard' : C'.nodes.card < n := by
            rw [hcut.2.2.1, ← hcard]
            exact Finset.card_erase_lt_of_mem huC
          have hcut_np : IsCutStep false C C' (C.auxL s) u :=
            ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1,
              hcut.2.2.2.2.2.1, fun h => by simp at h⟩
          exact IsSequential.step (Or.inl ⟨C.auxL s, u, hcut_np⟩)
            (ih C'.nodes.card hcard' hs' huniq' hdr' rfl)

/-- Helper: in `NoDeadEndBox C`, any box incident to a box-wire has non-empty `rest` after rotating
    that box-wire port to the head. -/
private lemma noDeadEnd_rest_ne_nil {C : ProofCircuit} (hnd : NoDeadEndBox C)
    {b v : ℕ} {rest : List Port} (hb : b ∈ C.nodes) (hb_box : C.isSwitch b = false)
    (hrot : CyclicRot (C.boundary b) (Port.boxW v :: rest)) :
    rest ≠ [] := by
  intro hnil
  subst hnil
  have hlen : (C.boundary b).length = 1 := by
    rw [cyclicRot_length hrot]; rfl
  rcases hnd b hb hb_box with hge2 | ⟨p, hp, hnot_box⟩
  · omega
  · have hp' := (cyclicRot_mem_iff hrot).mp hp
    simp only [List.mem_singleton] at hp'
    exact hnot_box v hp'

/-- Planar cut steps preserve `NoDeadEndBox`. -/
private lemma noDeadEnd_of_planarCut {C C' : ProofCircuit} {b₁ b₂ : ℕ}
    (hnd : NoDeadEndBox C) (hcut : IsCutStep true C C' b₁ b₂) :
    NoDeadEndBox C' := by
  obtain ⟨hb₁, hb₂, hb₁_box, hb₂_box⟩ := C.boxEdge_mem b₁ b₂ hcut.1
  obtain ⟨⟨rest₁, rest₂, hrot₁, hrot₂, hrot'⟩, hmap⟩ := hcut.2.2.2.2.2.2 rfl
  have hne₁ : rest₁ ≠ [] := noDeadEnd_rest_ne_nil hnd hb₁ hb₁_box hrot₁
  have hne₂ : rest₂ ≠ [] := noDeadEnd_rest_ne_nil hnd hb₂ hb₂_box hrot₂
  intro c hc hc_box
  by_cases hcb₁ : c = b₁
  · subst hcb₁
    left
    rw [cyclicRot_length hrot', List.length_append]
    have h1 : 1 ≤ rest₁.length := List.length_pos_of_ne_nil hne₁
    have h2 : 1 ≤ rest₂.length := List.length_pos_of_ne_nil hne₂
    omega
  · have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase (hcut.2.2.1 ▸ hc)
    have hcC_box : C.isSwitch c = false := (hcut.2.2.2.1 c hc).symm.trans hc_box
    rw [hmap c hc hc_box hcb₁]
    rcases hnd c hcC hcC_box with hge2 | ⟨p, hp, hnot_box⟩
    · left; simpa using hge2
    · right
      refine ⟨renameBoxPort b₁ b₂ p, List.mem_map_of_mem hp, ?_⟩
      intro v hEq
      cases p with
      | boxW w => exact hnot_box w rfl
      | ext _ | swP _ | swL _ | swR _ => simp [renameBoxPort] at hEq

/-- Reflect a `PlanarChain` in `C'` back across a planar cut step `IsCutStep true C C' b₁ b₂`
    under `NoDeadEndBox C`. -/
private lemma planarChain_reflect_cut {C C' : ProofCircuit} {b₁ b₂ : ℕ}
    (hnd : NoDeadEndBox C) (hcut : IsCutStep true C C' b₁ b₂) :
    ∀ {v' w' : ℕ} {p_in' p_out' : Port} {vs' : List ℕ},
      PlanarChain C' v' p_in' w' p_out' vs' →
      ∀ {v w : ℕ} {p_in p_out : Port},
        (v' ≠ b₁ → v = v' ∧ p_in ∈ C.boundary v' ∧ renameBoxPort b₁ b₂ p_in = p_in') →
        (v' = b₁ → (v = b₁ ∨ v = b₂) ∧ p_in = p_in' ∧ p_in ∈ C.boundary v ∧
          (v = b₁ → p_in ≠ Port.boxW b₂) ∧ (v = b₂ → p_in ≠ Port.boxW b₁)) →
        (w' ≠ b₁ → w = w' ∧ p_out ∈ C.boundary w' ∧ renameBoxPort b₁ b₂ p_out = p_out') →
        (w' = b₁ → (w = b₁ ∨ w = b₂) ∧ p_out = p_out' ∧ p_out ∈ C.boundary w ∧
          (w = b₁ → p_out ≠ Port.boxW b₂) ∧ (w = b₂ → p_out ≠ Port.boxW b₁)) →
        ∃ vs : List ℕ, PlanarChain C v p_in w p_out vs ∧
          (∀ x ∈ vs, (x = b₁ ∨ x = b₂ → b₁ ∈ vs') ∧ (x ≠ b₁ ∧ x ≠ b₂ → x ∈ vs')) := by
  rcases hcut with ⟨hedge, hno_box, hnodes, hisSw, _, hbox', hplanar⟩
  obtain ⟨⟨rest₁, rest₂, hrot₁, hrot₂, hrot'⟩, hmap⟩ := hplanar rfl
  obtain ⟨hb₁, hb₂, hb₁_box, hb₂_box⟩ := C.boxEdge_mem b₁ b₂ hedge
  have hne : b₁ ≠ b₂ := fun h => C.boxEdge_irrefl b₁ (h ▸ hedge)
  have hne₁ : rest₁ ≠ [] := noDeadEnd_rest_ne_nil hnd hb₁ hb₁_box hrot₁
  have hne₂ : rest₂ ≠ [] := noDeadEnd_rest_ne_nil hnd hb₂ hb₂_box hrot₂
  have hnd₁ : (Port.boxW b₂ :: rest₁).Nodup :=
    (cyclicRot_nodup_iff hrot₁).mp (C.boundary_nodup b₁ hb₁ hb₁_box)
  have hnd₂ : (Port.boxW b₁ :: rest₂).Nodup :=
    (cyclicRot_nodup_iff hrot₂).mp (C.boundary_nodup b₂ hb₂ hb₂_box)
  have hnd' : (rest₁ ++ rest₂).Nodup := by
    have hb₁' : b₁ ∈ C'.nodes := by rw [hnodes]; exact Finset.mem_erase.mpr ⟨hne, hb₁⟩
    have hb₁'_box : C'.isSwitch b₁ = false := by rw [hisSw b₁ hb₁']; exact hb₁_box
    exact (cyclicRot_nodup_iff hrot').mp (C'.boundary_nodup b₁ hb₁' hb₁'_box)
  have hdisj : ∀ p, p ∈ rest₁ → p ∈ rest₂ → False :=
    fun p hp1 hp2 => (List.nodup_append.mp hnd').2.2 p hp1 p hp2 rfl
  have hmem₁ : ∀ p, p ∈ rest₁ ↔ p ∈ C.boundary b₁ ∧ p ≠ Port.boxW b₂ := by
    intro p
    constructor
    · intro hp
      refine ⟨(cyclicRot_mem_iff hrot₁).mpr (List.mem_cons_of_mem _ hp), ?_⟩
      rintro rfl; exact (List.nodup_cons.mp hnd₁).1 hp
    · rintro ⟨hp, hpne⟩
      have h := (cyclicRot_mem_iff hrot₁).mp hp
      simp only [List.mem_cons] at h
      exact h.resolve_left hpne
  have hmem₂ : ∀ p, p ∈ rest₂ ↔ p ∈ C.boundary b₂ ∧ p ≠ Port.boxW b₁ := by
    intro p
    constructor
    · intro hp
      refine ⟨(cyclicRot_mem_iff hrot₂).mpr (List.mem_cons_of_mem _ hp), ?_⟩
      rintro rfl; exact (List.nodup_cons.mp hnd₂).1 hp
    · rintro ⟨hp, hpne⟩
      have h := (cyclicRot_mem_iff hrot₂).mp hp
      simp only [List.mem_cons] at h
      exact h.resolve_left hpne
  have hinj_map : ∀ c ∈ C'.nodes, C'.isSwitch c = false → c ≠ b₁ →
      ∀ x ∈ C.boundary c, ∀ y ∈ C.boundary c,
        renameBoxPort b₁ b₂ x = renameBoxPort b₁ b₂ y → x = y := by
    intro c hc hc_box hcne x hx y hy hxy
    have hcC : c ∈ C.nodes := Finset.mem_of_mem_erase (hnodes ▸ hc)
    have hcC_box : C.isSwitch c = false := (hisSw c hc).symm.trans hc_box
    cases x <;> cases y <;> simp only [renameBoxPort] at hxy
    all_goals first | exact hxy | (split_ifs at hxy <;> simp at hxy; done) | skip
    rename_i v₁ v₂
    by_cases h1 : v₁ = b₂ <;> by_cases h2 : v₂ = b₂ <;> simp only [h1, h2, if_true, if_false] at hxy
    · subst h1 h2; rfl
    · exfalso
      simp only [Port.boxW.injEq] at hxy
      subst v₁ v₂
      exact hno_box c ⟨C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hcC_box b₁).mp hy),
        C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hcC_box b₂).mp hx)⟩
    · exfalso
      simp only [Port.boxW.injEq] at hxy
      subst v₁ v₂
      exact hno_box c ⟨C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hcC_box b₁).mp hx),
        C.boxEdge_symm _ _ ((C.boundary_boxW c hcC hcC_box b₂).mp hy)⟩
    · exact hxy
  intro v' w' p_in' p_out' vs' hchain'
  induction hchain' with
  | single hv' hb' hadj' =>
    rename_i x' pin' pout'
    intro v w p_in p_out hv_ne hv_eq hw_ne hw_eq
    by_cases hxb₁ : x' = b₁
    · subst x'
      obtain ⟨hv12, rfl, hpin_mem, hpin1, hpin2⟩ := hv_eq rfl
      obtain ⟨hw12, rfl, hpout_mem, hpout1, hpout2⟩ := hw_eq rfl
      have hadj_spl : CyclicAdj (rest₁ ++ rest₂) p_in p_out :=
        cyclicAdj_of_cyclicRot hrot' hadj'
      have hpin_r : (v = b₁ → p_in ∈ rest₁) ∧ (v = b₂ → p_in ∈ rest₂) :=
        ⟨fun h => (hmem₁ _).mpr ⟨h ▸ hpin_mem, hpin1 h⟩,
         fun h => (hmem₂ _).mpr ⟨h ▸ hpin_mem, hpin2 h⟩⟩
      have hpout_r : (w = b₁ → p_out ∈ rest₁) ∧ (w = b₂ → p_out ∈ rest₂) :=
        ⟨fun h => (hmem₁ _).mpr ⟨h ▸ hpout_mem, hpout1 h⟩,
         fun h => (hmem₂ _).mpr ⟨h ▸ hpout_mem, hpout2 h⟩⟩
      rcases cyclicAdj_splice_reflect hrot₁ hrot₂ hne₁ hne₂ hadj_spl with
        ⟨h1, h2, hadj1⟩ | ⟨h1, h2, hadj2⟩ | ⟨h1, h2, hadj1, hadj2⟩ | ⟨h1, h2, hadj2, hadj1⟩
      · have hv_b1 : v = b₁ := hv12.resolve_right (fun h => hdisj _ h1 (hpin_r.2 h))
        have hw_b1 : w = b₁ := hw12.resolve_right (fun h => hdisj _ h2 (hpout_r.2 h))
        subst v w
        exact ⟨[b₁], PlanarChain.single hb₁ hb₁_box hadj1, by simp⟩
      · have hv_b2 : v = b₂ := hv12.resolve_left (fun h => hdisj _ (hpin_r.1 h) h1)
        have hw_b2 : w = b₂ := hw12.resolve_left (fun h => hdisj _ (hpout_r.1 h) h2)
        subst v w
        exact ⟨[b₂], PlanarChain.single hb₂ hb₂_box hadj2, by simp⟩
      · have hv_b1 : v = b₁ := hv12.resolve_right (fun h => hdisj _ h1 (hpin_r.2 h))
        have hw_b2 : w = b₂ := hw12.resolve_left (fun h => hdisj _ (hpout_r.1 h) h2)
        subst v w
        exact ⟨[b₁, b₂], PlanarChain.step hb₁ hb₁_box hedge (by simp [hne]) hadj1
          (PlanarChain.single hb₂ hb₂_box hadj2), by simp⟩
      · have hv_b2 : v = b₂ := hv12.resolve_left (fun h => hdisj _ (hpin_r.1 h) h1)
        have hw_b1 : w = b₁ := hw12.resolve_right (fun h => hdisj _ h2 (hpout_r.2 h))
        subst v w
        exact ⟨[b₂, b₁], PlanarChain.step hb₂ hb₂_box (C.boxEdge_symm _ _ hedge)
          (by simp [hne.symm]) hadj2 (PlanarChain.single hb₁ hb₁_box hadj1), by simp⟩
    · obtain ⟨hv_eq_x, hpin_mem, hpin_eq⟩ := hv_ne hxb₁
      obtain ⟨hw_eq_x, hpout_mem, hpout_eq⟩ := hw_ne hxb₁
      subst v w
      have hxC : x' ∈ C.nodes := Finset.mem_of_mem_erase (hnodes ▸ hv')
      have hx_ne2 : x' ≠ b₂ := (Finset.mem_erase.mp (hnodes ▸ hv')).1
      have hxC_box : C.isSwitch x' = false := (hisSw x' hv').symm.trans hb'
      rw [hmap x' hv' hb' hxb₁, ← hpin_eq, ← hpout_eq] at hadj'
      have hadjC : CyclicAdj (C.boundary x') p_in p_out :=
        cyclicAdj_map_reflect (renameBoxPort b₁ b₂) (hinj_map x' hv' hb' hxb₁)
          hpin_mem hpout_mem hadj'
      exact ⟨[x'], PlanarChain.single hxC hxC_box hadjC, by simp [hxb₁, hx_ne2]⟩
  | step hv' hb' he' hnot' hadj' hrest' ih =>
    rename_i x' u' z' pin' pout' tail
    intro v w p_in p_out hv_ne hv_eq hw_ne hw_eq
    have he_info := (hbox' x' u').mp he'
    have hu' : u' ∈ C'.nodes := he_info.2.1
    have huC : u' ∈ C.nodes := Finset.mem_of_mem_erase (hnodes ▸ hu')
    have hu_ne2 : u' ≠ b₂ := (Finset.mem_erase.mp (hnodes ▸ hu')).1
    have huC_box : C.isSwitch u' = false := (hisSw u' hu').symm.trans (C'.boxEdge_mem _ _ he').2.2.2
    by_cases hxb₁ : x' = b₁
    · subst x'
      have hu_ne1 : u' ≠ b₁ := he_info.2.2.1.symm
      obtain ⟨hv12, rfl, hpin_mem, hpin1, hpin2⟩ := hv_eq rfl
      have hpin_r : (v = b₁ → p_in ∈ rest₁) ∧ (v = b₂ → p_in ∈ rest₂) :=
        ⟨fun h => (hmem₁ _).mpr ⟨h ▸ hpin_mem, hpin1 h⟩,
         fun h => (hmem₂ _).mpr ⟨h ▸ hpin_mem, hpin2 h⟩⟩
      have hadj_spl : CyclicAdj (rest₁ ++ rest₂) p_in (Port.boxW u') :=
        cyclicAdj_of_cyclicRot hrot' hadj'
      rcases cyclicAdj_splice_reflect hrot₁ hrot₂ hne₁ hne₂ hadj_spl with
        ⟨h1, h2, hadj1⟩ | ⟨h1, h2, hadj2⟩ | ⟨h1, h2, hadj1, hadj2⟩ | ⟨h1, h2, hadj2, hadj1⟩
      · have hv_b1 : v = b₁ := hv12.resolve_right (fun h => hdisj _ h1 (hpin_r.2 h))
        subst v
        have he1u : C.boxEdge b₁ u' := (C.boundary_boxW b₁ hb₁ hb₁_box u').mp ((hmem₁ _).mp h2).1
        obtain ⟨vs, hvs, hinv⟩ := ih (v := u') (w := w) (p_in := Port.boxW b₁) (p_out := p_out)
          (fun _ => ⟨rfl, (C.boundary_boxW u' huC huC_box b₁).mpr (C.boxEdge_symm _ _ he1u),
            by simp [renameBoxPort, hne]⟩)
          (fun h => absurd h hu_ne1) hw_ne hw_eq
        have hb1_not : b₁ ∉ vs := fun h => hnot' ((hinv b₁ h).1 (Or.inl rfl))
        refine ⟨b₁ :: vs, PlanarChain.step hb₁ hb₁_box he1u hb1_not hadj1 hvs, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨fun _ => List.mem_cons_self, fun h => absurd rfl h.1⟩
        · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy').1 h),
            fun h => List.mem_cons_of_mem _ ((hinv y hy').2 h)⟩
      · have hv_b2 : v = b₂ := hv12.resolve_left (fun h => hdisj _ (hpin_r.1 h) h1)
        subst v
        have he2u : C.boxEdge b₂ u' := (C.boundary_boxW b₂ hb₂ hb₂_box u').mp ((hmem₂ _).mp h2).1
        obtain ⟨vs, hvs, hinv⟩ := ih (v := u') (w := w) (p_in := Port.boxW b₂) (p_out := p_out)
          (fun _ => ⟨rfl, (C.boundary_boxW u' huC huC_box b₂).mpr (C.boxEdge_symm _ _ he2u),
            by simp [renameBoxPort]⟩)
          (fun h => absurd h hu_ne1) hw_ne hw_eq
        have hb2_not : b₂ ∉ vs := fun h => hnot' ((hinv b₂ h).1 (Or.inr rfl))
        refine ⟨b₂ :: vs, PlanarChain.step hb₂ hb₂_box he2u hb2_not hadj2 hvs, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨fun _ => List.mem_cons_self, fun h => absurd rfl h.2⟩
        · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy').1 h),
            fun h => List.mem_cons_of_mem _ ((hinv y hy').2 h)⟩
      · have hv_b1 : v = b₁ := hv12.resolve_right (fun h => hdisj _ h1 (hpin_r.2 h))
        subst v
        have he2u : C.boxEdge b₂ u' := (C.boundary_boxW b₂ hb₂ hb₂_box u').mp ((hmem₂ _).mp h2).1
        obtain ⟨vs, hvs, hinv⟩ := ih (v := u') (w := w) (p_in := Port.boxW b₂) (p_out := p_out)
          (fun _ => ⟨rfl, (C.boundary_boxW u' huC huC_box b₂).mpr (C.boxEdge_symm _ _ he2u),
            by simp [renameBoxPort]⟩)
          (fun h => absurd h hu_ne1) hw_ne hw_eq
        have hb1_not : b₁ ∉ vs := fun h => hnot' ((hinv b₁ h).1 (Or.inl rfl))
        have hb2_not : b₂ ∉ vs := fun h => hnot' ((hinv b₂ h).1 (Or.inr rfl))
        refine ⟨b₁ :: b₂ :: vs, PlanarChain.step hb₁ hb₁_box hedge (by simp [hne, hb1_not]) hadj1
          (PlanarChain.step hb₂ hb₂_box he2u hb2_not hadj2 hvs), ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact ⟨fun _ => List.mem_cons_self, fun h => absurd rfl h.1⟩
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact ⟨fun _ => List.mem_cons_self, fun h => absurd rfl h.2⟩
          · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy2).1 h),
              fun h => List.mem_cons_of_mem _ ((hinv y hy2).2 h)⟩
      · have hv_b2 : v = b₂ := hv12.resolve_left (fun h => hdisj _ (hpin_r.1 h) h1)
        subst v
        have he1u : C.boxEdge b₁ u' := (C.boundary_boxW b₁ hb₁ hb₁_box u').mp ((hmem₁ _).mp h2).1
        obtain ⟨vs, hvs, hinv⟩ := ih (v := u') (w := w) (p_in := Port.boxW b₁) (p_out := p_out)
          (fun _ => ⟨rfl, (C.boundary_boxW u' huC huC_box b₁).mpr (C.boxEdge_symm _ _ he1u),
            by simp [renameBoxPort, hne]⟩)
          (fun h => absurd h hu_ne1) hw_ne hw_eq
        have hb1_not : b₁ ∉ vs := fun h => hnot' ((hinv b₁ h).1 (Or.inl rfl))
        have hb2_not : b₂ ∉ vs := fun h => hnot' ((hinv b₂ h).1 (Or.inr rfl))
        refine ⟨b₂ :: b₁ :: vs, PlanarChain.step hb₂ hb₂_box (C.boxEdge_symm _ _ hedge)
          (by simp [hne.symm, hb2_not]) hadj2
          (PlanarChain.step hb₁ hb₁_box he1u hb1_not hadj1 hvs), ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact ⟨fun _ => List.mem_cons_self, fun h => absurd rfl h.2⟩
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact ⟨fun _ => List.mem_cons_self, fun h => absurd rfl h.1⟩
          · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy2).1 h),
              fun h => List.mem_cons_of_mem _ ((hinv y hy2).2 h)⟩
    · obtain ⟨hv_eq_x, hpin_mem, hpin_eq⟩ := hv_ne hxb₁
      subst v
      have hxC : x' ∈ C.nodes := Finset.mem_of_mem_erase (hnodes ▸ hv')
      have hx_ne2 : x' ≠ b₂ := (Finset.mem_erase.mp (hnodes ▸ hv')).1
      have hxC_box : C.isSwitch x' = false := (hisSw x' hv').symm.trans hb'
      by_cases hub₁ : u' = b₁
      · subst u'
        rcases he_info.2.2.2 with h1 | ⟨hEq, _⟩ | ⟨_, h3⟩
        · have hadjC : CyclicAdj (C.boundary x') p_in (Port.boxW b₁) := by
            rw [hmap x' hv' hb' hxb₁, ← hpin_eq] at hadj'
            have hrb1 : renameBoxPort b₁ b₂ (Port.boxW b₁) = Port.boxW b₁ := by
              simp [renameBoxPort, hne]
            rw [← hrb1] at hadj'
            exact cyclicAdj_map_reflect (renameBoxPort b₁ b₂) (hinj_map x' hv' hb' hxb₁)
              hpin_mem ((C.boundary_boxW x' hxC hxC_box b₁).mpr h1) hadj'
          obtain ⟨vs, hvs, hinv⟩ := ih (v := b₁) (w := w) (p_in := Port.boxW x') (p_out := p_out)
            (fun h => absurd rfl h)
            (fun _ => ⟨Or.inl rfl, rfl,
              (C.boundary_boxW b₁ hb₁ hb₁_box x').mpr (C.boxEdge_symm _ _ h1),
              fun _ h => hx_ne2 (Port.boxW.inj h), fun h => absurd h hne⟩)
            hw_ne hw_eq
          have hx_not : x' ∉ vs := fun h => hnot' ((hinv x' h).2 ⟨hxb₁, hx_ne2⟩)
          refine ⟨x' :: vs, PlanarChain.step hxC hxC_box h1 hx_not hadjC hvs, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨fun h => by rcases h with rfl | rfl; exact absurd rfl hxb₁; exact absurd rfl hx_ne2,
              fun _ => List.mem_cons_self⟩
          · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy').1 h),
              fun h => List.mem_cons_of_mem _ ((hinv y hy').2 h)⟩
        · exact absurd hEq hxb₁
        · have hadjC : CyclicAdj (C.boundary x') p_in (Port.boxW b₂) := by
            rw [hmap x' hv' hb' hxb₁, ← hpin_eq] at hadj'
            have hrb2 : renameBoxPort b₁ b₂ (Port.boxW b₂) = Port.boxW b₁ := by
              simp [renameBoxPort]
            rw [← hrb2] at hadj'
            exact cyclicAdj_map_reflect (renameBoxPort b₁ b₂) (hinj_map x' hv' hb' hxb₁)
              hpin_mem ((C.boundary_boxW x' hxC hxC_box b₂).mpr h3) hadj'
          obtain ⟨vs, hvs, hinv⟩ := ih (v := b₂) (w := w) (p_in := Port.boxW x') (p_out := p_out)
            (fun h => absurd rfl h)
            (fun _ => ⟨Or.inr rfl, rfl,
              (C.boundary_boxW b₂ hb₂ hb₂_box x').mpr (C.boxEdge_symm _ _ h3),
              fun h => absurd h hne.symm, fun _ h => hxb₁ (Port.boxW.inj h)⟩)
            hw_ne hw_eq
          have hx_not : x' ∉ vs := fun h => hnot' ((hinv x' h).2 ⟨hxb₁, hx_ne2⟩)
          refine ⟨x' :: vs, PlanarChain.step hxC hxC_box h3 hx_not hadjC hvs, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨fun h => by rcases h with rfl | rfl; exact absurd rfl hxb₁; exact absurd rfl hx_ne2,
              fun _ => List.mem_cons_self⟩
          · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy').1 h),
              fun h => List.mem_cons_of_mem _ ((hinv y hy').2 h)⟩
      · have hxu : C.boxEdge x' u' := by
          rcases he_info.2.2.2 with h1 | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · exact h1
          · exact absurd hEq hxb₁
          · exact absurd hEq hub₁
        have hadjC : CyclicAdj (C.boundary x') p_in (Port.boxW u') := by
          rw [hmap x' hv' hb' hxb₁, ← hpin_eq] at hadj'
          have hru : renameBoxPort b₁ b₂ (Port.boxW u') = Port.boxW u' := by
            simp [renameBoxPort, hu_ne2]
          rw [← hru] at hadj'
          exact cyclicAdj_map_reflect (renameBoxPort b₁ b₂) (hinj_map x' hv' hb' hxb₁)
            hpin_mem ((C.boundary_boxW x' hxC hxC_box u').mpr hxu) hadj'
        obtain ⟨vs, hvs, hinv⟩ := ih (v := u') (w := w) (p_in := Port.boxW x') (p_out := p_out)
          (fun _ => ⟨rfl, (C.boundary_boxW u' huC huC_box x').mpr (C.boxEdge_symm _ _ hxu),
            by simp [renameBoxPort, hx_ne2]⟩)
          (fun h => absurd h hub₁) hw_ne hw_eq
        have hx_not : x' ∉ vs := fun h => hnot' ((hinv x' h).2 ⟨hxb₁, hx_ne2⟩)
        refine ⟨x' :: vs, PlanarChain.step hxC hxC_box hxu hx_not hadjC hvs, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨fun h => by rcases h with rfl | rfl; exact absurd rfl hxb₁; exact absurd rfl hx_ne2,
            fun _ => List.mem_cons_self⟩
        · exact ⟨fun h => List.mem_cons_of_mem _ ((hinv y hy').1 h),
            fun h => List.mem_cons_of_mem _ ((hinv y hy').2 h)⟩

/-- Advance a `PlanarChain` across a planar cut along its first edge `(v, u)`. -/
private lemma planarChain_advance_head {C C' : ProofCircuit} {s v u w : ℕ} {rest : List ℕ}
    (hcut : IsCutStep true C C' v u)
    (hchain : PlanarChain C v (Port.swL s) w (Port.swR s) (v :: u :: rest)) :
    PlanarChain C' v (Port.swL s) (if w = u then v else w) (Port.swR s) (v :: rest) := by
  rcases hcut with ⟨hedge, _, hnodes, hisSw, _, hbox', hplanar⟩
  obtain ⟨⟨rest₁, rest₂, hrot₁, hrot₂, hrot'⟩, hmap⟩ := hplanar rfl
  obtain ⟨hvC, huC, hv_box, hu_box⟩ := C.boxEdge_mem v u hedge
  have hne : v ≠ u := fun h => C.boxEdge_irrefl v (h ▸ hedge)
  have hv' : v ∈ C'.nodes := by rw [hnodes]; exact Finset.mem_erase.mpr ⟨hne, hvC⟩
  have hv'_box : C'.isSwitch v = false := by rw [hisSw v hv']; exact hv_box
  have hmap_tail : ∀ {a b : ℕ} {p_in p_out : Port} {xs : List ℕ},
      PlanarChain C a p_in b p_out xs → v ∉ xs → u ∉ xs →
      PlanarChain C' a (renameBoxPort v u p_in) (if b = u then v else b) (renameBoxPort v u p_out) xs := by
    intro a b p_in p_out xs hxs hnv hnu
    induction hxs with
    | @single a' pin' pout' ha ha_box hadj =>
      have ha_ne1 : a' ≠ v := fun h => hnv (h ▸ List.mem_cons_self)
      have ha_ne2 : a' ≠ u := fun h => hnu (h ▸ List.mem_cons_self)
      have ha' : a' ∈ C'.nodes := by rw [hnodes]; exact Finset.mem_erase.mpr ⟨ha_ne2, ha⟩
      have ha'_box : C'.isSwitch a' = false := by rw [hisSw a' ha']; exact ha_box
      rw [if_neg ha_ne2]
      have hadj' : CyclicAdj (C'.boundary a') (renameBoxPort v u pin') (renameBoxPort v u pout') := by
        rw [hmap a' ha' ha'_box ha_ne1]
        exact cyclicAdj_map (renameBoxPort v u) hadj
      exact PlanarChain.single ha' ha'_box hadj'
    | @step a' b' c' pin' pout' ys ha ha_box hea hnot hadj hrest ih =>
      have ha_ne1 : a' ≠ v := fun h => hnv (h ▸ List.mem_cons_self)
      have ha_ne2 : a' ≠ u := fun h => hnu (h ▸ List.mem_cons_self)
      have hb_ne2 : b' ≠ u := fun h => by
        cases hrest with
        | single => exact hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
        | step => exact hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
      have ha' : a' ∈ C'.nodes := by rw [hnodes]; exact Finset.mem_erase.mpr ⟨ha_ne2, ha⟩
      have ha'_box : C'.isSwitch a' = false := by rw [hisSw a' ha']; exact ha_box
      have hb' : b' ∈ C'.nodes := by
        rw [hnodes]; exact Finset.mem_erase.mpr ⟨hb_ne2, (C.boxEdge_mem _ _ hea).2.1⟩
      have hea' : C'.boxEdge a' b' :=
        (hbox' a' b').mpr ⟨ha', hb', fun h => C.boxEdge_irrefl a' (h ▸ hea), Or.inl hea⟩
      have hadj' : CyclicAdj (C'.boundary a') (renameBoxPort v u pin') (Port.boxW b') := by
        rw [hmap a' ha' ha'_box ha_ne1]
        have hrb : renameBoxPort v u (Port.boxW b') = Port.boxW b' := by
          simp [renameBoxPort, hb_ne2]
        rw [← hrb]
        exact cyclicAdj_map (renameBoxPort v u) hadj
      have hra : renameBoxPort v u (Port.boxW a') = Port.boxW a' := by
        simp [renameBoxPort, ha_ne2]
      have ih' := ih (fun h => hnv (List.mem_cons_of_mem _ h))
        (fun h => hnu (List.mem_cons_of_mem _ h))
      rw [hra] at ih'
      exact PlanarChain.step ha' ha'_box hea' hnot hadj' ih'
  cases hchain with
  | step _ _ _ hnotv hadjv hrest =>
    cases hrest with
    | single _ _ hadju =>
      rw [if_pos rfl]
      have hadj_spl : CyclicAdj (rest₁ ++ rest₂) (Port.swL s) (Port.swR s) :=
        cyclicAdj_splice_join hrot₁ hrot₂ (C.boundary_nodup v hvC hv_box)
          (C.boundary_nodup u huC hu_box) (by simp) (by simp) hadjv hadju
      exact PlanarChain.single hv' hv'_box (cyclicAdj_of_cyclicRot (cyclicRot_symm hrot') hadj_spl)
    | @step _ z _ _ _ _ _ _ heuz hnotu hadju htail =>
      have hz_ne1 : z ≠ v := fun h => hnotv (List.mem_cons_of_mem _ (by
        cases htail with
        | single => exact h ▸ List.mem_cons_self
        | step => exact h ▸ List.mem_cons_self))
      have hz_ne2 : z ≠ u := fun h => C.boxEdge_irrefl u (h ▸ heuz)
      have hz' : z ∈ C'.nodes := by
        rw [hnodes]; exact Finset.mem_erase.mpr ⟨hz_ne2, (C.boxEdge_mem _ _ heuz).2.1⟩
      have hevz' : C'.boxEdge v z :=
        (hbox' v z).mpr ⟨hv', hz', hz_ne1.symm, Or.inr (Or.inl ⟨rfl, heuz⟩)⟩
      have hadj_spl : CyclicAdj (rest₁ ++ rest₂) (Port.swL s) (Port.boxW z) :=
        cyclicAdj_splice_join hrot₁ hrot₂ (C.boundary_nodup v hvC hv_box)
          (C.boundary_nodup u huC hu_box) (by simp) (by simp [hz_ne1]) hadjv hadju
      have hadjv' : CyclicAdj (C'.boundary v) (Port.swL s) (Port.boxW z) :=
        cyclicAdj_of_cyclicRot (cyclicRot_symm hrot') hadj_spl
      have hnv_tail : v ∉ rest := fun h => hnotv (List.mem_cons_of_mem _ h)
      have htail' := hmap_tail htail hnv_tail hnotu
      simp only [renameBoxPort, if_true] at htail'
      exact PlanarChain.step hv' hv'_box hevz' hnv_tail hadjv' htail'

/-- Planar sequentialization for single-switch circuits with `NoDeadEndBox` is equivalent to
    `IsDRNet` plus the existence of a `PlanarChain` between `auxL s` and `auxR s`. -/
private lemma singleSwitch_planar_iff {C : ProofCircuit} {s : ℕ}
    (hs : s ∈ C.nodes) (hnd : NoDeadEndBox C)
    (huniq : ∀ v ∈ C.nodes, C.isSwitch v = true ↔ v = s) :
    IsSequential true C ↔
      IsDRNet C ∧ ∃ vs, PlanarChain C (C.auxL s) (Port.swL s) (C.auxR s) (Port.swR s) vs := by
  have hs_sw : C.isSwitch s = true := (huniq s hs).mpr rfl
  constructor
  · intro hseq
    refine ⟨isSequential_sound C (isSequential_planar_to_nonplanar C hseq), ?_⟩
    induction hseq with
    | single hcard hboxes =>
      have := hboxes s hs
      rw [hs_sw] at this
      simp at this
    | @step C C' hstep hnext ih =>
      rcases hstep with ⟨b₁, b₂, hcut⟩ | ⟨s', b, habs⟩
      · have hs_ne2 : s ≠ b₂ := fun h => by
          have := (C.boxEdge_mem _ _ hcut.1).2.2.2
          rw [← h, hs_sw] at this; simp at this
        have hs' : s ∈ C'.nodes := by
          rw [hcut.2.2.1]; exact Finset.mem_erase.mpr ⟨hs_ne2, hs⟩
        have huniq' : ∀ v ∈ C'.nodes, C'.isSwitch v = true ↔ v = s := by
          intro v hv
          rw [hcut.2.2.2.1 v hv]
          exact huniq v (Finset.mem_of_mem_erase (hcut.2.2.1 ▸ hv))
        have hnd' : NoDeadEndBox C' := noDeadEnd_of_planarCut hnd hcut
        obtain ⟨vs', hchain'⟩ := ih hs' hnd' huniq' ((huniq' s hs').mpr rfl)
        have hsw_map := hcut.2.2.2.2.1 s hs' ((huniq' s hs').mpr rfl)
        have hend := C.sw_endpoints s hs hs_sw
        have hauxL_box : C.isSwitch (C.auxL s) = false :=
          Bool.eq_false_iff.mpr (fun h => hend.2.2.2.2.1 ((huniq _ hend.2.1).mp h))
        have hauxR_box : C.isSwitch (C.auxR s) = false :=
          Bool.eq_false_iff.mpr (fun h => hend.2.2.2.2.2.1 ((huniq _ hend.2.2.1).mp h))
        obtain ⟨vs, hvs, _⟩ := planarChain_reflect_cut hnd hcut hchain'
          (v := C.auxL s) (w := C.auxR s) (p_in := Port.swL s) (p_out := Port.swR s)
          (fun hne => by
            rw [hsw_map.2.1] at hne ⊢
            have hne2 : C.auxL s ≠ b₂ := fun h => hne (if_pos h)
            rw [if_neg hne2]
            exact ⟨rfl, (C.boundary_swL s hs hs_sw _ hend.2.1 hauxL_box).mpr rfl, rfl⟩)
          (fun heq => by
            rw [hsw_map.2.1] at heq
            refine ⟨?_, rfl, (C.boundary_swL s hs hs_sw _ hend.2.1 hauxL_box).mpr rfl,
              fun _ => by simp, fun _ => by simp⟩
            split_ifs at heq with h
            · exact Or.inr h
            · exact Or.inl heq)
          (fun hne => by
            rw [hsw_map.2.2] at hne ⊢
            have hne2 : C.auxR s ≠ b₂ := fun h => hne (if_pos h)
            rw [if_neg hne2]
            exact ⟨rfl, (C.boundary_swR s hs hs_sw _ hend.2.2.1 hauxR_box).mpr rfl, rfl⟩)
          (fun heq => by
            rw [hsw_map.2.2] at heq
            refine ⟨?_, rfl, (C.boundary_swR s hs hs_sw _ hend.2.2.1 hauxR_box).mpr rfl,
              fun _ => by simp, fun _ => by simp⟩
            split_ifs at heq with h
            · exact Or.inr h
            · exact Or.inl heq)
        exact ⟨vs, hvs⟩
      · have hs_eq : s' = s := (huniq s' habs.1).mp habs.2.1
        subst s'
        have hL : C.auxL s = b := habs.2.2.2.2.1
        have hR : C.auxR s = b := habs.2.2.2.2.2.1
        have hadj : CyclicAdj (C.boundary b) (Port.swL s) (Port.swR s) :=
          habs.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
        rw [hL, hR]
        exact ⟨[b], PlanarChain.single habs.2.2.1 habs.2.2.2.1 hadj⟩
  · rintro ⟨hdr, vs, hchain⟩
    induction hlen : vs.length using Nat.strong_induction_on generalizing C vs with
    | h n ih =>
      generalize hL_eq : C.auxL s = xL at hchain
      generalize hR_eq : C.auxR s = xR at hchain
      generalize hpL_eq : Port.swL s = pL at hchain
      generalize hpR_eq : Port.swR s = pR at hchain
      cases hchain with
      | single hv hb hadj =>
        subst hpL_eq hpR_eq
        obtain ⟨C', habs_np, hdr', hboxes'⟩ := mkSwAbsorb hs huniq hdr hL_eq hR_eq
        have habs_p : IsSwAbsorbStep true C C' s xL :=
          ⟨habs_np.1, habs_np.2.1, habs_np.2.2.1, habs_np.2.2.2.1, habs_np.2.2.2.2.1,
            habs_np.2.2.2.2.2.1, habs_np.2.2.2.2.2.2.1, habs_np.2.2.2.2.2.2.2.1,
            habs_np.2.2.2.2.2.2.2.2.1, habs_np.2.2.2.2.2.2.2.2.2.1,
            habs_np.2.2.2.2.2.2.2.2.2.2.1, habs_np.2.2.2.2.2.2.2.2.2.2.2.1,
            habs_np.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ => hadj⟩
        exact IsSequential.step (Or.inr ⟨s, xL, habs_p⟩)
          ((switchingFree_complete C' hboxes').mpr hdr')
      | @step _ u _ _ _ tail hv hb hedge hnotv hadjv hrest =>
        subst hL_eq hR_eq hpL_eq hpR_eq
        cases tail with
        | nil =>
          cases hrest
        | cons u' rest =>
          have hu_eq : u' = u := by
            cases hrest <;> rfl
          subst u'
          obtain ⟨C', hcut, hdr'⟩ := mkCutCircuit hdr hedge
          have huC : u ∈ C.nodes := (C.boxEdge_mem _ _ hedge).2.1
          have hs_ne_u : s ≠ u := fun h => by
            have := (C.boxEdge_mem _ _ hedge).2.2.2
            rw [← h, hs_sw] at this; simp at this
          have hs' : s ∈ C'.nodes := by
            rw [hcut.2.2.1]; exact Finset.mem_erase.mpr ⟨hs_ne_u, hs⟩
          have huniq' : ∀ v ∈ C'.nodes, C'.isSwitch v = true ↔ v = s := by
            intro v hv'
            rw [hcut.2.2.2.1 v hv']
            exact huniq v (Finset.mem_of_mem_erase (hcut.2.2.1 ▸ hv'))
          have hnd' : NoDeadEndBox C' := noDeadEnd_of_planarCut hnd hcut
          have hsw_map := hcut.2.2.2.2.1 s hs' ((huniq' s hs').mpr rfl)
          have hne_vu : C.auxL s ≠ u := fun h => C.boxEdge_irrefl _ (h ▸ hedge)
          have hchain' := planarChain_advance_head hcut
            (PlanarChain.step hv hb hedge hnotv hadjv hrest)
          have hL' : C'.auxL s = C.auxL s := by rw [hsw_map.2.1, if_neg hne_vu]
          rw [← hsw_map.2.2, ← hL'] at hchain'
          have hlen' : (C'.auxL s :: rest).length < n := by
            rw [← hlen]; simp
          exact IsSequential.step (Or.inl ⟨C.auxL s, u, hcut⟩)
            (ih (C'.auxL s :: rest).length hlen' hs' hnd' huniq' ((huniq' s hs').mpr rfl)
              hdr' (C'.auxL s :: rest) hchain' rfl)

end SingleSwitch

end OMA.P_mo_426473

theorem OMA.solution : type_of% @OMA.S_mo_426473.main :=
  ⟨OMA.P_mo_426473.isSequential_planar_to_nonplanar,
   OMA.P_mo_426473.isSequential_sound,
   OMA.P_mo_426473.switchingFree_complete,
   ⟨OMA.P_mo_426473.bcstNet, OMA.P_mo_426473.bcstNet_counterexample⟩,
   fun _ _ hs hnd huniq =>
     ⟨OMA.P_mo_426473.singleSwitch_nonplanar_iff hs huniq,
      OMA.P_mo_426473.singleSwitch_planar_iff hs hnd huniq⟩⟩
