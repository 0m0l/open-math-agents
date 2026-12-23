import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1

-- The two-relation proof and the colour enumeration are adapted from
-- @gdyan2022, https://github.com/lefttosolve2/open-math-agents/pull/30164 .
-- This specializes the finite two-colour theorem of Sands, Sauer and Woodrow.
open Relation OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- A finite nonempty subset of a preorder contains a minimal equivalence class. -/
private theorem source_in {V : Type} [Fintype V] (S : Set V) (hn : S.Nonempty)
    (R : V → V → Prop) (hr : ∀ u, R u u)
    (ht : ∀ {u v w}, R u v → R v w → R u w) :
    ∃ x ∈ S, ∀ y ∈ S, R y x → R x y := by
  classical
  let cone (x : V) := Finset.univ.filter (R x)
  obtain ⟨x,hx,hmax⟩ := (Finset.univ.filter (fun x => x ∈ S)).exists_max_image (fun x => (cone x).card)
    (by obtain ⟨u,hu⟩ := hn; exact ⟨u, by simpa using hu⟩)
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  intro y hy hyx
  by_contra hxy
  have sub : cone x ⊆ cone y := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht hyx (Finset.mem_filter.mp hz).2⟩
  have strict : cone x ⊂ cone y := (Finset.ssubset_iff_of_subset sub).mpr
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr y⟩,
       fun h => hxy (Finset.mem_filter.mp h).2⟩
  exact (Finset.card_lt_card strict).not_ge (hmax y (by simpa using hy))

/-- Finite tournament case of the two-colour theorem of Sands, Sauer and Woodrow.
The two preorders are the reflexive transitive closures of the two colour classes. -/
private theorem two_relations {V : Type} [Fintype V] (S : Set V) (hn : S.Nonempty)
    (R B : V → V → Prop) (rr : ∀ x, R x x) (br : ∀ x, B x x)
    (rt : ∀ {a b c}, R a b → R b c → R a c)
    (bt : ∀ {a b c}, B a b → B b c → B a c)
    (total : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ B x y ∨ R y x ∨ B y x) :
    ∃ x ∈ S, ∀ y ∈ S, R x y ∨ B x y := by
  let good : Set V := {x | x ∈ S ∧ ∀ y ∈ S, R y x → R x y ∨ B x y}
  have existsGood : good.Nonempty := by
    obtain ⟨x,hx,h⟩ := source_in S hn R rr rt
    exact ⟨x,hx,fun y hy hyx => Or.inl (h y hy hyx)⟩
  obtain ⟨x,hx,hmax⟩ := source_in good existsGood B br bt
  refine ⟨x,hx.1,?_⟩
  by_contra h
  let missed : Set V := {y | y ∈ S ∧ ¬ (R x y ∨ B x y)}
  have missNonempty : missed.Nonempty := by
    push Not at h
    obtain ⟨y,hy,hr,hb⟩ := h
    exact ⟨y,hy,not_or.mpr ⟨hr,hb⟩⟩
  obtain ⟨y,hy,hred⟩ := source_in missed missNonempty R rr rt
  have byx : B y x := by
    rcases total x hx.1 y hy.1 with h | h | h | h
    · exact False.elim (hy.2 (Or.inl h))
    · exact False.elim (hy.2 (Or.inr h))
    · exact False.elim (hy.2 (hx.2 y hy.1 h))
    · exact h
  have yg : y ∈ good := by
    refine ⟨hy.1,?_⟩
    intro z hz hzy
    by_contra bad
    have zm : z ∈ missed := by
      refine ⟨hz,?_⟩
      rintro (hxz | hxz)
      · exact hy.2 (Or.inl (rt hxz hzy))
      · exact bad (Or.inr (bt byx hxz))
    exact bad (Or.inl (hred z zm hzy))
  exact hy.2 (Or.inr (hmax y yg byx))

private theorem two_other (a : Fin 3) : ∃ r b : Fin 3, ∀ k : Fin 3, k ≠ a → k = r ∨ k = b := by
  fin_cases a
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem OMA.solution :
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1.H1 := by
  intro V _ _ G col _ tour _ _ omitted
  obtain ⟨k, missing⟩ := omitted
  obtain ⟨r, b, colors⟩ := two_other k
  let E (c : Fin 3) (x y : V) := G.Adj x y ∧ col x y = c
  have pair {u v : V} (arc : G.Adj u v) :
      ReflTransGen (E r) u v ∨ ReflTransGen (E b) u v := by
    obtain h | h := colors (col u v) (missing u v arc)
    · exact .inl (.single ⟨arc, h⟩)
    · exact .inr (.single ⟨arc, h⟩)
  have total (u : V) (_ : u ∈ (Set.univ : Set V)) (v : V) (_ : v ∈ (Set.univ : Set V)) :
      ReflTransGen (E r) u v ∨ ReflTransGen (E b) u v ∨
      ReflTransGen (E r) v u ∨ ReflTransGen (E b) v u := by
    by_cases h : u = v
    · subst v
      exact .inl .refl
    by_cases uv : G.Adj u v
    · rcases pair uv with hr | hb
      · exact .inl hr
      · exact .inr (.inl hb)
    · exact .inr (.inr (pair ((tour.2 v u (Ne.symm h)).mpr uv)))
  obtain ⟨v, _, reaches⟩ := two_relations Set.univ Set.univ_nonempty
    (ReflTransGen (E r)) (ReflTransGen (E b)) (fun _ => .refl) (fun _ => .refl)
    (fun h h' => h.trans h') (fun h h' => h.trans h') total
  refine .inr ⟨v, fun w hw => ?_⟩
  rcases reaches w (Set.mem_univ w) with h | h
  · exact ⟨r, (reflTransGen_iff_eq_or_transGen.mp h).resolve_left hw⟩
  · exact ⟨b, (reflTransGen_iff_eq_or_transGen.mp h).resolve_left hw⟩
