import FormalConjectures.Wikipedia.GyarfasSumnerConjecture

/- Shorter proof of Gyárfás's χ-boundedness theorem for paths via single-parameter induction
on the length of an induced path starting at a fixed root vertex `v₀` (using `Fin.cons` instead
of maintaining a partial path embedding). -/

open SimpleGraph GyarfasSumnerConjecture

private def gBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => (n - 1) * (gBound n ω + 1)

private lemma colorable_of_hom {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : G →g H) (hc : H.Colorable k) : G.Colorable k :=
  ⟨hc.some.comp f⟩

private lemma colorable_of_components {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : ∀ c : G.ConnectedComponent, (G.induce c.supp).Colorable k) : G.Colorable k := by
  have cast {c₁ c₂ : G.ConnectedComponent} (e : c₁ = c₂) (v : V) (hv : v ∈ c₂.supp) :
      (h c₂).some ⟨v, hv⟩ = (h c₁).some ⟨v, e ▸ hv⟩ := by subst e; rfl
  refine ⟨⟨fun v => (h (G.connectedComponentMk v)).some ⟨v, rfl⟩, fun {u v} huv => ?_⟩⟩
  have e : G.connectedComponentMk u = G.connectedComponentMk v := ConnectedComponent.eq.mpr huv.reachable
  rw [cast e v rfl]
  exact (h _).some.valid (v := ⟨u, rfl⟩) (w := ⟨v, e.symm⟩) huv

private lemma colorable_split {V : Type} {G : SimpleGraph V} (P : V → Prop) {k₁ k₂ : ℕ}
    (h₁ : (G.induce {v | P v}).Colorable k₁) (h₂ : (G.induce {v | ¬ P v}).Colorable k₂) :
    G.Colorable (k₁ + k₂) := by
  classical
  let f : V → Fin k₁ ⊕ Fin k₂ := fun v =>
    if hv : P v then Sum.inl (h₁.some ⟨v, hv⟩) else Sum.inr (h₂.some ⟨v, hv⟩)
  refine ⟨⟨fun v => finSumFinEquiv (f v), fun {u v} huv => finSumFinEquiv.injective.ne ?_⟩⟩
  dsimp [f]
  by_cases hu : P u <;> by_cases hv : P v <;> simp [hu, hv]
  · exact h₁.some.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
  · exact h₂.some.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv

private lemma cross_edge {V : Type} {G : SimpleGraph V} {P : V → Prop} {u v : V}
    (w : G.Walk u v) (hu : ¬ P u) (hv : P v) : ∃ a b, G.Adj a b ∧ ¬ P a ∧ P b := by
  induction w with
  | nil => exact (hu hv).elim
  | @cons x y _ hxy _ ih =>
    by_cases hy : P y
    · exact ⟨x, y, hxy, hu, hy⟩
    · exact ih hy hv

private lemma reach_comp {V : Type} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {u v : V} (w : G.Walk u v) (hu : G.connectedComponentMk u = c) :
    (G.induce c.supp).Reachable ⟨u, hu⟩ ⟨v, (ConnectedComponent.eq.mpr w.reachable).symm.trans hu⟩ := by
  induction w with
  | nil => exact .refl _
  | @cons x y z hxy p ih =>
    have hy : G.connectedComponentMk y = c := (ConnectedComponent.eq.mpr hxy.reachable).symm.trans hu
    exact (show (G.induce c.supp).Adj ⟨x, hu⟩ ⟨y, hy⟩ from hxy).reachable.trans (ih hy)

private lemma chi_preconn (c : ℕ) : ∀ d {V : Type} (G : SimpleGraph V),
    G.Preconnected →
    (∀ v : V, (G.induce (G.neighborSet v)).Colorable c) →
    (∃ v₀ : V, ¬ ∃ f : pathGraph (d + 1) ↪g G, f 0 = v₀) →
    G.Colorable (d * (c + 1)) := by
  intro d; induction d with
  | zero =>
    rintro V G _ _ ⟨v₀, hv₀⟩
    exact (hv₀ ⟨⟨⟨fun _ => v₀, fun _ _ _ => Fin.ext (by omega)⟩,
      fun {a b} => by simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩, rfl⟩).elim
  | succ d ih =>
    rintro V G hconn hnb ⟨v₀, hv₀⟩
    let P : V → Prop := fun v => v = v₀ ∨ G.Adj v₀ v
    have hP : (G.induce {v | P v}).Colorable (1 + c) :=
      colorable_split (fun x : {v | P v} => x.1 = v₀)
        ⟨⟨fun _ => 0, fun {a b} hab => by
          have h : G.Adj a.1.1 b.1.1 := hab
          rw [a.2, b.2] at h
          exact (G.loopless.irrefl v₀ h).elim⟩⟩
        (colorable_of_hom ⟨fun x => ⟨x.1.1, x.1.2.resolve_left x.2⟩, fun h => h⟩ (hnb v₀))
    have hR : (G.induce {v | ¬ P v}).Colorable (d * (c + 1)) :=
      colorable_of_components fun comp => by
        let Q : V → Prop := fun u => ∃ hu : ¬ P u, (G.induce {v | ¬ P v}).connectedComponentMk ⟨u, hu⟩ = comp
        obtain ⟨⟨y, hyR⟩, hyc⟩ := comp.nonempty_supp
        obtain ⟨walk⟩ := hconn v₀ y
        obtain ⟨w, z, hwz, hnw, hzQ⟩ := cross_edge (P := Q) walk (fun ⟨h, _⟩ => h (Or.inl rfl)) ⟨hyR, hyc⟩
        have hvw : G.Adj v₀ w := by
          have hne : w ≠ v₀ := fun e => hzQ.1 (Or.inr (e ▸ hwz))
          by_contra hna
          have hwR : ¬ P w := fun h => h.elim hne hna
          exact hnw ⟨hwR,
            (ConnectedComponent.eq.mpr (show (G.induce {v | ¬ P v}).Adj ⟨w, hwR⟩ ⟨z, hzQ.1⟩ from hwz).reachable).trans hzQ.2⟩
        let H := G.induce {u | u = w ∨ Q u}
        have hHconn : H.Preconnected := by
          have toW : ∀ x : {u | u = w ∨ Q u}, H.Reachable ⟨w, Or.inl rfl⟩ x := fun ⟨u, hu⟩ => by
            rcases hu with rfl | huQ
            · exact .refl _
            · obtain ⟨p⟩ := ConnectedComponent.eq.mp (hzQ.2.trans huQ.2.symm)
              have hr := reach_comp p hzQ.2
              let φ : ((G.induce {v | ¬ P v}).induce comp.supp) →g H :=
                ⟨fun t => ⟨t.1.1, Or.inr ⟨t.1.2, t.2⟩⟩, fun h => h⟩
              exact (show H.Adj ⟨w, Or.inl rfl⟩ ⟨z, Or.inr hzQ⟩ from hwz).reachable.trans (hr.map φ)
          exact fun a b => (toW a).symm.trans (toW b)
        have hHnb : ∀ x, (H.induce (H.neighborSet x)).Colorable c := fun x =>
          colorable_of_hom ⟨fun t => ⟨t.1.1, t.2⟩, fun h => h⟩ (hnb x.1)
        have hHno : ¬ ∃ f : pathGraph (d + 1) ↪g H, f 0 = ⟨w, Or.inl rfl⟩ := by
          rintro ⟨f, hf0⟩
          have hne0 : ∀ i : Fin (d + 1), (f i).1 ≠ v₀ := fun i e => by
            rcases (f i).2 with hw | hQ
            · rw [hw] at e; rw [e] at hvw; exact G.loopless.irrefl v₀ hvw
            · exact hQ.1 (Or.inl e)
          have h0 (i : Fin (d + 1)) : G.Adj v₀ (f i).1 ↔ i = 0 := by
            by_cases hi : i = 0
            · subst hi; simp [congrArg Subtype.val hf0, hvw]
            · have hiw : (f i).1 ≠ w := fun e =>
                hi (f.injective (Subtype.ext (e.trans (congrArg Subtype.val hf0).symm)))
              exact ⟨fun h => (((f i).2.resolve_left hiw).1 (Or.inr h)).elim, fun h => (hi h).elim⟩
          let g : Fin (d + 2) → V := Fin.cons v₀ (fun i => (f i).1)
          refine hv₀ ⟨⟨⟨g, ?_⟩, ?_⟩, rfl⟩
          · intro a b
            refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro hab
            · rfl
            · exact (hne0 b (by simpa [g] using hab.symm)).elim
            · exact (hne0 a (by simpa [g] using hab)).elim
            · exact congrArg Fin.succ (f.injective (Subtype.ext (by simpa [g] using hab)))
          · intro a b
            change G.Adj (g a) (g b) ↔ _
            refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
            · simp
            · simp only [g, Fin.cons_zero, Fin.cons_succ, h0, pathGraph_adj, Fin.val_zero, Fin.val_succ]
              exact ⟨fun h => by subst h; simp, fun h => Fin.ext (by rw [Fin.val_zero]; omega)⟩
            · rw [G.adj_comm]
              simp only [g, Fin.cons_zero, Fin.cons_succ, h0, pathGraph_adj, Fin.val_zero, Fin.val_succ]
              exact ⟨fun h => by subst h; simp, fun h => Fin.ext (by rw [Fin.val_zero]; omega)⟩
            · simp only [g, Fin.cons_succ]
              exact f.map_rel_iff.trans (by simp [pathGraph_adj])
        exact colorable_of_hom ⟨fun t => ⟨t.1.1, Or.inr ⟨t.1.2, t.2⟩⟩, fun h => h⟩
          (ih H hHconn hHnb ⟨⟨w, Or.inl rfl⟩, hHno⟩)
    rw [show (d + 1) * (c + 1) = (1 + c) + d * (c + 1) by ring]
    exact colorable_split P hP hR

private lemma main_col {n : ℕ} (hn : 1 ≤ n) : ∀ ω {V : Type} (G : SimpleGraph V),
    ¬ IsIndContained (pathGraph n) G → G.CliqueFree (ω + 1) → G.Colorable (gBound n ω) := by
  intro ω; induction ω with
  | zero =>
    intro V G _ hcf
    have hE : IsEmpty V := ⟨fun v => hcf {v} (isNClique_singleton.mpr rfl)⟩
    exact ⟨⟨fun v => hE.elim v, fun {a} => hE.elim a⟩⟩
  | succ ω ih =>
    intro V G hfree hcf
    classical
    have hnb (v : V) : (G.induce (G.neighborSet v)).Colorable (gBound n ω) := by
      refine ih (G.induce (G.neighborSet v))
        (fun ⟨e⟩ => hfree ⟨⟨⟨fun w => (e w).1, fun _ _ h => e.injective (Subtype.ext h)⟩,
          fun {_ _} => e.map_rel_iff⟩⟩) fun t ht => ?_
      let t' := t.map ⟨Subtype.val, Subtype.val_injective⟩
      have hv : v ∉ t' := fun h => by
        rcases Finset.mem_map.mp h with ⟨⟨u, hu⟩, _, huv⟩
        exact G.loopless.irrefl v (huv ▸ hu)
      refine hcf (insert v t') ⟨fun a ha b hb hab => ?_, by rw [Finset.card_insert_of_notMem hv, Finset.card_map, ht.card_eq]⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, t', Finset.mem_map,
        Function.Embedding.coeFn_mk] at ha hb
      rcases ha with rfl | ⟨⟨a', ha'⟩, ha't, rfl⟩ <;> rcases hb with rfl | ⟨⟨b', hb'⟩, hb't, rfl⟩
      · exact (hab rfl).elim
      · exact hb'
      · exact ha'.symm
      · exact ht.isClique ha't hb't fun h => hab (congrArg Subtype.val h)
    refine colorable_of_components fun comp => ?_
    obtain ⟨v₀, hv₀⟩ := comp.nonempty_supp
    have hconn : (G.induce comp.supp).Preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
      obtain ⟨w⟩ := ConnectedComponent.eq.mp (hu.trans hv.symm)
      exact reach_comp w hu
    have hno : ¬ ∃ f : pathGraph ((n - 1) + 1) ↪g G.induce comp.supp, f 0 = ⟨v₀, hv₀⟩ := by
      rintro ⟨f, _⟩
      have hn1 : (n - 1) + 1 = n := by omega
      exact hfree (hn1 ▸ ⟨⟨⟨fun i => (f i).1, fun _ _ h => f.injective (Subtype.ext h)⟩,
        fun {_ _} => f.map_rel_iff⟩⟩)
    exact chi_preconn (gBound n ω) (n - 1) (G.induce comp.supp) hconn
      (fun x => colorable_of_hom ⟨fun t => ⟨t.1.1, t.2⟩, fun h => h⟩ (hnb x.1))
      ⟨⟨v₀, hv₀⟩, hno⟩

theorem OMA.solution : type_of% @GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path := by
  intro n
  cases n with
  | zero =>
    exact ⟨fun _ => 0, fun G _ hfree =>
      (hfree ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩, fun {a} => a.elim0⟩⟩).elim⟩
  | succ n =>
    exact ⟨gBound (n + 1), fun G _ hfree =>
      (main_col (by omega) G.cliqueNum G hfree fun t ht => by
        have := ht.isClique.card_le_cliqueNum; have := ht.card_eq; omega).chromaticNumber_le⟩
