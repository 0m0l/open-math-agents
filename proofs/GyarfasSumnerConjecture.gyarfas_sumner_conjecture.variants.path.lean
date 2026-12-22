import FormalConjectures.Wikipedia.GyarfasSumnerConjecture

open SimpleGraph GyarfasSumnerConjecture

private def gBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => 1 + (n - 2) * gBound n ω

private def compSet {V : Type} (G : SimpleGraph V) (R : Set V) (c : (G.induce R).ConnectedComponent) : Set V :=
  {v | ∃ hv : v ∈ R, (G.induce R).connectedComponentMk ⟨v, hv⟩ = c}

private lemma preconn_comp {V : Type} (G : SimpleGraph V) (R : Set V) (c : (G.induce R).ConnectedComponent) :
    (G.induce (compSet G R c)).Preconnected := fun ⟨u, huR, hu⟩ ⟨v, hvR, hv⟩ => by
  obtain ⟨w⟩ := ConnectedComponent.eq.mp (hu.trans hv.symm)
  have lift {a b : R} (p : (G.induce R).Walk a b) :
      ∀ (ha : (G.induce R).connectedComponentMk a = c) (hb : (G.induce R).connectedComponentMk b = c),
        (G.induce (compSet G R c)).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := by
    induction p with
    | nil => exact fun _ _ => Reachable.refl _
    | @cons a a' b hadj q ih =>
      intro ha hb
      have ha' : (G.induce R).connectedComponentMk a' = c := (ConnectedComponent.eq.mpr hadj.reachable).symm.trans ha
      exact (show (G.induce (compSet G R c)).Adj ⟨a.1, a.2, ha⟩ ⟨a'.1, a'.2, ha'⟩ from hadj).reachable.trans (ih ha' hb)
  exact lift w hu hv

private lemma col_comps {V : Type} (G : SimpleGraph V) (R : Set V) {k : ℕ}
    (h : ∀ c : (G.induce R).ConnectedComponent, (G.induce (compSet G R c)).Colorable k) :
    (G.induce R).Colorable k := by
  let col c := Classical.choice (h c)
  have hcg {c₁ c₂ : (G.induce R).ConnectedComponent} (e : c₁ = c₂) (v : V) (hv : v ∈ compSet G R c₂) :
      col c₂ ⟨v, hv⟩ = col c₁ ⟨v, e ▸ hv⟩ := by subst e; rfl
  refine ⟨⟨fun x => col ((G.induce R).connectedComponentMk x) ⟨x.1, x.2, rfl⟩, fun {x y} hxy => ?_⟩⟩
  have e : (G.induce R).connectedComponentMk x = (G.induce R).connectedComponentMk y := ConnectedComponent.eq.mpr hxy.reachable
  rw [hcg e y.1 ⟨y.2, rfl⟩]
  exact (col _).valid (v := ⟨x.1, x.2, rfl⟩) (w := ⟨y.1, e ▸ (⟨y.2, rfl⟩ : y.1 ∈ compSet G R _)⟩) hxy

private lemma col_union {V : Type} {G : SimpleGraph V} (C S₁ : Set V) {k₁ k₂ : ℕ}
    (h₁ : (G.induce S₁).Colorable k₁) (h₂ : (G.induce (C \ S₁)).Colorable k₂) :
    (G.induce C).Colorable (k₁ + k₂) := by
  classical
  obtain ⟨c₁⟩ := h₁; obtain ⟨c₂⟩ := h₂
  refine ⟨⟨fun x => if hx : x.1 ∈ S₁ then Fin.castAdd k₂ (c₁ ⟨x.1, hx⟩) else Fin.natAdd k₁ (c₂ ⟨x.1, x.2, hx⟩), fun {x y} hxy => ?_⟩⟩
  by_cases hx : x.1 ∈ S₁ <;> by_cases hy : y.1 ∈ S₁ <;> simp only [hx, hy, ↓reduceDIte] <;> intro he
  · exact c₁.valid (v := ⟨x.1, hx⟩) (w := ⟨y.1, hy⟩) hxy (Fin.ext (by simpa using congrArg Fin.val he))
  · have := congrArg Fin.val he; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; have := (c₁ ⟨x.1, hx⟩).isLt; omega
  · have := congrArg Fin.val he; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; have := (c₁ ⟨y.1, hy⟩).isLt; omega
  · exact c₂.valid (v := ⟨x.1, x.2, hx⟩) (w := ⟨y.1, y.2, hy⟩) hxy (Fin.ext (by have := congrArg Fin.val he; simp only [Fin.val_natAdd] at this; omega))

private lemma adj_comp_sdiff {V : Type} {G : SimpleGraph V} {C N : Set V}
    (hNC : N ⊆ C) (hN : N.Nonempty) (hconn : (G.induce C).Preconnected)
    (c : (G.induce (C \ N)).ConnectedComponent) : ∃ w ∈ N, ∃ z ∈ compSet G (C \ N) c, G.Adj w z := by
  classical
  obtain ⟨x, hxN⟩ := hN; obtain ⟨⟨y, hyR⟩, hyc⟩ := c.nonempty_supp
  obtain ⟨p⟩ := hconn ⟨x, hNC hxN⟩ ⟨y, hyR.1⟩
  have cross {a b : C} (q : (G.induce C).Walk a b) :
      a.1 ∉ compSet G (C \ N) c → b.1 ∈ compSet G (C \ N) c →
      ∃ u v : C, (G.induce C).Adj u v ∧ u.1 ∉ compSet G (C \ N) c ∧ v.1 ∈ compSet G (C \ N) c := by
    induction q with
    | nil => exact fun ha hb => (ha hb).elim
    | @cons a a' b hadj q ih =>
      intro ha hb; by_cases h : a'.1 ∈ compSet G (C \ N) c
      · exact ⟨a, a', hadj, ha, h⟩
      · exact ih h hb
  obtain ⟨u, v, huv, hu, hv⟩ := cross p (fun ⟨hR, _⟩ => hR.2 hxN) ⟨hyR, hyc⟩
  refine ⟨u.1, by_contra fun huN => hu ⟨⟨u.2, huN⟩, (ConnectedComponent.eq.mpr (show (G.induce (C \ N)).Adj ⟨u.1, u.2, huN⟩ ⟨v.1, hv.1⟩ from huv).reachable).trans hv.2⟩,
    v.1, hv, huv⟩

private def extPath {V : Type} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) (p : pathGraph r ↪g G) (w : V)
    (hnot : ∀ i : Fin r, p i ≠ w) (hprev : ∀ i : Fin r, i.1 + 1 < r → ¬G.Adj (p i) w)
    (hlast : G.Adj (p ⟨r - 1, by omega⟩) w) : pathGraph (r + 1) ↪g G :=
  ⟨⟨fun j => if h : j.1 < r then p ⟨j.1, h⟩ else w, fun i j hij => by
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [hi, hj, ↓reduceDIte] at hij
      · exact Fin.ext (Fin.mk.inj (p.inj' hij))
      · exact (hnot ⟨i.1, hi⟩ hij).elim
      · exact (hnot ⟨j.1, hj⟩ hij.symm).elim
      · exact Fin.ext (by omega)⟩,
   fun {i j} => by
    change G.Adj (if h : i.1 < r then p ⟨i.1, h⟩ else w) (if h : j.1 < r then p ⟨j.1, h⟩ else w) ↔ _
    rw [pathGraph_adj]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [hi, hj, ↓reduceDIte]
    · rw [p.map_rel_iff, pathGraph_adj]
    · by_cases hlt : i.1 + 1 < r
      · exact ⟨fun h => (hprev ⟨i.1, hi⟩ hlt h).elim, fun h => by omega⟩
      · rw [show (⟨i.1, hi⟩ : Fin r) = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact ⟨fun _ => Or.inl (by omega), fun _ => hlast⟩
    · by_cases hlt : j.1 + 1 < r
      · exact ⟨fun h => (hprev ⟨j.1, hj⟩ hlt h.symm).elim, fun h => by omega⟩
      · rw [show (⟨j.1, hj⟩ : Fin r) = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact ⟨fun _ => Or.inr (by omega), fun _ => hlast.symm⟩
    · exact ⟨fun h => (G.loopless.irrefl w h).elim, fun h => by omega⟩⟩

private lemma gyarfas_peel {n c : ℕ} (hn : 2 ≤ n) {V : Type} {G : SimpleGraph V}
    (hfree : ¬IsIndContained (pathGraph n) G)
    (hnb : ∀ (v : V) (S : Set V), (∀ u ∈ S, G.Adj v u) → (G.induce S).Colorable c) :
    ∀ (d r : ℕ) (hr : 1 ≤ r), r + d = n - 1 → ∀ (p : pathGraph r ↪g G) (C : Set V),
      (G.induce C).Preconnected → (∀ i : Fin r, p i ∉ C) →
      (∀ i : Fin r, i.1 + 1 < r → ∀ u ∈ C, ¬G.Adj (p i) u) →
      (∃ u ∈ C, G.Adj (p ⟨r - 1, by omega⟩) u) → (G.induce C).Colorable (d * c) := by
  intro d; induction d with
  | zero =>
    intro r hr hrd p C _ hdisj hprev ⟨u, huC, hadj⟩
    have hrn : r + 1 = n := by omega
    exact (hfree (hrn ▸ ⟨extPath hr p u (fun i e => hdisj i (e ▸ huC)) (fun i hi => hprev i hi u huC) hadj⟩)).elim
  | succ d ih =>
    intro r hr hrd p C hconn hdisj hprev ⟨u₀, hu₀C, hu₀⟩
    let lastV := p ⟨r - 1, by omega⟩
    let NC : Set V := {u ∈ C | G.Adj lastV u}
    have hcolR : (G.induce (C \ NC)).Colorable (d * c) := col_comps G (C \ NC) fun comp => by
      let C' := compSet G (C \ NC) comp
      obtain ⟨w, hwNC, z, hzC', hwz⟩ := adj_comp_sdiff (N := NC) (fun _ h => h.1) ⟨u₀, hu₀C, hu₀⟩ hconn comp
      let p' := extPath hr p w (fun i e => hdisj i (e ▸ hwNC.1)) (fun i hi => hprev i hi w hwNC.1) hwNC.2
      refine ih (r + 1) (by omega) (by omega) p' C' (preconn_comp G (C \ NC) comp) (fun i hiC' => ?_) (fun i hi u huC' => ?_) ⟨z, hzC', ?_⟩
      · by_cases hir : i.1 < r
        · exact hdisj ⟨i.1, hir⟩ (show p ⟨i.1, hir⟩ ∈ C by rw [← (dif_pos hir : p' i = p ⟨i.1, hir⟩)]; exact hiC'.1.1)
        · exact hiC'.1.2 (by rw [show p' i = w from dif_neg hir]; exact hwNC)
      · have hir : i.1 < r := by omega
        rw [show p' i = p ⟨i.1, hir⟩ from dif_pos hir]
        by_cases hlt : i.1 + 1 < r
        · exact hprev ⟨i.1, hir⟩ hlt u huC'.1.1
        · rw [show (⟨i.1, hir⟩ : Fin r) = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact fun h => huC'.1.2 ⟨huC'.1.1, h⟩
      · rw [show p' ⟨r + 1 - 1, by omega⟩ = w from dif_neg (by dsimp; omega)]; exact hwz
    simpa [add_mul, add_comm] using col_union C NC (hnb lastV NC fun _ h => h.2) hcolR

private lemma main_col {n : ℕ} (hn : 2 ≤ n) : ∀ ω {V : Type} (G : SimpleGraph V),
    ¬IsIndContained (pathGraph n) G → G.CliqueFree (ω + 1) → G.Colorable (gBound n ω) := by
  intro ω; induction ω with
  | zero =>
    intro V G _ hcf
    have hE : IsEmpty V := ⟨fun v => hcf {v} (isNClique_singleton.mpr rfl)⟩
    exact ⟨⟨fun v => hE.elim v, fun {a} => hE.elim a⟩⟩
  | succ ω ih =>
    intro V G hfree hcf
    classical
    have hnb (v : V) (S : Set V) (hS : ∀ u ∈ S, G.Adj v u) : (G.induce S).Colorable (gBound n ω) := by
      refine ih (G.induce S) (fun ⟨e⟩ => hfree ⟨⟨⟨fun w => (e w).1, fun _ _ h => e.injective (Subtype.ext h)⟩, fun {_ _} => e.map_rel_iff⟩⟩) fun t ht => ?_
      let t' := t.map ⟨Subtype.val, Subtype.val_injective⟩
      have hv : v ∉ t' := fun h => by rcases Finset.mem_map.mp h with ⟨⟨u, huS⟩, _, huv⟩; dsimp at huv; subst huv; exact G.loopless.irrefl u (hS u huS)
      refine hcf (insert v t') ⟨fun a ha b hb hab => ?_, by rw [Finset.card_insert_of_notMem hv, Finset.card_map, ht.card_eq]⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, t', Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
      rcases ha with rfl | ⟨⟨a', ha'⟩, ha't, rfl⟩
      · rcases hb with rfl | ⟨⟨b', hb'⟩, _, rfl⟩
        · exact (hab rfl).elim
        · exact hS b' hb'
      · rcases hb with rfl | ⟨⟨b', hb'⟩, hb't, rfl⟩
        · exact (hS a' ha').symm
        · exact ht.isClique ha't hb't fun h => hab (congrArg Subtype.val h)
    obtain ⟨c⟩ : (G.induce Set.univ).Colorable (1 + (n - 2) * gBound n ω) := col_comps G Set.univ fun comp₀ => by
      let C₀ := compSet G Set.univ comp₀
      obtain ⟨⟨v₀, _⟩, hv₀c⟩ := comp₀.nonempty_supp
      have hcolv : (G.induce ({v₀} : Set V)).Colorable 1 := ⟨⟨fun _ => 0, fun {a b} hab => by
        have h1 : a.1 = v₀ := a.2; have h2 : b.1 = v₀ := b.2; have hab' : G.Adj a.1 b.1 := hab
        rw [h1, h2] at hab'; exact (G.loopless.irrefl v₀ hab').elim⟩⟩
      refine col_union C₀ {v₀} hcolv <| col_comps G (C₀ \ {v₀}) fun comp => ?_
      obtain ⟨w, hw, z, hzC, hwz⟩ := adj_comp_sdiff (C := C₀) (Set.singleton_subset_iff.mpr (show v₀ ∈ C₀ from ⟨trivial, hv₀c⟩))
        (Set.singleton_nonempty v₀) (preconn_comp G Set.univ comp₀) comp
      let p : pathGraph 1 ↪g G := ⟨⟨fun _ => v₀, fun _ _ _ => Subsingleton.elim _ _⟩,
        fun {a b} => by simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩
      exact gyarfas_peel hn hfree hnb (n - 2) 1 (by omega) (by omega) p (compSet G (C₀ \ {v₀}) comp)
        (preconn_comp G (C₀ \ {v₀}) comp) (fun _ h => h.1.2 rfl) (fun _ hi => by omega) ⟨z, hzC, show G.Adj v₀ z from hw ▸ hwz⟩
    exact ⟨⟨fun v => c ⟨v, trivial⟩, fun {u v} h => c.valid (v := ⟨u, trivial⟩) (w := ⟨v, trivial⟩) h⟩⟩

theorem OMA.solution : type_of% @GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path := by
  intro n; match n with
  | 0 => exact ⟨fun _ => 0, fun G _ hfree => (hfree ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩, fun {a} => a.elim0⟩⟩).elim⟩
  | 1 =>
    refine ⟨fun _ => 0, fun {V} _ _ G _ hfree => ?_⟩
    have : IsEmpty V := by
      by_contra h; obtain ⟨v⟩ := not_isEmpty_iff.mp h
      exact hfree ⟨⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩, fun {a b} => by simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩⟩
    simp
  | n + 2 =>
    exact ⟨gBound (n + 2), fun G _ hfree =>
      (main_col (by omega) G.cliqueNum G hfree fun t ht => by have := ht.isClique.card_le_cliqueNum; have := ht.card_eq; omega).chromaticNumber_le⟩
