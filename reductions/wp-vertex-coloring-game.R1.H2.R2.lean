import OMAReductions.R_wp_vertex_coloring_game_R1
import Mathlib

/-!
Reduction wp-vertex-coloring-game.R1.H2.R2. Credit: @bobjones523.

Inject the old palette into the new one, changing the injection at Bob's request
as long as an old color is unused. A move already in the image is simulated
even after exhaustion. The only new branch is Bob requesting a color outside
the image after every old color already occurs.

H1 is the four-vacancy endgame with a triangle left after this move. It is
a finite list-coloring problem up to renaming palette symbols. H2 is the new
move when at least five blanks remain on a non-complete-multipartite graph.
Smaller triangle-free endgames and complete multipartite positions are
discharged in this file. See L. Hollom, On monotonicity in Maker–Breaker graph
colouring games, Discrete Applied Mathematics 347 (2024), 131–138.
-/

namespace OMA.R_wp_vertex_coloring_game_R1_H2_R2

open OMA.S_wp_vertex_coloring_game Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k K : ℕ}

def H1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 3 ≤ k →
    ∀ (s : Fin n → Option (Fin k)),
    (∀ x y c, G.Adj x y → s x = some c → s y ≠ some c) →
    (∀ c, ∃ w, s w = some c) → AliceWinsFrom G k .bob s →
    ∀ (e : Fin k ↪ Fin (k + 1)) (v : Fin n) (d : Fin (k + 1)),
    s v = none → d ∉ Set.range e →
    (Finset.univ.filter fun w => s w = none).card ≤ 4 →
    (∃ x y z, x ≠ v ∧ y ≠ v ∧ z ≠ v ∧ s x = none ∧ s y = none ∧ s z = none ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) →
    AliceWinsFrom G (k + 1) .alice (update ((Option.map e) ∘ s) v (some d))

def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 3 ≤ k →
    (¬ ∃ part : Fin n → Fin n, ∀ x y, G.Adj x y ↔ part x ≠ part y) →
    ∀ (s : Fin n → Option (Fin k)),
    (∀ x y c, G.Adj x y → s x = some c → s y ≠ some c) →
    (∀ c, ∃ w, s w = some c) → AliceWinsFrom G k .bob s →
    ∀ (e : Fin k ↪ Fin (k + 1)) (v : Fin n) (d : Fin (k + 1)),
    s v = none → d ∉ Set.range e →
    5 ≤ (Finset.univ.filter fun w => s w = none).card →
    AliceWinsFrom G (k + 1) .alice (update ((Option.map e) ∘ s) v (some d))

theorem proper_update {s : V → Option (Fin k)} (hp : (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col))
    {v : V} {c : Fin k} (hl : LegalMove G s v c) :
    (∀ a b col, G.Adj a b → (update s v (some c)) a = some col → (update s v (some c)) b ≠ some col) := by
  intro x y t edge hx hy
  by_cases ex : x=v
  · subst x
    have ey := edge.ne.symm
    simp only [update_self, Option.some.injEq] at hx
    rw [update_of_ne ey] at hy
    exact hl.2 y edge (hx.symm ▸ hy)
  · rw [update_of_ne ex] at hx
    by_cases ey : y=v
    · subst y
      simp only [update_self, Option.some.injEq] at hy
      exact hl.2 x edge.symm (hy.symm ▸ hx)
    · exact hp x y t edge hx (by simpa [update_of_ne ey] using hy)

private theorem rename_update (e : Fin k ↪ Fin K) (s : V → Option (Fin k))
    (v : V) (c : Fin k) : (Option.map e ∘ (update s v (some c))) =
      update (Option.map e ∘ s) v (some (e c)) := by
  funext w
  by_cases eq : w=v <;> simp [eq, update_of_ne]

private theorem rename_none (e : Fin k ↪ Fin K) (s : V → Option (Fin k)) (v : V) :
    (Option.map e ∘ s) v = none ↔ s v = none := by simp 

private theorem rename_some (e : Fin k ↪ Fin K) (s : V → Option (Fin k)) (v : V)
    (c : Fin k) : (Option.map e ∘ s) v = some (e c) ↔ s v = some c := by
  cases hv : s v with
  | none => simp [hv]
  | some t => simp [hv]

private theorem rename_legal (e : Fin k ↪ Fin K) (s : V → Option (Fin k))
    (v : V) (c : Fin k) :
    LegalMove G (Option.map e ∘ s) v (e c) ↔ LegalMove G s v c := by
  simp only [LegalMove, ne_eq, rename_none, rename_some]

private theorem rename_ready (e : Fin k ↪ Fin K) (s : V → Option (Fin k))
    (h : NoBlockedVertex G s) : NoBlockedVertex G (Option.map e ∘ s) := by
  intro v hv
  obtain ⟨c,hc⟩ := h v ((rename_none e s v).mp hv)
  exact ⟨e c,(rename_legal e s v c).mpr hc⟩

private theorem rename_proper (e : Fin k ↪ Fin K) {s : V → Option (Fin k)}
    (h : (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col)) : (∀ a b col, G.Adj a b → (Option.map e ∘ s) a = some col → (Option.map e ∘ s) b ≠ some col) := by
  intro x y d edge hx hy
  cases hs : s x with
  | none => simp [hs] at hx
  | some c =>
    have he : e c = d := by simpa [hs] using hx
    exact h x y c edge hs ((rename_some e s y c).mp (he ▸ hy))

private theorem substitute_unused (e : Fin k ↪ Fin K) (s : V → Option (Fin k))
    (c : Fin k) (unused : ∀ v, s v ≠ some c) (d : Fin K) (outside : d ∉ Set.range e) :
    ∃ e' : Fin k ↪ Fin K, e' c = d ∧ (Option.map e' ∘ s) = (Option.map e ∘ s) := by
  let e' := e.trans (Equiv.swap (e c) d).toEmbedding
  refine ⟨e', by simp [e'], ?_⟩
  funext v
  cases hv : s v with
  | none => simp [hv]
  | some t =>
    have htc : t ≠ c := fun he => unused v (he ▸ hv)
    have hed : e t ≠ d := fun he => outside ⟨t,he⟩
    simp [hv,e',Equiv.swap_apply_of_ne_of_ne (e.injective.ne htc) hed]

/-- Emulate the old strategy until Bob plays outside the entire used palette. -/
theorem lift_at_fresh_move
    (fresh : ∀ (s : V → Option (Fin k)), (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col) → (∀ c, ∃ v, s v=some c) →
      AliceWinsFrom G k .bob s → ∀ (e : Fin k ↪ Fin K) (v : V) (d : Fin K),
      s v=none → d ∉ Set.range e →
      AliceWinsFrom G K .alice (update (Option.map e ∘ s) v (some d)))
    {p s} (win : AliceWinsFrom G k p s) (hp : (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col)) (e : Fin k ↪ Fin K) :
    AliceWinsFrom G K p (Option.map e ∘ s) := by
  induction win generalizing e with
  | complete p s full =>
    apply AliceWinsFrom.complete
    intro v
    obtain ⟨c,hc⟩ := full v
    exact ⟨e c, (rename_some e s v c).mpr hc⟩
  | alice s ready v c hl w ih =>
    refine AliceWinsFrom.alice _ (rename_ready e s ready) v (e c)
      ((rename_legal e s v c).mpr hl) ?_
    rw [← rename_update]
    exact ih (proper_update hp hl) e
  | bob s ready ws ih =>
    refine AliceWinsFrom.bob _ (rename_ready e s ready) ?_
    intro v d hl
    have simulate (e' : Fin k ↪ Fin K) (c : Fin k) (hd : e' c=d)
        (align : (Option.map e' ∘ s) = (Option.map e ∘ s)) :
        AliceWinsFrom G K .alice (update (Option.map e ∘ s) v (some d)) := by
      have old : LegalMove G s v c := (rename_legal e' s v c).mp (by simpa [align, hd] using hl)
      simpa only [rename_update,align,hd] using ih v c old (proper_update hp old) e'
    by_cases hit : d ∈ Set.range e
    · obtain ⟨c,hd⟩ := hit
      exact simulate e c hd rfl
    by_cases full : ∀ c, ∃ v, s v=some c
    · exact fresh s hp full (.bob s ready ws) e v d ((rename_none e s v).mp hl.1) hit
    push Not at full
    obtain ⟨c,hc⟩ := full
    obtain ⟨e',hd,aligned⟩ := substitute_unused e s c hc d hit
    exact simulate e' c hd aligned

private theorem count_drop (s : V → Option (Fin K)) (v : V) (c : Fin K) (hv : s v=none) :
    (Finset.univ.filter fun w => (update s v (some c)) w = none).card < (Finset.univ.filter fun w => s w = none).card := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_of_subset (by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hx).2
    by_cases eq : x=v
    · subst x; simp at h
    · simpa [update_of_ne eq] using h) |>.mpr ⟨v, by simp [hv], by simp⟩

/-- A move-stable supply of legal colors wins the finite game from either turn. -/
theorem wins_of_invariant (P : (V → Option (Fin K)) → Prop)
    (ready : ∀ s, P s → NoBlockedVertex G s)
    (stable : ∀ s, P s → ∀ v c, LegalMove G s v c → P (update s v (some c))) :
    ∀ s, P s → ∀ turn, AliceWinsFrom G K turn s := by
  intro s
  induction hn : (Finset.univ.filter fun w => s w = none).card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    intro hs turn
    by_cases full : ∀ v, ∃ c, s v = some c
    · exact .complete turn s full
    have vacant : ∃ v, s v = none := by
      push Not at full
      obtain ⟨v,hv⟩ := full
      refine ⟨v, ?_⟩
      cases h : s v with
      | none => rfl
      | some c => exact (hv c h).elim
    have smaller (v : V) (c : Fin K) (hl : LegalMove G s v c) (p : Player) :
        AliceWinsFrom G K p (update s v (some c)) := by
      apply ih _ (by simpa [← hn] using count_drop s v c hl.1) _ rfl (stable s hs v c hl) p
    cases turn with
    | alice =>
      obtain ⟨v,hv⟩ := vacant
      obtain ⟨c,hl⟩ := ready s hs v hv
      exact .alice s (ready s hs) v c hl (smaller v c hl .bob)
    | bob =>
      exact .bob s (ready s hs) (fun v c hl => smaller v c hl .alice)

/-- After exhaustion, each part has a permanent legal color represented in that part. -/
theorem multipartite_lift {P : Type} (part : V → P)
    (adj : ∀ u v, G.Adj u v ↔ part u ≠ part v)
    {turn : Player} {s : V → Option (Fin k)} (h : AliceWinsFrom G k turn s)
    (proper : (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col)) (e : Fin k ↪ Fin K) :
    AliceWinsFrom G K turn (Option.map e ∘ s) := by
  refine lift_at_fresh_move ?_ h proper e
  intro s0 hp0 allUsed old i v0 d0 empty0 outside
  have ready : NoBlockedVertex G s0 := by
    cases old with
    | complete _ _ full => obtain ⟨c,hc⟩ := full v0; simp [empty0] at hc
    | bob _ hr _ => exact hr
  let good := fun t : V → Option (Fin K) => (∀ a b col, G.Adj a b → t a = some col → t b ≠ some col) ∧ (∀ v, ∃ w c, part w = part v ∧ t w = some c)
  have enough (t : V → Option (Fin K)) (hg : good t) : NoBlockedVertex G t := by
    intro v hv
    obtain ⟨w,c,part_eq,hw⟩ := hg.2 v
    refine ⟨c, hv, ?_⟩
    intro z he
    have wz := (adj w z).2 (by simpa only [part_eq] using (adj v z).1 he)
    exact hg.1 w z c wz hw
  have keep (t : V → Option (Fin K)) (hg : good t) (v : V) (c : Fin K)
      (hl : LegalMove G t v c) : good (update t v (some c)) := by
    refine ⟨proper_update hg.1 hl, ?_⟩
    intro x
    obtain ⟨w,d,hw,hd⟩ := hg.2 x
    have ne : w ≠ v := by intro eq; subst w; simp [hl.1] at hd
    exact ⟨w,d,hw,by simpa [update_of_ne ne] using hd⟩
  have newLegal : LegalMove G (Option.map i ∘ s0) v0 d0 := by
    refine ⟨(rename_none i s0 v0).mpr empty0, ?_⟩
    intro y _ hy
    cases eq : s0 y with
    | none => simp [eq] at hy
    | some c => exact outside ⟨c,by simpa [eq] using hy⟩
  apply wins_of_invariant good enough keep
  apply keep _ _ v0 d0 newLegal
  refine ⟨rename_proper i hp0, ?_⟩
  intro v
  cases hv : s0 v with
  | some c => exact ⟨v,i c,rfl,(rename_some i s0 v c).mpr hv⟩
  | none =>
    obtain ⟨c,hl⟩ := ready v hv
    obtain ⟨w,hw⟩ := allUsed c
    have same : part w = part v := by
      by_contra diff
      exact hl.2 w ((adj v w).mpr (Ne.symm diff)) hw
    exact ⟨w,i c,same,(rename_some i s0 w c).mpr hw⟩

private theorem complete_of_full {m : ℕ} {s : V → Option (Fin m)} (hs : (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col))
    (full : ∀ x, ∃ c, s x=some c) : ∃ f : V → Fin m, ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col) := by
  choose f hf using full
  refine ⟨f, ?_, ?_⟩
  · intro x y edge eq
    exact hs x y _ edge (hf x) (eq.symm ▸ hf y)
  · intro x c hc
    exact Option.some.inj ((hf x).symm.trans hc)

private theorem complete_back {m : ℕ} {s : V → Option (Fin m)} {v c} {f : V → Fin m}
    (hv : s v = none) (h : ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, (update s v (some c)) a = some col → f a = col)) : ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col) := by
  refine ⟨h.1, ?_⟩
  intro w d hw
  have ne : w ≠ v := by intro e; subst w; simp [hv] at hw
  exact h.2 w d (by simpa [update_of_ne ne] using hw)

private theorem win_completable {m : ℕ} {s : V → Option (Fin m)} {p}
    (win : AliceWinsFrom G m p s) (hs : (∀ a b col, G.Adj a b → s a = some col → s b ≠ some col)) : ∃ f : V → Fin m, ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col) := by
  induction win with
  | complete p s full => exact complete_of_full hs full
  | alice s ready v c legal win ih =>
    obtain ⟨f,hf⟩ := ih (proper_update hs legal)
    exact ⟨f,complete_back legal.1 hf⟩
  | bob s ready wins ih =>
    by_cases full : ∀ x, ∃ c, s x=some c
    · exact complete_of_full hs full
    push Not at full
    obtain ⟨v, vacant⟩ := full
    have hv : s v=none := by
      cases h : s v with
      | none => rfl
      | some c => exact (vacant c h).elim
    obtain ⟨c,legal⟩ := ready v hv
    obtain ⟨f,hf⟩ := ih v c legal (proper_update hs legal)
    exact ⟨f,complete_back legal.1 hf⟩

private theorem completion_move {m : ℕ} {s : V → Option (Fin m)} {f : V → Fin m}
    (hf : ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col)) (v : V) (hv : s v=none) :
    LegalMove G s v (f v) ∧ ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, (update s v (some (f v))) a = some col → f a = col) := by
  refine ⟨⟨hv, ?_⟩, hf.1, ?_⟩
  · intro w edge h
    exact hf.1 v w edge (hf.2 w _ h).symm
  · intro w d hw
    by_cases eq : w=v
    · subst w; simpa using hw
    · exact hf.2 w d (by simpa [update_of_ne eq] using hw)

private theorem completion_renamed (i : Fin k ↪ Fin K) {s : V → Option (Fin k)}
    {f : V → Fin k} (hf : ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col)) : ((∀ a b, G.Adj a b → (i ∘ f) a ≠ (i ∘ f) b) ∧
      ∀ a col, (Option.map i ∘ s) a = some col → (i ∘ f) a = col) := by
  refine ⟨fun x y edge => i.injective.ne (hf.1 x y edge), ?_⟩
  intro w d hw
  cases hs : s w with
  | none => simp [hs] at hw
  | some c =>
    have eq : i c=d := by simpa [hs] using hw
    simpa [Function.comp, hf.2 w c hs] using eq

/-- Extend a full coloring by giving one vertex the globally new color. -/
private theorem fresh_completion (i : Fin k ↪ Fin K) {s : V → Option (Fin k)}
    {f : V → Fin k} (hf : ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col)) (v : V) (d : Fin K) (hd : d ∉ Set.range i) :
    ((∀ a b, G.Adj a b → (update (i ∘ f) v d) a ≠ (update (i ∘ f) v d) b) ∧
      ∀ a col, (update (Option.map i ∘ s) v (some d)) a = some col → (update (i ∘ f) v d) a = col) := by
  have old := completion_renamed i hf
  refine ⟨?_, ?_⟩
  · intro x y edge
    by_cases ex : x=v
    · subst x
      simp only [update_self, update_of_ne edge.ne.symm]
      exact fun eq => hd ⟨f y,eq.symm⟩
    · by_cases ey : y=v
      · subst y
        simp only [update_self, update_of_ne ex]
        exact fun eq => hd ⟨f x,eq⟩
      · simpa [update_of_ne ex, update_of_ne ey] using old.1 x y edge
  · intro x c hx
    by_cases ex : x=v
    · subst x; simpa using hx
    · simpa [update_of_ne ex] using old.2 x c (by simpa [update_of_ne ex] using hx)

private theorem wins_independent_blanks {m : ℕ} {s : V → Option (Fin m)}
    (ready : NoBlockedVertex G s)
    (independent : ∀ x y, s x=none → s y=none → ¬ G.Adj x y) (turn : Player) :
    AliceWinsFrom G m turn s := by
  let P := fun t : V → Option (Fin m) => NoBlockedVertex G t ∧
    ∀ x y, t x=none → t y=none → ¬ G.Adj x y
  apply wins_of_invariant P (fun _ h => h.1) _ s ⟨ready,independent⟩ turn
  intro t ht v d legal
  have blank (x : V) (hx : update t v (some d) x = none) : t x = none := by
    by_cases eq : x=v
    · simp [eq] at hx
    · simpa [update_of_ne eq] using hx
  refine ⟨?_,fun x y hx hy => ht.2 x y (blank x hx) (blank y hy)⟩
  intro x hx
  obtain ⟨c,old⟩ := ht.1 x (blank x hx)
  refine ⟨c,hx,?_⟩
  intro y hxy
  have yv : y ≠ v := by intro eq; subst y; exact ht.2 x v (blank x hx) legal.1 hxy
  simpa [update_of_ne yv] using old.2 y hxy

/-- An induced triangle-free graph on at most three vertices has a vertex meeting every edge. -/
private theorem triangle_free_three_cover (S : Finset V)
    (noTri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hn : S.card ≤ 3) (ne : S.Nonempty) :
    ∃ v ∈ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x=v ∨ y=v := by
  classical
  by_contra allbad
  push Not at allbad
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,c,hc,hbc,hba,hca⟩ := allbad a ha
  have hcb := hbc.ne.symm
  have equal : S = {a,b,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simpa [hba.symm,hca.symm,hbc.ne] using hn
  have force (p q r : V) (hs : S = {p,q,r}) (hp : p ∈ S) : G.Adj q r := by
    obtain ⟨x,hx,y,hy,edge,xp,yp⟩ := allbad p hp
    rw [hs] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have xy := edge.ne
    have rev := edge.symm
    grind
  have hca' : G.Adj c a := force b c a (by rw [equal]; ext t; simp; tauto) hb
  have hab' : G.Adj a b := force c a b (by rw [equal]; ext t; simp; tauto) hc
  exact noTri a ha b hb c hc hab' hbc hca'

/-- Play a covering vertex according to a completion, leaving independent blanks. -/
private theorem three_vacancies_trianglefree {m : ℕ} {s : V → Option (Fin m)} {f : V → Fin m}
    (noTri : ∀ x y z, s x=none → s y=none → s z=none → G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hf : ((∀ a b, G.Adj a b → f a ≠ f b) ∧
      ∀ a col, s a = some col → f a = col)) (hcount : (Finset.univ.filter fun w => s w = none).card ≤ 3) : AliceWinsFrom G m .alice s := by
  by_cases full : ∀ v, ∃ c, s v=some c
  · exact .complete _ _ full
  push Not at full
  obtain ⟨w,hw⟩ := full
  have vacant : s w = none := by cases h : s w <;> simp_all
  let S := Finset.univ.filter fun v => s v=none
  have noTri' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj y z → ¬ G.Adj z x := by
    intro x hx y hy z hz
    exact noTri x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  obtain ⟨v,hv,cover⟩ := triangle_free_three_cover S noTri' hcount ⟨w,by simp [S,vacant]⟩
  have blank := (Finset.mem_filter.mp hv).2
  obtain ⟨legal,extends'⟩ := completion_move hf v blank
  apply AliceWinsFrom.alice s (fun x hx => ⟨f x,(completion_move hf x hx).1⟩) v (f v) legal
  apply wins_independent_blanks (fun x hx => ⟨f x,(completion_move extends' x hx).1⟩) _ .bob
  intro x y hx hy edge
  have xne : x≠v := by intro eq; simp [eq] at hx
  have yne : y≠v := by intro eq; simp [eq] at hy
  obtain hxS : x ∈ S := by simpa [S,update_of_ne xne] using hx
  obtain hyS : y ∈ S := by simpa [S,update_of_ne yne] using hy
  exact (cover x hxS y hyS edge).elim xne yne

theorem main : H1 → H2 → OMA.R_wp_vertex_coloring_game_R1.H2 := by
  classical
  intro endgame large n k G _ hk _ _ _ win
  let incl : Fin k ↪ Fin (k+1) := Fin.castLEEmb (by omega)
  have init : ∀ x y (c : Fin k), G.Adj x y → (none : Option (Fin k)) = some c →
      (none : Option (Fin k)) ≠ some c := by simp
  have empty : ((Option.map incl) ∘ (fun _ : Fin n => (none : Option (Fin k)))) = fun _ => none := by rfl
  rw [← empty]
  by_cases multipart : ∃ part : Fin n → Fin n, ∀ x y, G.Adj x y ↔ part x ≠ part y
  · obtain ⟨part,adj⟩ := multipart
    exact multipartite_lift part adj win init incl
  apply lift_at_fresh_move _ win init incl
  intro s prop used old e v d blank outside
  by_cases few : (Finset.univ.filter fun w => s w = none).card ≤ 4
  · let t := update ((Option.map e) ∘ s) v (some d)
    have remain : (Finset.univ.filter fun w => t w = none).card ≤ 3 := by
      have drop := count_drop ((Option.map e) ∘ s) v d (by simp [blank])
      have size : (Finset.univ.filter fun w => ((Option.map e) ∘ s) w = none).card =
          (Finset.univ.filter fun w => s w = none).card := by simp
      dsimp only [t]
      omega
    have blank_before (x : Fin n) (hx : t x = none) : x ≠ v ∧ s x = none := by
      have ne : x ≠ v := by intro eq; simp [t,eq] at hx
      exact ⟨ne, by simpa [t,update_of_ne ne] using hx⟩
    by_cases tri : ∃ x y z, t x=none ∧ t y=none ∧ t z=none ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
    · obtain ⟨x,y,z,hx,hy,hz,xy,yz,zx⟩ := tri
      exact endgame n k G hk s prop used old e v d blank outside few
        ⟨x,y,z,(blank_before x hx).1,(blank_before y hy).1,(blank_before z hz).1,
          (blank_before x hx).2,(blank_before y hy).2,(blank_before z hz).2,xy,yz,zx⟩
    · obtain ⟨f,hf⟩ := win_completable old prop
      exact three_vacancies_trianglefree (fun x y z hx hy hz xy yz zx =>
        tri ⟨x,y,z,hx,hy,hz,xy,yz,zx⟩) (fresh_completion e hf v d outside) remain
  · exact large n k G hk multipart s prop used old e v d blank outside (by omega)

end OMA.R_wp_vertex_coloring_game_R1_H2_R2
