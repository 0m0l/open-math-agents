import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1

-- Step MeynielConjecture.meyniel_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction MeynielConjecture.meyniel_conjecture.R1.H2.R1.H2.R1
-- Credit: @emiliefraipont9-hue

open MeynielConjecture

private lemma copsCatchWithin_mono {V : Type*} {G : SimpleGraph V} {k m m' : ℕ}
    {c : Fin k → V} {r : V} (hm : m ≤ m') (h : CopsCatchWithin G k m c r) :
    CopsCatchWithin G k m' c r := by
  induction m generalizing m' c r with
  | zero =>
    cases m' with
    | zero => exact h
    | succ m' => exact Or.inl h
  | succ m ih =>
    cases m' with
    | zero => omega
    | succ m' =>
      rcases h with hcap | ⟨c', hstep, hcap' | hnext⟩
      · exact Or.inl hcap
      · exact Or.inr ⟨c', hstep, Or.inl hcap'⟩
      · exact Or.inr ⟨c', hstep, Or.inr fun r' hr' => ih (by omega) (hnext r' hr')⟩

private lemma copsCatchWithin_uniform {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {c : Fin k → V} {r : V}
    (h : ∀ r' : V, Step G r r' → ∃ m, CopsCatchWithin G k m c r') :
    ∃ M, ∀ r' : V, Step G r r' → CopsCatchWithin G k M c r' := by
  classical
  let f : V → ℕ := fun r' => if hr' : Step G r r' then Classical.choose (h r' hr') else 0
  refine ⟨Finset.univ.sup f, fun r' hr' => ?_⟩
  have hle : f r' ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ r')
  have hspec : CopsCatchWithin G k (f r') c r' := by
    have hf : f r' = Classical.choose (h r' hr') := by simp [f, hr']
    rw [hf]
    exact Classical.choose_spec (h r' hr')
  exact copsCatchWithin_mono hle hspec

private lemma walk_eq_of_length_le_zero {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (h : w.length ≤ 0) : a = b := by
  cases w with
  | nil => rfl
  | cons _ _ => simp at h

private lemma walk_step_of_length_le_succ {V : Type*} {G : SimpleGraph V} {a b : V} {N : ℕ}
    (w : G.Walk a b) (h : w.length ≤ N + 1) :
    ∃ a', Step G a a' ∧ ∃ w' : G.Walk a' b, w'.length ≤ N := by
  cases w with
  | nil => exact ⟨a, Or.inl rfl, .nil, Nat.zero_le N⟩
  | @cons _ c _ hac w' =>
    simp only [SimpleGraph.Walk.length_cons] at h
    exact ⟨c, Or.inr hac, w', by omega⟩

private lemma walk_split_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i ≤ p.length) :
    ∃ (q₁ : G.Walk u (p.getVert i)) (q₂ : G.Walk (p.getVert i) v),
      q₁.length = i ∧ q₁.length + q₂.length = p.length := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact ⟨.nil, .nil, rfl, rfl⟩
  | @cons a b c hab p' ih =>
    cases i with
    | zero =>
      refine ⟨.nil, .cons hab p', rfl, ?_⟩
      exact Nat.zero_add (p'.length + 1)
    | succ i' =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.getVert_cons_succ] at hi ⊢
      obtain ⟨q₁, q₂, h1, h2⟩ := ih (i := i') (by omega)
      refine ⟨.cons hab q₁, q₂, by simp [SimpleGraph.Walk.length_cons, h1], ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma exists_getVert_eq_of_mem_support {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) :
    ∃ i ≤ p.length, p.getVert i = w := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨0, le_rfl, hw.symm⟩
  | @cons a b c hab p' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ih hw'
      exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

private lemma dist_getVert_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (hconn : G.Connected) (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  obtain ⟨q₁, q₂, h1, h2⟩ := walk_split_getVert p hi
  have hd1 : G.dist u (p.getVert i) ≤ i := by
    have := G.dist_le q₁
    omega
  have hd2 : G.dist (p.getVert i) v ≤ q₂.length := G.dist_le q₂
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    hconn.dist_triangle
  omega

private lemma step_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) :
    Step G (p.getVert i) (p.getVert j) := by
  by_cases heq : i = j
  · exact Or.inl (congrArg p.getVert heq)
  · by_cases hlt : i < j
    · have hj_eq : j = i + 1 := by omega
      subst hj_eq
      exact Or.inr (p.adj_getVert_succ (by omega))
    · have hi_eq : i = j + 1 := by omega
      subst hi_eq
      exact Or.inr (p.adj_getVert_succ (by omega)).symm

private lemma target_step {V : Type*} {G : SimpleGraph V} (u : V)
    (hconn : G.Connected) (L : ℕ) {r r' : V} (hr : Step G r r') :
    min (G.dist u r) L ≤ min (G.dist u r') L + 1 ∧
      min (G.dist u r') L ≤ min (G.dist u r) L + 1 := by
  rcases hr with rfl | hadj
  · omega
  · have h1 : G.dist u r' ≤ G.dist u r + G.dist r r' := hconn.dist_triangle
    have h2 : G.dist u r ≤ G.dist u r' + G.dist r' r := hconn.dist_triangle
    have hrr' : G.dist r r' ≤ 1 := by
      have := G.dist_le (SimpleGraph.Walk.cons hadj .nil)
      simpa using this
    have hr'r : G.dist r' r ≤ 1 := by
      have := G.dist_le (SimpleGraph.Walk.cons hadj.symm .nil)
      simpa using this
    omega

private lemma guard_catch_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (hconn : G.Connected) (p : G.Walk u v) (hp : p.length = G.dist u v)
    {k i : ℕ} (hi : i ≤ p.length) (c_rest : Fin k → V) {r : V}
    (hr : r ∈ p.support)
    (h1 : i ≤ min (G.dist u r) p.length + 1)
    (h2 : min (G.dist u r) p.length ≤ i + 1) :
    CopsCatchWithin G (k + 1) 1 (Fin.cons (α := fun _ => V) (p.getVert i) c_rest) r := by
  obtain ⟨j, hj, rfl⟩ := exists_getVert_eq_of_mem_support p hr
  have hdj : G.dist u (p.getVert j) = j := dist_getVert_eq hconn p hp hj
  have hmin : min (G.dist u (p.getVert j)) p.length = j := by omega
  rw [hmin] at h1 h2
  refine Or.inr ⟨Fin.cons (α := fun _ => V) (p.getVert j) c_rest, ?_, Or.inl ⟨0, rfl⟩⟩
  intro idx
  refine Fin.cases ?_ (fun _ => Or.inl rfl) idx
  exact step_getVert p hi hj h1 h2

private lemma walk_lift_comp {V : Type*} {G : SimpleGraph V} {U : Set V}
    {r₀ : V} (hr₀ : r₀ ∈ U)
    {a b : U} (q : (G.induce U).Walk a b)
    (ha : (G.induce U).Reachable ⟨r₀, hr₀⟩ a) :
    let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}
    (G.induce s).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, ha.trans q.reachable⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q' ih =>
    have hy : (G.induce U).Reachable ⟨r₀, hr₀⟩ y := ha.trans (SimpleGraph.Adj.reachable hxy)
    have hstep : (G.induce {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}).Adj
        ⟨x.1, x.2, ha⟩ ⟨y.1, y.2, hy⟩ := hxy
    exact (SimpleGraph.Adj.reachable hstep).trans (ih hy)

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V _ G u v p k hconn hp hwin
  let target : V → ℕ := fun r => min (G.dist u r) p.length
  let U : Set V := {w | w ∉ p.support}
  have hlift : ∀ (r₀ : V) (hr₀ : r₀ ∈ U),
      let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}
      ∀ (m : ℕ) (c_s : Fin k → s) (r_s : s) (i : ℕ),
        i ≤ p.length → i ≤ target r_s.1 + 1 → target r_s.1 ≤ i + 1 →
        CopsCatchWithin (G.induce s) k m c_s r_s →
        CopsCatchWithin G (k + 1) (m + 1)
          (Fin.cons (α := fun _ => V) (p.getVert i) (fun j => (c_s j).1)) r_s.1 := by
    intro r₀ hr₀ s m
    induction m with
    | zero =>
      intro c_s r_s i _ _ _ hm
      obtain ⟨j, hj⟩ := hm
      exact Or.inl ⟨j.succ, congrArg Subtype.val hj⟩
    | succ m ih =>
      intro c_s r_s i hi h1 h2 hm
      rcases hm with ⟨j, hj⟩ | ⟨c_s', hstep_s, ⟨j, hj⟩ | hnext_s⟩
      · exact Or.inl ⟨j.succ, congrArg Subtype.val hj⟩
      · refine Or.inr ⟨Fin.cons (α := fun _ => V) (p.getVert (target r_s.1)) (fun j => (c_s' j).1),
          ?_, Or.inl ⟨j.succ, congrArg Subtype.val hj⟩⟩
        intro idx
        refine Fin.cases ?_ (fun j => ?_) idx
        · exact step_getVert p hi (Nat.min_le_right _ _) h1 h2
        · rcases hstep_s j with heq | hadj
          · exact Or.inl (congrArg Subtype.val heq)
          · exact Or.inr hadj
      · refine Or.inr ⟨Fin.cons (α := fun _ => V) (p.getVert (target r_s.1)) (fun j => (c_s' j).1),
          ?_, Or.inr fun r' hr' => ?_⟩
        · intro idx
          refine Fin.cases ?_ (fun j => ?_) idx
          · exact step_getVert p hi (Nat.min_le_right _ _) h1 h2
          · rcases hstep_s j with heq | hadj
            · exact Or.inl (congrArg Subtype.val heq)
            · exact Or.inr hadj
        · have ht_step := target_step u hconn p.length hr'
          by_cases hr'p : r' ∈ p.support
          · exact copsCatchWithin_mono (Nat.succ_le_succ (Nat.zero_le m))
              (guard_catch_mem_support hconn p hp (Nat.min_le_right _ _)
                (fun j => (c_s' j).1) hr'p ht_step.1 ht_step.2)
          · have hr'_s : r' ∈ s := by
              rcases hr' with rfl | hadj
              · exact r_s.2
              · refine ⟨hr'p, r_s.2.2.trans ?_⟩
                exact SimpleGraph.Adj.reachable
                  (show (G.induce U).Adj ⟨r_s.1, r_s.2.1⟩ ⟨r', hr'p⟩ from hadj)
            have hstep_r' : Step (G.induce s) r_s ⟨r', hr'_s⟩ := by
              rcases hr' with rfl | hadj
              · exact Or.inl rfl
              · exact Or.inr hadj
            exact ih c_s' ⟨r', hr'_s⟩ (target r_s.1) (Nat.min_le_right _ _)
              ht_step.1 ht_step.2 (hnext_s ⟨r', hr'_s⟩ hstep_r')
  have hreloc : ∀ (r₀ : V) (hr₀ : r₀ ∈ U),
      let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}
      ∀ (c_s : Fin k → s),
        (∀ r_s : s, ∃ m, CopsCatchWithin (G.induce s) k m c_s r_s) →
        ∀ (N : ℕ) (c_rest : Fin k → V) (r : V) (i : ℕ),
          (∀ j : Fin k, ∃ w : G.Walk (c_rest j) (c_s j).1, w.length ≤ N) →
          i ≤ p.length → i ≤ target r + 1 → target r ≤ i + 1 → r ∈ s →
          ∃ m, CopsCatchWithin G (k + 1) m
            (Fin.cons (α := fun _ => V) (p.getVert i) c_rest) r := by
    intro r₀ hr₀ s c_s hwin_s N
    induction N with
    | zero =>
      intro c_rest r i hw hi h1 h2 hrs
      have hc_eq : c_rest = fun j => (c_s j).1 := by
        funext j
        obtain ⟨w, hlen⟩ := hw j
        exact walk_eq_of_length_le_zero w hlen
      rw [hc_eq]
      obtain ⟨m, hm⟩ := hwin_s ⟨r, hrs⟩
      exact ⟨m + 1, hlift r₀ hr₀ m c_s ⟨r, hrs⟩ i hi h1 h2 hm⟩
    | succ N ih =>
      intro c_rest r i hw hi h1 h2 hrs
      have hstep_each : ∀ j : Fin k, ∃ v' : V, Step G (c_rest j) v' ∧
          ∃ w' : G.Walk v' (c_s j).1, w'.length ≤ N := by
        intro j
        obtain ⟨w, hlen⟩ := hw j
        exact walk_step_of_length_le_succ w hlen
      let nextPos : Fin k → V := fun j => Classical.choose (hstep_each j)
      have hnext_step : ∀ j : Fin k, Step G (c_rest j) (nextPos j) :=
        fun j => (Classical.choose_spec (hstep_each j)).1
      have hnext_walk : ∀ j : Fin k, ∃ w' : G.Walk (nextPos j) (c_s j).1, w'.length ≤ N :=
        fun j => (Classical.choose_spec (hstep_each j)).2
      let c' : Fin (k + 1) → V := Fin.cons (α := fun _ => V) (p.getVert (target r)) nextPos
      have hc'_step : ∀ idx,
          Step G (Fin.cons (α := fun _ => V) (p.getVert i) c_rest idx) (c' idx) := by
        intro idx
        refine Fin.cases ?_ hnext_step idx
        exact step_getVert p hi (Nat.min_le_right _ _) h1 h2
      have hafter : ∀ r' : V, Step G r r' → ∃ m, CopsCatchWithin G (k + 1) m c' r' := by
        intro r' hr'
        have ht_step := target_step u hconn p.length hr'
        by_cases hr'p : r' ∈ p.support
        · exact ⟨1, guard_catch_mem_support hconn p hp (Nat.min_le_right _ _)
            nextPos hr'p ht_step.1 ht_step.2⟩
        · have hr'_s : r' ∈ s := by
            rcases hr' with rfl | hadj
            · exact hrs
            · refine ⟨hr'p, hrs.2.trans ?_⟩
              exact SimpleGraph.Adj.reachable
                (show (G.induce U).Adj ⟨r, hrs.1⟩ ⟨r', hr'p⟩ from hadj)
          exact ih nextPos r' (target r) hnext_walk (Nat.min_le_right _ _) ht_step.1 ht_step.2 hr'_s
      obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
      exact ⟨M + 1, Or.inr ⟨c', hc'_step, Or.inr hM⟩⟩
  have hlocked : ∀ (c_rest : Fin k → V) (r : V) (i : ℕ),
      i ≤ p.length → i ≤ target r + 1 → target r ≤ i + 1 →
      ∃ m, CopsCatchWithin G (k + 1) m
        (Fin.cons (α := fun _ => V) (p.getVert i) c_rest) r := by
    intro c_rest r i hi h1 h2
    by_cases hrp : r ∈ p.support
    · exact ⟨1, guard_catch_mem_support hconn p hp hi c_rest hrp h1 h2⟩
    · let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r, hrp⟩ ⟨w, hw⟩}
      have hs_sub : s ⊆ {w | w ∉ p.support} := fun _ h => h.1
      have hr_s : r ∈ s := ⟨hrp, SimpleGraph.Reachable.refl _⟩
      have hs_conn : (G.induce s).Connected := by
        have : Nonempty s := ⟨⟨r, hr_s⟩⟩
        refine ⟨fun a b => ?_⟩
        have hab : (G.induce U).Reachable ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := a.2.2.symm.trans b.2.2
        obtain ⟨q⟩ := hab
        exact walk_lift_comp hrp q a.2.2
      obtain ⟨c_s, hwin_s⟩ := hwin s hs_sub hs_conn
      have hwalk : ∀ j : Fin k, Nonempty (G.Walk (c_rest j) (c_s j).1) :=
        fun j => hconn (c_rest j) (c_s j).1
      let lenFn : Fin k → ℕ := fun j => (Classical.choice (hwalk j)).length
      let N : ℕ := Finset.univ.sup lenFn
      have hw_le : ∀ j : Fin k, ∃ w : G.Walk (c_rest j) (c_s j).1, w.length ≤ N :=
        fun j => ⟨Classical.choice (hwalk j), Finset.le_sup (f := lenFn) (Finset.mem_univ j)⟩
      exact hreloc r hrp c_s hwin_s N c_rest r i hw_le hi h1 h2 hr_s
  have hreach : ∀ (gap : ℕ) (c_rest : Fin k → V) (r : V) (i : ℕ),
      i ≤ p.length → p.length - i ≤ gap → i ≤ target r + 1 →
      ∃ m, CopsCatchWithin G (k + 1) m
        (Fin.cons (α := fun _ => V) (p.getVert i) c_rest) r := by
    intro gap
    induction gap with
    | zero =>
      intro c_rest r i hi hgap h1
      have hi_eq : i = p.length := by omega
      have h2 : target r ≤ i + 1 := by
        have : target r ≤ p.length := Nat.min_le_right _ _
        omega
      exact hlocked c_rest r i hi h1 h2
    | succ gap ih =>
      intro c_rest r i hi hgap h1
      by_cases h2 : target r ≤ i + 1
      · exact hlocked c_rest r i hi h1 h2
      · have hi1 : i + 1 ≤ p.length := by
          have : target r ≤ p.length := Nat.min_le_right _ _
          omega
        let c' : Fin (k + 1) → V := Fin.cons (α := fun _ => V) (p.getVert (i + 1)) c_rest
        have hc'_step : ∀ idx,
            Step G (Fin.cons (α := fun _ => V) (p.getVert i) c_rest idx) (c' idx) := by
          intro idx
          refine Fin.cases ?_ (fun _ => Or.inl rfl) idx
          exact step_getVert p hi hi1 (by omega) (by omega)
        have hafter : ∀ r' : V, Step G r r' → ∃ m, CopsCatchWithin G (k + 1) m c' r' := by
          intro r' hr'
          have ht_step : target r ≤ target r' + 1 ∧ target r' ≤ target r + 1 :=
            target_step u hconn p.length hr'
          exact ih c_rest r' (i + 1) hi1 (by omega) (by omega)
        obtain ⟨M, hM⟩ := copsCatchWithin_uniform hafter
        exact ⟨M + 1, Or.inr ⟨c', hc'_step, Or.inr hM⟩⟩
  refine ⟨Fin.cons (α := fun _ => V) (p.getVert 0) (fun _ => u), fun r => ?_⟩
  exact hreach p.length (fun _ => u) r 0 (Nat.zero_le _) le_rfl (Nat.zero_le _)
