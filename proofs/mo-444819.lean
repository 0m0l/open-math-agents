import OMAStatements.S_mo_444819

open OMA.S_mo_444819

namespace OMA.P_mo_444819

open Moving

private lemma wins_symm {L : Sig} {T : Type} [LinearOrder T] [WellFoundedLT T] {n : ℕ}
    {M N : Model L} (h : Wins T n M N) : Wins T n N M := by
  obtain ⟨f, hf⟩ := h
  let swapIn (c : Input T n N.D M.D) : Input T n M.D N.D := fun t => ((c t).1, (c t).2.swap)
  refine ⟨⟨fun c t => (f.run (swapIn c) t).swap, fun c d t hcd => ?_⟩, fun c => ?_⟩
  · have hswap : ∀ u, u ≤ t → swapIn c u = swapIn d u := fun u hu => by
      simp [swapIn, hcd u hu]
    exact congrArg Prod.swap (f.causal _ _ _ hswap)
  · have hcoord : coord (swapIn c) = coord c := rfl
    have hleft : left (swapIn c) (f.run (swapIn c)) = right c (fun t => (f.run (swapIn c) t).swap) := by
      funext t
      simp [left, right, swapIn]
      cases (c t).2 <;> rfl
    have hright : right (swapIn c) (f.run (swapIn c)) = left c (fun t => (f.run (swapIn c) t).swap) := by
      funext t
      simp [left, right, swapIn]
      cases (c t).2 <;> rfl
    have hfg := hf (swapIn c)
    rw [hcoord, hleft, hright] at hfg
    exact hfg.symm

private lemma holds_transfer {L : Sig} {T : Type} [LinearOrder T] [WellFoundedLT T] {n : ℕ}
    {M N : Model L} {s : Sentence L T n} (hw : Wins T n M N) (hs : Holds s M) : Holds s N := by
  obtain ⟨f, hf⟩ := hw
  obtain ⟨g, hg⟩ := hs
  classical
  let dM : M.D := Classical.choice M.inhabited
  let mid (c : Input T n s.Label N.D) : T → M.D :=
    wellFounded_lt.fix fun t prev =>
      let aPrev : T → M.D := fun u => if hu : u < t then prev u hu else dM
      match (c t).2 with
      | Sum.inl _ => (g.run (fun u => ((c u).1, (c u).2.map id (fun _ => aPrev u))) t).2
      | Sum.inr _ => (f.run (fun u => ((c u).1, (c u).2.map (fun _ => aPrev u) id)) t).1
  let cg (c : Input T n s.Label N.D) : Input T n s.Label M.D :=
    fun u => ((c u).1, (c u).2.map id (fun _ => mid c u))
  let cf (c : Input T n s.Label N.D) : Input T n M.D N.D :=
    fun u => ((c u).1, (c u).2.map (fun _ => mid c u) id)
  have hmid_inl : ∀ c t l, (c t).2 = Sum.inl l → mid c t = (g.run (cg c) t).2 := by
    intro c t l hl
    dsimp only [mid]
    rw [WellFounded.fix_eq]
    rw [hl]
    dsimp only
    congr 1
    apply g.causal
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | rfl
    · simp only [cg, dif_pos hlt]
      rfl
    · simp only [cg, hl, Sum.map_inl, id_eq]
  have hmid_inr : ∀ c t b, (c t).2 = Sum.inr b → mid c t = (f.run (cf c) t).1 := by
    intro c t b hb
    dsimp only [mid]
    rw [WellFounded.fix_eq]
    rw [hb]
    dsimp only
    congr 1
    apply f.causal
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | rfl
    · simp only [cf, dif_pos hlt]
      rfl
    · simp only [cf, hb, Sum.map_inr, id_eq]
  have hmid_causal : ∀ c d t, (∀ u, u ≤ t → c u = d u) → ∀ u, u ≤ t → mid c u = mid d u := by
    intro c d t hcd u
    refine (wellFounded_lt : WellFounded (fun a b : T => a < b)).induction (C := fun u => u ≤ t → mid c u = mid d u) u ?_
    intro u ih hut
    have hcu : c u = d u := hcd u hut
    cases hc : (c u).2 with
    | inl l =>
      have hd : (d u).2 = Sum.inl l := by rw [← hcu, hc]
      rw [hmid_inl c u l hc, hmid_inl d u l hd]
      congr 1
      apply g.causal
      intro v hvu
      have hcv : c v = d v := hcd v (le_trans hvu hut)
      rcases lt_or_eq_of_le hvu with hlt | rfl
      · simp only [cg, hcv, ih v hlt (le_trans (le_of_lt hlt) hut)]
      · simp only [cg, hcu, hd, Sum.map_inl, id_eq]
    | inr b =>
      have hd : (d u).2 = Sum.inr b := by rw [← hcu, hc]
      rw [hmid_inr c u b hc, hmid_inr d u b hd]
      congr 1
      apply f.causal
      intro v hvu
      have hcv : c v = d v := hcd v (le_trans hvu hut)
      rcases lt_or_eq_of_le hvu with hlt | rfl
      · simp only [cf, hcv, ih v hlt (le_trans (le_of_lt hlt) hut)]
      · simp only [cf, hcu, hd, Sum.map_inr, id_eq]
  let hrun (c : Input T n s.Label N.D) (t : T) : s.Label × N.D :=
    ((g.run (cg c) t).1, (f.run (cf c) t).2)
  refine ⟨⟨hrun, fun c d t hcd => ?_⟩, fun c => ?_⟩
  · have hcg : ∀ u, u ≤ t → cg c u = cg d u := fun u hu => by
      simp only [cg, hcd u hu, hmid_causal c d t hcd u hu]
    have hcf : ∀ u, u ≤ t → cf c u = cf d u := fun u hu => by
      simp only [cf, hcd u hu, hmid_causal c d t hcd u hu]
    dsimp only [hrun]
    rw [g.causal _ _ _ hcg, f.causal _ _ _ hcf]
  · have hcoord_g : coord (cg c) = coord c := rfl
    have hcoord_f : coord (cf c) = coord c := rfl
    have hside : side (cg c) = side c := by
      funext t
      simp only [side, cg]
      cases (c t).2 <;> rfl
    have hleft_g : left (cg c) (g.run (cg c)) = left c (hrun c) := by
      funext t
      simp only [left, cg, hrun]
      cases (c t).2 <;> rfl
    have hright_f : right (cf c) (f.run (cf c)) = right c (hrun c) := by
      funext t
      simp only [right, cf, hrun]
      cases (c t).2 <;> rfl
    have hlink : right (cg c) (g.run (cg c)) = left (cf c) (f.run (cf c)) := by
      funext t
      cases hc : (c t).2 with
      | inl l =>
        simp only [right, left, cg, cf, hc, Sum.map_inl, Sum.elim_inl, id_eq]
        exact (hmid_inl c t l hc).symm
      | inr b =>
        simp only [right, left, cg, cf, hc, Sum.map_inr, Sum.elim_inr, id_eq]
        exact hmid_inr c t b hc
    have hdiag := hf (cf c)
    rw [hcoord_f, hright_f] at hdiag
    have hmat := hg (cg c)
    rw [hcoord_g, hside, hleft_g, hlink, hdiag] at hmat
    exact hmat

private def selfSentence {L : Sig} {T : Type} [LinearOrder T] [WellFoundedLT T] {n : ℕ}
    (M : Model L) : Sentence L T n where
  Label := M.D
  matrix := fun k _ l d => diagram M k l = d

private lemma holds_self {L : Sig} {T : Type} [LinearOrder T] [WellFoundedLT T] {n : ℕ}
    (M : Model L) : Holds (selfSentence (T := T) (n := n) M) M := by
  let diagRun (c : Input T n M.D M.D) (t : T) : M.D × M.D :=
    let x := (c t).2.elim id id
    (x, x)
  refine ⟨⟨diagRun, fun c d t hcd => ?_⟩, fun c => ?_⟩
  · dsimp only [diagRun]
    rw [hcd t le_rfl]
  · simp only [selfSentence]
    congr 1
    funext t
    simp only [left, right, diagRun]
    cases (c t).2 <;> rfl

end OMA.P_mo_444819

theorem OMA.solution : type_of% @OMA.S_mo_444819.main := by
  intro L n θ _ M N
  constructor
  · intro hw s
    exact ⟨OMA.P_mo_444819.holds_transfer hw,
      OMA.P_mo_444819.holds_transfer (OMA.P_mo_444819.wins_symm hw)⟩
  · intro hall
    have hM := OMA.P_mo_444819.holds_self (T := θ.ToType) (n := n) M
    have hN := (hall (OMA.P_mo_444819.selfSentence M)).mp hM
    exact hN
