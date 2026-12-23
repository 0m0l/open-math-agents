import OMAStatements.S_mo_427884
import Mathlib

-- Problem: mo-427884
-- Upstream: https://mathoverflow.net/questions/427884
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_427884
open OMA.S_mo_427884
variable {I L : Type} {R : RelSystem I L} {c d : Conf R}

lemma simpFacts (h : IsSimp R c d) :
    Entails R c d ∧ ∀ r, d r → maxSimp R c r := by
  obtain ⟨_, a, b, sub, ent, u⟩ := h
  constructor
  · intro x hx r hr
    obtain ⟨i, hi⟩ := (u r).mp hr
    exact ent i x (fun s hs => hx s ((sub i).1 s hs)) r hi
  · intro r hr
    obtain ⟨i, hi⟩ := (u r).mp hr
    refine ⟨a i, sub i, ?_⟩
    rintro x hx s (rfl : s = r)
    exact ent i x hx _ hi

lemma singleSimp (h : ProperSub d c) : IsSimp R c d :=
  ⟨1, fun _ => d, fun _ => d, fun _ => h, fun _ _ hx => hx,
   fun _ => ⟨fun hr => ⟨0, hr⟩, fun ⟨_, hr⟩ => hr⟩⟩

lemma rise {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t) (h : UnivHier R n t c) :
    UnivHier R n (t+1) c ∧ IsInteresting R c := by
  obtain _ | t := t
  · omega
  have hi : IsInteresting R c := by
    cases t <;> rw [UnivHier] at h <;> exact h.2
  rw [UnivHier]
  exact ⟨⟨⟨1, fun _ => c, le_rfl, hn, fun _ => h,
    fun _ => ⟨fun hr => ⟨0, hr⟩, fun ⟨_, hr⟩ => hr⟩⟩, hi⟩, hi⟩

lemma collapse (t : Nat) (ht : 1 ≤ t) : UnivHier R 1 t c ↔ UnivHier R 1 1 c := by
  obtain _ | t := t
  · omega
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    constructor
    · intro h
      rw [UnivHier] at h
      obtain ⟨⟨m, a, lo, up, prev, u⟩, hi⟩ := h
      have hm : m = 1 := by omega
      subst m
      have he : c = a 0 := by
        funext r
        exact propext ((u r).trans (by simp))
      rw [he]
      apply (ih (by omega)).mp
      exact prev 0
    · intro h
      exact (rise le_rfl (by omega : 1 ≤ t+1) ((ih (by omega)).mpr h)).1

lemma bridge {N : Nat} (F : FinRelSystem N I L) (a b : FinConf N) :
    IsSimp F.toRelSystem (maskConf a) (maskConf b) ↔ FinIsSimp F a b := by
  classical
  let encode : Conf F.toRelSystem → FinConf N := fun p i => decide (p i)
  have he (p : Conf F.toRelSystem) : maskConf (R := F) (encode p) = p := by
    funext i
    exact propext (decide_eq_true_iff)
  constructor
  · rintro ⟨l, s, q, sub, ent, u⟩
    refine ⟨l, fun i => encode (s i), fun i => encode (q i), ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hs, r, hr, hn⟩ := sub i
      exact ⟨fun j hj => hs j (of_decide_eq_true hj), r, hr, decide_eq_false hn⟩
    · intro i
      unfold FinEntails
      rw [he, he]
      exact ent i
    · intro r
      simpa only [encode, decide_eq_true_eq, maskConf] using u r
  · rintro ⟨l, s, q, sub, ent, u⟩
    refine ⟨l, fun i => maskConf (s i), fun i => maskConf (q i), ?_, ent, u⟩
    intro i
    obtain ⟨hs, r, hr, hn⟩ := sub i
    exact ⟨hs, r, hr, by change s i r ≠ true; simp [hn]⟩

lemma boolRep {A : Type} (P : A → Prop) : ∃ f : A → Bool, ∀ a, f a = true ↔ P a := by
  classical
  exact ⟨fun a => decide (P a), fun _ => decide_eq_true_iff⟩

abbrev G := GeoColSystem.toRelSystem

lemma model (i : Fin 4) (hi : geoPremise i) :
    ∃ x, ∀ j : Fin 4, G.holds j x ↔ geoPremise j ∧ j ≠ i := by
  change i.val < 3 at hi
  fin_cases i
  · use ![(0,0), (0,0), (1,0), (0,1)]
    intro j
    unfold G FinRelSystem.toRelSystem GeoColSystem geoPremise colPoints
    fin_cases j <;> norm_num
  · use ![(0,0), (0,1), (1,0), (0,1)]
    intro j
    unfold G FinRelSystem.toRelSystem GeoColSystem geoPremise colPoints
    fin_cases j <;> norm_num
  · use ![(0,0), (1,0), (1,0), (0,1)]
    intro j
    unfold G FinRelSystem.toRelSystem GeoColSystem geoPremise colPoints
    fin_cases j <;> norm_num
  · contradiction

lemma transGeo : Entails G geoPremise (singleton geoConclusion) := by
  rintro x h r (rfl : r = geoConclusion)
  have hn : x 0 ≠ x 1 := h (0 : Fin 4) (by exact Nat.zero_lt_succ 2)
  have ha : colPoints (x 0) (x 1) (x 2) := h (1 : Fin 4) (by exact Nat.lt_succ_of_lt (by decide : 1 < 2))
  have hb : colPoints (x 0) (x 1) (x 3) := h (2 : Fin 4) (by exact Nat.lt_succ_self 2)
  change colPoints (x 0) (x 2) (x 3)
  unfold colPoints at *
  by_cases hx : (x 1).1 - (x 0).1 = 0
  · have hy : (x 1).2 - (x 0).2 ≠ 0 := by
      intro hy
      exact hn (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    apply mul_left_cancel₀ hy
    linear_combination ((x 2).2 - (x 0).2) * hb - ((x 3).2 - (x 0).2) * ha
  · apply mul_left_cancel₀ hx
    linear_combination ((x 2).1 - (x 0).1) * hb - ((x 3).1 - (x 0).1) * ha

lemma restrictGeo {a : Conf G} (sub : ∀ i, a i → geoPremise i)
    {i : Fin 4} (hi : geoPremise i) (miss : ¬ a i)
    {r : Fin 4} (ent : Entails G a (singleton r)) : geoPremise r ∧ r ≠ i := by
  obtain ⟨x, hx⟩ := model i hi
  exact (hx r).mp (ent x (fun j hj => (hx j).mpr
    ⟨sub j hj, fun e => miss (e ▸ hj)⟩) r rfl)

lemma interestingGeo : IsInteresting G geoPremise := by
  refine ⟨geoConclusion, transGeo, ?_⟩
  intro d hd ent
  obtain ⟨back, hm⟩ := simpFacts hd
  have sub : ∀ r, d r → geoPremise r := by
    intro r hr
    obtain ⟨a, ⟨hs, i, hi, miss⟩, ha⟩ := hm r hr
    exact (restrictGeo hs hi miss ha).1
  refine ⟨?_, back⟩
  intro x hx i hi
  apply hx
  by_contra miss
  exact (by decide : ¬ (3 : Fin 4).val < 3) (restrictGeo sub hi miss ent).1

lemma missing {a : Conf G} (hc : HasCardLe a 2) :
    ∃ i : Fin 4, geoPremise i ∧ ¬ a i := by
  obtain ⟨k, f, hk, cover⟩ := hc
  by_contra! h
  have hh (i : Fin 3) : ∃ j, f j = (⟨i.val, by omega⟩ : Fin 4) :=
    cover _ (h _ i.isLt)
  choose g hg using hh
  have inj : Function.Injective g := by
    intro i j e
    have eq := (hg i).symm.trans ((congrArg f e).trans (hg j))
    exact Fin.ext (congrArg (@Fin.val 4) eq)
  have := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at this
  omega

lemma thin {a : Conf G} (sub : ∀ i, a i → geoPremise i)
    (hc : HasCardLe a 2) (hint : IsInteresting G a) :
    ∃ r : Fin 4, ∀ j, a j → r = j := by
  obtain ⟨i, hi, miss⟩ := missing hc
  obtain ⟨r, ent, irr⟩ := hint
  have hr := (restrictGeo sub hi miss ent).1
  have ar : a r := by
    by_contra hn
    exact (restrictGeo sub hr hn ent).2 rfl
  refine ⟨r, ?_⟩
  intro j hj
  by_contra ne
  have ps : ProperSub (R := G) (singleton r) a :=
    ⟨fun s (e : s = r) => e.symm ▸ ar, j, hj, Ne.symm ne⟩
  have e := (irr _ (singleSimp ps) (fun _ hx => hx)).1
  obtain ⟨x, hx⟩ := model j (sub j hj)
  have sat : ∀ s, singleton (R := G) r s → G.holds s x := by
    rintro s (rfl : s = r)
    exact (hx _).mpr ⟨hr, ne⟩
  exact ((hx j).mp (e x sat j hj)).2 rfl

lemma small (t : Nat) (a : Conf G) (sub : ∀ i, a i → geoPremise i)
    (h : UnivHier G 2 t a) : HasCardLe a 2 := by
  induction t generalizing a with
  | zero => rw [UnivHier] at h; contradiction
  | succ t ih =>
    cases t with
    | zero => rw [UnivHier] at h; exact h.1
    | succ t =>
      rw [UnivHier] at h
      obtain ⟨⟨m, b, _, hm, prev, u⟩, _⟩ := h
      have hs (i : Fin m) (r) (hr : b i r) := sub r ((u r).mpr ⟨i, hr⟩)
      have each (i : Fin m) := thin (hs i) (ih _ (hs i) (prev i))
        (rise (by decide) (by omega) (prev i)).2
      choose f hf using each
      refine ⟨m, f, hm, ?_⟩
      intro r hr
      obtain ⟨i, hi⟩ := (u r).mp hr
      exact ⟨i, hf i r hi⟩

end OMA.Aux_mo_427884

open OMA.Aux_mo_427884 OMA.S_mo_427884 in
theorem OMA.solution : type_of% @OMA.S_mo_427884.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨⟨transGeo, interestingGeo, ?_, ?_⟩, ?_, boolRep _, ?_⟩⟩
  · intro I L R
    refine ⟨fun _ _ => simpFacts, ?_, ?_⟩
    · intro r
      exact ⟨r, fun _ hx => hx, fun _ h e => ⟨e, (simpFacts h).1⟩⟩
    · intro c r _ irr d sub e
      exact irr d (singleSimp sub) e
  · intro N I L F
    exact ⟨bridge F, fun _ _ => ⟨boolRep _, fun _ _ _ _ => boolRep _⟩⟩
  · intro I L R n t c hn ht h
    exact rise hn ht h
  · intro I L R t c ht
    exact collapse t ht
  · intro N I L F n c hn
    rw [UnivHier]
    exact ⟨And.right, fun h => ⟨⟨N, id, hn, fun r _ => ⟨r, rfl⟩⟩, h⟩⟩
  · rw [UnivHier]
    exact ⟨⟨3, fun i => (⟨i.val, by omega⟩ : Fin 4), le_rfl,
      fun r hr => ⟨⟨r.val, hr⟩, rfl⟩⟩, interestingGeo⟩
  · intro t _ h
    obtain ⟨_, hi, hn⟩ := missing (small t _ (fun _ e => e) h)
    exact hn hi
  · classical
    exact ⟨fun a b => decide (FinEntails Col3System a b), fun _ _ => decide_eq_true_iff⟩
  · intro _ _ _ _
    exact boolRep _
