import OMAStatements.S_mo_498222
import Mathlib

-- Problem: mo-498222
-- Upstream: https://mathoverflow.net/questions/498222
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_498222

theorem OMA.solution : type_of% @OMA.S_mo_498222.main := by
  intro t D G W hd hg
  have cone : ∃ a : t.P.Carrier, ∀ b, t.P.le b a → G b := by
    by_contra hn
    have hc : IsDense t.P (fun x => ¬ G x) := by
      intro p
      by_contra he
      apply hn
      refine ⟨p, fun b hb => ?_⟩
      by_contra h
      exact he ⟨b, h, hb⟩
    obtain ⟨_, h, nh⟩ := hg.2 _ hc
    exact nh h
  obtain ⟨a, ha⟩ := cone
  have ga := ha a (t.P.le_refl a)
  have dense : IsDense (quotientPoset t G) (sliceSet t G D) := by
    intro x
    obtain ⟨p, _, hp, hx⟩ := hg.1.2.2 a (t.π x.val) ga x.property
    obtain ⟨d, dd, dl⟩ := hd (t.restrict p x.val hx)
    have dp := t.π_mono dl
    rw [t.π_restrict] at dp
    exact ⟨⟨d, ha _ (t.P.le_trans dp hp)⟩, dd,
      t.R.le_trans dl (t.restrict_le _ _ _)⟩
  have closed : IsHereditarilyClosed t.P W → IsClosedFor t.P G W := by
    intro hc f hf
    classical
    have bound (V : OMA.S_mo_498222.WellOrder) (hv : IsClosedFor t.P (fun _ => True) V)
        (u : V.Idx → t.P.Carrier) (ua : ∀ i, t.P.le (u i) a)
        (ud : ∀ i j, V.lt i j → t.P.le (u j) (u i)) :
        ∃ b, G b ∧ ∀ i, t.P.le b (u i) := by
      cases isEmpty_or_nonempty V.Idx with
      | inl h => exact ⟨a, ga, fun i => isEmptyElim i⟩
      | inr h =>
        obtain ⟨i⟩ := h
        obtain ⟨b, _, hb⟩ := hv u ⟨fun _ => trivial, ud⟩
        exact ⟨b, ha _ (t.P.le_trans (hb i) (ua i)), hb⟩
    let ok (i : W.Idx) (u : ∀ j, W.lt j i → t.P.Carrier) (b : t.P.Carrier) :=
      t.P.le b a ∧ t.P.le b (f i) ∧ ∀ j (hj : W.lt j i), t.P.le b (u j hj)
    let step (i : W.Idx) (u : ∀ j, W.lt j i → t.P.Carrier) :=
      if h : ∃ b, ok i u b then h.choose else a
    let g : W.Idx → t.P.Carrier := W.wf.fix step
    have good (i : W.Idx) : ok i (fun j _ => g j) (g i) := by
      induction i using W.wf.induction with
      | h i ih =>
        obtain ⟨b, gb, hb⟩ := bound (initSeg W i) (hc.2 i) (fun j => g j.val)
          (fun j => (ih j.val j.property).1)
          (fun j k hjk => (ih k.val k.property).2.2 j.val hjk)
        obtain ⟨c, gc, cb, cf⟩ := hg.1.2.2 b (f i) gb (hf.1 i)
        obtain ⟨d, _, da, dc⟩ := hg.1.2.2 a c ga gc
        have ex : ∃ b, ok i (fun j _ => g j) b :=
          ⟨d, da, t.P.le_trans dc cf, fun j hj =>
            t.P.le_trans dc (t.P.le_trans cb (hb ⟨j, hj⟩))⟩
        have eq : g i = step i (fun j _ => g j) := WellFounded.fix_eq _ _ _
        rw [eq]
        unfold step
        rw [dif_pos ex]
        exact ex.choose_spec
    obtain ⟨b, gb, hb⟩ := bound W hc.1 g (fun i => (good i).1)
      (fun i j hij => (good j).2.2 i hij)
    exact ⟨b, gb, fun i => t.P.le_trans (hb i) (good i).2.1⟩
  refine ⟨dense, closed, ?_⟩
  intro hc hD hopen f hf
  obtain ⟨p, gp, hp⟩ := closed hc (fun i => t.π (f i).val)
    ⟨fun i => (f i).property, fun i j h => t.π_mono (hf.2 i j h)⟩
  obtain ⟨q, _, qa, qp⟩ := hg.1.2.2 a p ga gp
  let u := fun i => t.restrict q (f i).val (t.P.le_trans qp (hp i))
  obtain ⟨b, db, hb⟩ := hD u
    ⟨fun i => hopen _ _ _ (hf.1 i),
      fun i j h => t.restrict_mono _ _ (t.P.le_refl q) (hf.2 i j h)⟩
  cases isEmpty_or_nonempty W.Idx with
  | inl h =>
    obtain ⟨r, hr⟩ := t.π_surj_below a
    obtain ⟨d, dd, _⟩ := dense ⟨r, ha _ hr⟩
    exact ⟨d, dd, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i⟩ := h
    have bq := t.π_mono (hb i)
    unfold u at bq
    rw [t.π_restrict] at bq
    exact ⟨⟨b, ha _ (t.P.le_trans bq qa)⟩, db,
      fun j => t.R.le_trans (hb j) (t.restrict_le _ _ _)⟩
