import OMAStatements.S_mo_347886
import Mathlib

/-!
# Counting renormalizations by a cut test

Source: https://mathoverflow.net/questions/347886
Credit: @Cameron-Lyons

For a fixed cumulative schedule, mark a point that hits the original turn
before each return. Start from the marks and their rational neighbors.
Close under the return iterates and pass points to the parent, also with
a signed offset for strict nesting. Failure has a finite witness. In the
absence of failure the closed convex hulls are a tower. Even the
first decision cannot always be made from finite precision logistic data.
For tent maps, the slope gives an exact formula for every finite depth.
-/

namespace OMA.S_mo_347886

open Filter Set Function Metric
open scoped Topology BigOperators Real

noncomputable section

/-! ## Finite sets of cuts and injectivity on intervals -/

section

variable {f : ℝ → ℝ} {c l r t : ℝ}

lemma unimodal.maximal (hf : unimodal f c) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    f x ≤ f c := by
  have hc := hf.2.2.1
  rcases le_total x c with h|h
  · exact hf.2.2.2.1.monotoneOn ⟨hx.1,h⟩ ⟨hc.1.le,le_rfl⟩ h
  · exact hf.2.2.2.2.antitoneOn ⟨le_rfl,hc.2.le⟩ ⟨h,hx.2⟩ h

lemma unimodal.finite (hf : unimodal f c) (n : ℕ) : (cuts f c n).Finite := by
  induction n with
  | zero => simp [cuts]
  | succ n ih =>
    have hl : (Icc (0:ℝ) c ∩ f ⁻¹' cuts f c n).Finite :=
      ih.of_injOn (f := f) (fun _ h => h.2) (hf.2.2.2.1.injOn.mono inter_subset_left)
    have hr : (Icc c (1:ℝ) ∩ f ⁻¹' cuts f c n).Finite :=
      ih.of_injOn (f := f) (fun _ h => h.2) (hf.2.2.2.2.injOn.mono inter_subset_left)
    apply ((hl.union hr).insert c).subset
    rintro x ⟨hx,j,hj,he⟩
    cases j with
    | zero => exact Or.inl he
    | succ j =>
      have h : f x ∈ cuts f c n :=
        ⟨hf.2.1 hx,j,Nat.lt_of_succ_lt_succ hj,he⟩
      apply Or.inr
      rcases le_total x c with h'|h'
      · exact Or.inl ⟨⟨hx.1,h'⟩,h⟩
      · exact Or.inr ⟨⟨h',hx.2⟩,h⟩

lemma no_inner_max {g : ℝ → ℝ} (hg : Continuous g) (ht : t ∈ Ioo l r)
    (hm : g l ≤ g t) (hn : g r ≤ g t) : ¬ InjOn g (Icc l r) := by
  intro hi
  have hlr := (ht.1.trans ht.2).le
  rcases hg.continuousOn.strictMonoOn_of_injOn_Icc' hlr hi with hp|hp
  · exact hn.not_gt (hp (Ioo_subset_Icc_self ht) ⟨hlr,le_rfl⟩ ht.2)
  · exact hm.not_gt (hp ⟨le_rfl,hlr⟩ (Ioo_subset_Icc_self ht) ht.1)

lemma inj_no_cut (hf : unimodal f c) (hl : 0 ≤ l) (hr : r ≤ 1) {n : ℕ}
    (hi : InjOn f^[n] (Icc l r)) (ht : t ∈ Ioo l r) (hc : t ∈ cuts f c n) : False := by
  obtain ⟨_,j,hj,he⟩ := hc
  have hi' : InjOn f^[j+1] (Icc l r) := by
    rw [← Nat.sub_add_cancel (show j+1 ≤ n from hj),iterate_add] at hi
    exact hi.of_comp
  have hlr := (ht.1.trans ht.2).le
  apply no_inner_max (hf.1.iterate (j+1)) ht _ _ hi'
  · rw [iterate_succ_apply',iterate_succ_apply',he]
    exact hf.maximal (hf.2.1.iterate j ⟨hl,hlr.trans hr⟩)
  · rw [iterate_succ_apply',iterate_succ_apply',he]
    exact hf.maximal (hf.2.1.iterate j ⟨hl.trans hlr,hr⟩)

end

section

variable {f g : ℝ → ℝ} {c l r t : ℝ}

lemma cross_critical (hg : Continuous g) {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (h : g x < c) (k : c < g y) : ∃ z ∈ Ioo l r, g z = c := by
  rcases le_total x y with hxy|hxy
  · obtain ⟨z,hz,he⟩ := intermediate_value_Ioo hxy hg.continuousOn
      (show c ∈ Ioo (g x) (g y) from ⟨h,k⟩)
    exact ⟨z,⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩,he⟩
  · obtain ⟨z,hz,he⟩ := intermediate_value_Ioo' hxy hg.continuousOn
      (show c ∈ Ioo (g x) (g y) from ⟨h,k⟩)
    exact ⟨z,⟨hy.1.trans_lt hz.1,hz.2.trans_le hx.2⟩,he⟩

lemma no_cut_inj (hf : unimodal f c) (hl : 0 ≤ l) (hr : r ≤ 1) (n : ℕ)
    (hn : ∀ z ∈ Ioo l r, z ∉ cuts f c n) : InjOn f^[n] (Icc l r) := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    have hi := ih (by
      rintro z hz ⟨hd,j,hj,he⟩
      exact hn z hz ⟨hd,j,hj.trans (Nat.lt_succ_self _),he⟩)
    have hsub : Icc l r ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hl hr
    have hmap := (hf.2.1.iterate n).mono_left hsub
    rw [iterate_succ']
    by_cases H : ∀ x ∈ Icc l r, c ≤ f^[n] x
    · exact hf.2.2.2.2.injOn.comp hi fun x hx => ⟨H x hx,(hmap hx).2⟩
    push Not at H
    obtain ⟨x,hx,hxc⟩ := H
    refine hf.2.2.2.1.injOn.comp hi fun y hy => ⟨(hmap hy).1,?_⟩
    by_contra! hcy
    obtain ⟨z,hz,he⟩ := cross_critical (hf.1.iterate n) hx hy hxc hcy
    exact hn z hz ⟨hsub (Ioo_subset_Icc_self hz),n,Nat.lt_succ_self _,he⟩

lemma turns.not_inj (hg : Continuous g) (ht : t ∈ Ioo l r) (h : turns g l t r) :
    ¬ InjOn g (Icc l r) := by
  intro hi
  have hlr := (ht.1.trans ht.2).le
  have tl : t ∈ Icc l r := Ioo_subset_Icc_self ht
  rcases hg.continuousOn.strictMonoOn_of_injOn_Icc' hlr hi with hm|hm
  · rcases h with h|h
    · exact (hm tl ⟨hlr,le_rfl⟩ ht.2).not_gt
        (h.2 ⟨le_rfl,ht.2.le⟩ ⟨ht.2.le,le_rfl⟩ ht.2)
    · exact (hm ⟨le_rfl,hlr⟩ tl ht.1).not_gt
        (h.1 ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1)
  · rcases h with h|h
    · exact (hm ⟨le_rfl,hlr⟩ tl ht.1).not_gt
        (h.1 ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1)
    · exact (hm tl ⟨hlr,le_rfl⟩ ht.2).not_gt
        (h.2 ⟨le_rfl,ht.2.le⟩ ⟨ht.2.le,le_rfl⟩ ht.2)

end

/-! ## Exactly one interior cut is equivalent to a unimodal restriction -/

section

variable {f : ℝ → ℝ} {c l r t : ℝ}

lemma turns_iff (hf : unimodal f c) (hl : 0 ≤ l) (hr : r ≤ 1)
    (ht : t ∈ Ioo l r) (n : ℕ) :
    turns (f^[n]) l t r ↔
      t ∈ cuts f c n ∧ ∀ z ∈ Ioo l r, z ∈ cuts f c n → z = t := by
  constructor
  · intro H
    have hi : InjOn f^[n] (Icc l t) ∧ InjOn f^[n] (Icc t r) := by
      rcases H with h | h <;> exact ⟨h.1.injOn,h.2.injOn⟩
    have he (z : ℝ) (hz : z ∈ Ioo l r) (h : z ∈ cuts f c n) : z = t := by
      rcases lt_trichotomy z t with k|k|k
      · exact (inj_no_cut hf hl (ht.2.le.trans hr) hi.1 ⟨hz.1,k⟩ h).elim
      · exact k
      · exact (inj_no_cut hf (hl.trans ht.1.le) hr hi.2 ⟨k,hz.2⟩ h).elim
    refine ⟨?_,he⟩
    by_contra hn
    apply H.not_inj (hf.1.iterate n) ht
    exact no_cut_inj hf hl hr n fun z hz h => hn (he z hz h ▸ h)
  · rintro ⟨h,he⟩
    have hL := no_cut_inj hf hl (ht.2.le.trans hr) n (l := l) (r := t)
      (fun z hz hc => hz.2.ne (he z ⟨hz.1,hz.2.trans ht.2⟩ hc))
    have hR := no_cut_inj hf (hl.trans ht.1.le) hr n (l := t) (r := r)
      (fun z hz hc => hz.1.ne' (he z ⟨ht.1.trans hz.1,hz.2⟩ hc))
    have hn := inj_no_cut hf hl hr (n := n) (t := t)
    have h₁ := isGreatest_Icc ht.1.le
    have h₂ := isLeast_Icc ht.2.le
    have hU := Icc_union_Icc_eq_Icc ht.1.le ht.2.le
    rcases (hf.1.iterate n).continuousOn.strictMonoOn_of_injOn_Icc' ht.1.le hL with L|L <;>
      rcases (hf.1.iterate n).continuousOn.strictMonoOn_of_injOn_Icc' ht.2.le hR with R|R
    · exact (hn (hU ▸ (L.union R h₁ h₂).injOn) ht h).elim
    · exact Or.inl ⟨L,R⟩
    · exact Or.inr ⟨L,R⟩
    · exact (hn (hU ▸ (L.union R h₁ h₂).injOn) ht h).elim

end

/-! ## A tower supplies point data and rational margins -/

section

lemma turn_margin {l t r : ℝ} (h : l < t ∧ t < r) :
    ∃ q : ℚ, 0 < q ∧ l ≤ t-q ∧ t+q ≤ r := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hq'
  exact ⟨q,Rat.cast_pos.mp hq,by linarith,by linarith⟩

lemma signed_margin {l L R r : ℝ} (h : l ≤ L ∧ R ≤ r ∧ (l < L ∨ R < r)) :
    ∃ s : ℚ, s ≠ 0 ∧ ∀ x ∈ Icc L R, x + s ∈ Icc l r := by
  obtain ⟨hl,hr,he⟩ := h
  rcases he with he|he
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_pos.mpr he)
    refine ⟨-q,neg_ne_zero.mpr (Rat.cast_pos.mp hq).ne',?_⟩
    rintro x ⟨hx,hy⟩
    rw [Rat.cast_neg]
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_pos.mpr he)
    refine ⟨q,(Rat.cast_pos.mp hq).ne',?_⟩
    rintro x ⟨hx,hy⟩
    exact ⟨by linarith,by linarith⟩

variable {f : ℝ → ℝ} {c : ℝ} {D : Set ℕ} {m : ℕ → ℕ}

lemma point_of_tower (hf : unimodal f c) (hs : schedule D m) (H : tower f D m) :
    pointTest f c D m := by
  classical
  obtain ⟨l,r,t,l0,r0,hu,hj⟩ := H
  have rad (i : ℕ) : ∃ q : ℚ, i ∈ D → 0 < q ∧ l i ≤ t i-q ∧ t i+q ≤ r i := by
    by_cases hi : i ∈ D
    · obtain ⟨q,hq⟩ := turn_margin ⟨(hu i hi).2.1,(hu i hi).2.2.1⟩
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun h => (hi h).elim⟩
  have off (i : ℕ) : ∃ q : ℚ, q ≠ 0 ∧
      ∀ j, i = j+1 → i ∈ D → ∀ x ∈ Icc (l i) (r i), x+q ∈ Icc (l j) (r j) := by
    cases i with
    | zero => exact ⟨1,one_ne_zero,fun j he => (Nat.succ_ne_zero j he.symm).elim⟩
    | succ j =>
      by_cases hi : j+1 ∈ D
      · obtain ⟨q,hq,he⟩ := signed_margin (hj j hi)
        exact ⟨q,hq,by rintro k hk _; obtain rfl := Nat.succ.inj hk; exact he⟩
      exact ⟨1,one_ne_zero,fun _ _ h => (hi h).elim⟩
  choose h hh using rad
  choose s hne ho using off
  have contained {i : ℕ} {x : ℝ} (hx : Reach f D m t h s i x) :
      i ∈ D ∧ x ∈ Icc (l i) (r i) := by
    induction hx with
    | zero => exact ⟨hs.1,by simp [l0,r0]⟩
    | one => exact ⟨hs.1,by simp [l0,r0]⟩
    | mark i hi => exact ⟨hi,(hu i hi).2.1.le,(hu i hi).2.2.1.le⟩
    | left i hi =>
      obtain ⟨hp,hl,hr⟩ := hh i hi
      have hp' := (Rat.cast_pos (K := ℝ)).mpr hp
      exact ⟨hi,hl,by linarith⟩
    | right i hi =>
      obtain ⟨hp,hl,hr⟩ := hh i hi
      have hp' := (Rat.cast_pos (K := ℝ)).mpr hp
      exact ⟨hi,by linarith,hr⟩
    | step _ ih => exact ⟨ih.1,(hu _ ih.1).2.2.2.2.2 ih.2⟩
    | up _ ih =>
      have hJ := hj _ ih.1
      exact ⟨(hs.2.2 _ ih.1).1,Icc_subset_Icc hJ.1 hJ.2.1 ih.2⟩
    | offset _ ih => exact ⟨(hs.2.2 _ ih.1).1,ho _ _ rfl ih.1 _ ih.2⟩
  refine ⟨t,h,s,fun i hi => ?_⟩
  obtain ⟨hl,hL,hR,hr,ht,_⟩ := hu i hi
  obtain ⟨hcut,he⟩ := (turns_iff hf hl hr ⟨hL,hR⟩ _).mp ht
  refine ⟨hcut,(hh i hi).1,hne i,fun x hx => Icc_subset_Icc hl hr (contained hx).2,?_⟩
  intro x y hx hy z hz hxz hzy
  exact he z ⟨(contained hx).2.1.trans_lt hxz,hzy.trans_le (contained hy).2.2⟩ hz

end

/-! ## Reconstruction by closed convex hulls -/

section

variable {X Y : Set ℝ} {g : ℝ → ℝ} {l t r : ℝ}

lemma turns.maps (ht : t ∈ Icc l r) (h : turns g l t r)
    (hl : g l ∈ Icc l r) (hm : g t ∈ Icc l r) (hr : g r ∈ Icc l r) :
    MapsTo g (Icc l r) (Icc l r) := by
  rintro x ⟨hx,hy⟩
  rcases le_total x t with hxt|htx
  · have A : l ∈ Icc l t := ⟨le_rfl,ht.1⟩
    have B : x ∈ Icc l t := ⟨hx,hxt⟩
    have C : t ∈ Icc l t := ⟨ht.1,le_rfl⟩
    rcases h with h|h
    · exact ⟨hl.1.trans (h.1.monotoneOn A B hx),(h.1.monotoneOn B C hxt).trans hm.2⟩
    · exact ⟨hm.1.trans (h.1.antitoneOn B C hxt),(h.1.antitoneOn A B hx).trans hl.2⟩
  · have A : t ∈ Icc t r := ⟨le_rfl,ht.2⟩
    have B : x ∈ Icc t r := ⟨htx,hy⟩
    have C : r ∈ Icc t r := ⟨ht.2,le_rfl⟩
    rcases h with h|h
    · exact ⟨hr.1.trans (h.2.antitoneOn B C hy),(h.2.antitoneOn A B htx).trans hm.2⟩
    · exact ⟨hm.1.trans (h.2.monotoneOn A B htx),(h.2.monotoneOn B C hy).trans hr.2⟩

lemma hull_invariant (hg : Continuous g) (hl : BddBelow X) (hr : BddAbove X)
    (ht : t ∈ X) (h : turns g (sInf X) t (sSup X)) (hX : MapsTo g X X) :
    MapsTo g (Icc (sInf X) (sSup X)) (Icc (sInf X) (sSup X)) := by
  have hn : X.Nonempty := ⟨_,ht⟩
  have sub : X ⊆ Icc (sInf X) (sSup X) := fun _ hx => ⟨csInf_le hl hx,le_csSup hr hx⟩
  have cs := isClosed_Icc.closure_subset_iff.mpr sub
  exact h.maps (sub ht) (cs (hX.closure hg (csInf_mem_closure hn hl)))
    (sub (hX ht)) (cs (hX.closure hg (csSup_mem_closure hn hr)))

lemma hull_proper (hl : BddBelow X) (hr : BddAbove X) (hn : Y.Nonempty) (hs : Y ⊆ X)
    {d : ℝ} (hd : d ≠ 0) (hoff : ∀ x ∈ Y, x+d ∈ X) :
    sInf X ≤ sInf Y ∧ sSup Y ≤ sSup X ∧ (sInf X < sInf Y ∨ sSup Y < sSup X) := by
  refine ⟨le_csInf hn (fun x hx => csInf_le hl (hs hx)),
    csSup_le hn (fun x hx => le_csSup hr (hs hx)),?_⟩
  rcases lt_or_gt_of_ne hd with h|h
  · have he : sInf X - d ≤ sInf Y := le_csInf hn fun x hx => by
      linarith [csInf_le hl (hoff x hx)]
    exact Or.inl (by linarith)
  · have he : sSup Y ≤ sSup X - d := csSup_le hn fun x hx => by
      linarith [le_csSup hr (hoff x hx)]
    exact Or.inr (by linarith)

end

section

variable {f : ℝ → ℝ} {c : ℝ} {D : Set ℕ} {m : ℕ → ℕ}

lemma tower_of_point (hf : unimodal f c) (hs : schedule D m) (H : pointTest f c D m) :
    tower f D m := by
  obtain ⟨t,h,s,hp⟩ := H
  let X (i : ℕ) := {x | Reach f D m t h s i x}
  have ht (i : ℕ) (hi : i ∈ D) : t i ∈ X i := Reach.mark i hi
  have hn (i : ℕ) (hi : i ∈ D) : (X i).Nonempty := ⟨_,ht i hi⟩
  have hl (i : ℕ) (hi : i ∈ D) : BddBelow (X i) :=
    ⟨0,fun x hx => ((hp i hi).2.2.2.1 x hx).1⟩
  have hr (i : ℕ) (hi : i ∈ D) : BddAbove (X i) :=
    ⟨1,fun x hx => ((hp i hi).2.2.2.1 x hx).2⟩
  have hl' (i : ℕ) (hi : i ∈ D) : 0 ≤ sInf (X i) := le_csInf (hn i hi)
    fun x hx => ((hp i hi).2.2.2.1 x hx).1
  have hr' (i : ℕ) (hi : i ∈ D) : sSup (X i) ≤ 1 := csSup_le (hn i hi)
    fun x hx => ((hp i hi).2.2.2.1 x hx).2
  refine ⟨fun i => sInf (X i),fun i => sSup (X i),t,
    le_antisymm (csInf_le (hl 0 hs.1) Reach.zero) (hl' 0 hs.1),
    le_antisymm (hr' 0 hs.1) (le_csSup (hr 0 hs.1) Reach.one),?_,?_⟩
  · intro i hi
    have hh : 0 < (h i : ℝ) := Rat.cast_pos.mpr (hp i hi).2.1
    have hc : t i ∈ Ioo (sInf (X i)) (sSup (X i)) :=
      ⟨(csInf_le (hl i hi) (Reach.left i hi)).trans_lt (sub_lt_self _ hh),
       (lt_add_of_pos_right _ hh).trans_le (le_csSup (hr i hi) (Reach.right i hi))⟩
    have hu : turns (f^[m i]) (sInf (X i)) (t i) (sSup (X i)) := by
      refine (turns_iff hf (hl' i hi) (hr' i hi) hc _).mpr ⟨(hp i hi).1,?_⟩
      intro z hz hcut
      obtain ⟨x,hx,hxz⟩ := (csInf_lt_iff (hl i hi) (hn i hi)).mp hz.1
      obtain ⟨y,hy,hzy⟩ := (lt_csSup_iff (hr i hi) (hn i hi)).mp hz.2
      exact (hp i hi).2.2.2.2 x y hx hy z hcut hxz hzy
    exact ⟨hl' i hi,hc.1,hc.2,hr' i hi,hu,hull_invariant (hf.1.iterate _)
      (hl i hi) (hr i hi) (ht i hi) hu (fun _ hx => Reach.step hx)⟩
  · intro i hi
    have hi' := (hs.2.2 i hi).1
    exact hull_proper (hl i hi') (hr i hi') (hn (i+1) hi)
      (fun _ hx => Reach.up hx) (Rat.cast_ne_zero.mpr (hp _ hi).2.2.1)
      (fun _ hx => Reach.offset hx)

end

/-! ## Infinite towers for small positive logistic parameters -/

section

variable {a x : ℝ}

lemma logistic_range (ha : 0 < a) (hx : x ∈ Icc (0:ℝ) 1) :
    logistic a x ∈ Icc 0 (a/4) := by
  refine ⟨mul_nonneg (mul_nonneg ha.le hx.1) (sub_nonneg.mpr hx.2),?_⟩
  unfold logistic
  nlinarith [mul_nonneg ha.le (sq_nonneg (x-1/2))]

lemma logistic_unimodal (ha : 0 < a) (hA : a ≤ 4) : unimodal (logistic a) (1/2) := by
  refine ⟨by unfold logistic; fun_prop,fun x hx =>
    Icc_subset_Icc le_rfl (by linarith : a/4 ≤ 1) (logistic_range ha hx),
    by norm_num,?_,?_⟩
  · rintro x ⟨_,hx⟩ y ⟨_,hy⟩ h
    have hp := mul_pos (mul_pos ha (sub_pos.mpr h)) (show 0 < 1-x-y by linarith)
    unfold logistic; linarith
  · rintro x ⟨hx,_⟩ y ⟨hy,_⟩ h
    have hp := mul_pos (mul_pos ha (sub_pos.mpr h)) (show 0 < x+y-1 by linarith)
    unfold logistic; linarith

lemma small_iterates (ha : 0 < a) (hA : a ≤ 2) (n : ℕ) (hn : 0 < n) :
    peak ((logistic a)^[n]) 0 (1/2) 1 ∧ MapsTo ((logistic a)^[n]) (Icc 0 1) (Icc 0 (1/2)) := by
  have hf := logistic_unimodal ha (by linarith)
  have hm : MapsTo (logistic a) (Icc 0 1) (Icc 0 (1/2)) := fun x hx =>
    Icc_subset_Icc le_rfl (by linarith : a/4 ≤ 1/2) (logistic_range ha hx)
  induction n,hn using Nat.le_induction with
  | base => simpa using And.intro hf.2.2.2 hm
  | succ n hn ih =>
    rw [iterate_succ']
    have hL : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
    have hR : Icc (1/2:ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
    refine ⟨⟨?_,?_⟩,hm.comp (ih.2.mono_right hL)⟩
    · exact fun _ hx _ hy h => hf.2.2.2.1 (ih.2 (hL hx)) (ih.2 (hL hy)) (ih.1.1 hx hy h)
    · exact fun _ hx _ hy h => hf.2.2.2.1 (ih.2 (hR hy)) (ih.2 (hR hx)) (ih.1.2 hx hy h)

lemma small_tower (ha : 0 < a) (hA : a ≤ 2) (D : Set ℕ) :
    tower (logistic a) D (fun i => 2^i) := by
  let r := fun i : ℕ => 1/2 + (1/2:ℝ)^(i+1)
  have hr : StrictAnti r := by
    apply strictAnti_nat_of_succ_lt
    intro i
    unfold r
    rw [pow_succ _ (i+1)]
    linarith [show 0 < (1/2:ℝ)^(i+1) by positivity]
  have h₀ : r 0 = 1 := by norm_num [r]
  refine ⟨fun _ => 0,r,fun _ => 1/2,rfl,h₀,?_,?_⟩
  · intro i _
    have hl : 1/2 < r i := lt_add_of_pos_right _ (by positivity)
    have hu := (hr.antitone (Nat.zero_le i)).trans_eq h₀
    obtain ⟨hp,hm⟩ := small_iterates ha hA (2^i) (by positivity)
    exact ⟨le_rfl,by norm_num,hl,hu,Or.inl ⟨hp.1,hp.2.mono (Icc_subset_Icc le_rfl hu)⟩,
      (hm.mono_left (Icc_subset_Icc le_rfl hu)).mono_right (Icc_subset_Icc le_rfl hl.le)⟩
  · intro i _
    exact ⟨le_rfl,(hr (Nat.lt_succ_self i)).le,Or.inr (hr (Nat.lt_succ_self i))⟩

lemma once_two : once 2 := by
  refine ⟨(fun i => 2^i),⟨by simp,by simp,?_⟩,small_tower (by norm_num) le_rfl _⟩
  intro i hi
  exact ⟨(Nat.le_succ i).trans hi,2,le_rfl,pow_succ _ _⟩

end

/-! ## Exactness at parameter four by angle doubling -/

def wave (s : ℝ) : ℝ := Real.sin (s*π)^2

lemma wave_step (s : ℝ) : logistic 4 (wave s) = wave (2*s) := by
  unfold wave logistic
  rw [mul_assoc 2 s π,Real.sin_two_mul,
    show 1 - Real.sin (s*π)^2 = Real.cos (s*π)^2 by linarith [Real.sin_sq_add_cos_sq (s*π)]]
  ring

lemma wave_iterate (s : ℝ) (n : ℕ) :
    (logistic 4)^[n] (wave s) = wave (2^n*s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,wave_step,pow_succ',mul_assoc]

lemma wave_zero (k : ℤ) : wave k = 0 := by simp [wave,Real.sin_int_mul_pi]

lemma wave_one (k : ℤ) : wave (k+1/2) = 1 := by
  unfold wave
  rw [show ((k:ℝ)+1/2)*π = k*π+π/2 by ring,Real.sin_add_pi_div_two]
  simpa [Real.sin_int_mul_pi] using Real.sin_sq_add_cos_sq (k*π)

lemma wave_window {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    ∃ w d : ℝ, 0 < d ∧ ∀ x, |x-w| < d → wave x ∈ Icc l r := by
  have hc : Continuous wave := by unfold wave; fun_prop
  have he : wave (1/2) = 1 := by simpa using wave_one 0
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num) hc.continuousOn
    (show (l+r)/2 ∈ Icc (wave 0) (wave (1/2)) by
      rw [he,show wave 0 = 0 by simp [wave]]; constructor <;> linarith)
  have hm : wave w ∈ Ioo l r := by rw [hw]; constructor <;> linarith
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm))
  exact ⟨w,d,hd,fun x hx => Ioo_subset_Icc_self (hb (by simpa [mem_ball,Real.dist_eq]))⟩

lemma grid_near {N d : ℝ} (hp : 0 < N) (hd : 1 < d*N) (w : ℝ) :
    ∃ k : ℤ, |(k:ℝ)/N - w| < d ∧ |((k:ℝ)+1/2)/N-w| < d := by
  let k := ⌊w*N⌋
  have hlo : (k : ℝ) ≤ w*N := Int.floor_le _
  have hhi : w*N < (k : ℝ)+1 := Int.lt_floor_add_one _
  have h (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) : |((k:ℝ)+u)/N-w| < d := by
    rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> nlinarith
  exact ⟨k,by simpa using h 0 le_rfl zero_le_one,h _ (by norm_num) (by norm_num)⟩

lemma full_invariant {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    {n : ℕ} (hn : 0 < n) (hm : MapsTo ((logistic 4)^[n]) (Icc l r) (Icc l r)) :
    l = 0 ∧ r = 1 := by
  obtain ⟨w,d,hd,hw⟩ := wave_window hl hr hlr
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/d)
    (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hn.ne')
  rw [← pow_mul,div_lt_iff₀ hd,mul_comm] at hj
  have hp : 0 < (2:ℝ)^(n*j) := by positivity
  obtain ⟨k,h₀,h₁⟩ := grid_near hp hj w
  have hi := hm.iterate j
  rw [← iterate_mul] at hi
  have hz := hi (hw _ h₀)
  have ho := hi (hw _ h₁)
  rw [wave_iterate,mul_div_cancel₀ _ hp.ne',wave_zero] at hz
  rw [wave_iterate,mul_div_cancel₀ _ hp.ne',wave_one] at ho
  exact ⟨le_antisymm hz.1 hl,le_antisymm hr ho.2⟩

lemma no_once_four : ¬ once 4 := by
  rintro ⟨m,hs,l,r,t,hl,hr,hu,hj⟩
  obtain ⟨_,n,hn,he⟩ := hs.2.2 0 (by simp)
  have hm : 0 < m 1 := by
    rw [he,hs.2.1,one_mul]; omega
  obtain ⟨hL,h₁,h₂,hR,_,hi⟩ := hu 1 (by simp)
  obtain ⟨e₁,e₂⟩ := full_invariant hL hR (h₁.trans h₂) hm hi
  have h := (hj 0 (by simp)).2.2
  simp [hl,hr,e₁,e₂] at h

/-! ## The obstruction to deciding from finite approximations -/

lemma names_exist (a : ℝ) : ∃ q, nameOf a q := by
  have h (n : ℕ) : ∃ q : ℚ, |(q:ℝ)-a| < (1/2:ℝ)^n := by
    obtain ⟨q,hq,hr⟩ := exists_rat_btwn
      (show a < a+(1/2:ℝ)^n from lt_add_of_pos_right _ (by positivity))
    exact ⟨q,by rw [abs_of_pos (sub_pos.mpr hq)]; linarith⟩
  choose q hq using h
  exact ⟨q,hq⟩

lemma locally_constant {P : ℝ → Prop} (h : decidableFromNames P)
    (a : ℝ) (ha : a ∈ Icc (2:ℝ) 4) :
    ∀ᶠ b in 𝓝[Icc (2:ℝ) 4] a, P b ↔ P a := by
  obtain ⟨q,hq⟩ := names_exist a
  obtain ⟨N,hN⟩ := h a ha q hq
  have hu : ∀ᶠ b in 𝓝 a, ∀ n ∈ Finset.range N, |(q n:ℝ)-b| < (1/2:ℝ)^n := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    have hc : Continuous (fun x : ℝ => |(q n:ℝ)-x|) := by fun_prop
    exact (hc.tendsto a).eventually (eventually_lt_nhds (hq n))
  filter_upwards [eventually_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with b hb he
  obtain ⟨r,hr⟩ := names_exist b
  apply hN b hb (fun n => if n < N then q n else r n)
  · intro n
    dsimp only
    split
    · exact he n (Finset.mem_range.mpr ‹n < N›)
    · exact hr n
  · exact fun n hn => if_pos hn

lemma no_decision : ¬ decidableFromNames once := by
  classical
  intro h
  let f := fun a => if once a then (0:ℝ) else 1
  have hc : ContinuousOn f (Icc (2:ℝ) 4) := by
    intro a ha
    apply (continuousWithinAt_const (b := f a)).congr_of_eventuallyEq _ rfl
    filter_upwards [locally_constant h a ha] with b hb
    simp [f,hb]
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (by norm_num) hc
    (show (1/2:ℝ) ∈ Icc (f 2) (f 4) by
      simp only [f,if_pos once_two,if_neg no_once_four]
      norm_num)
  unfold f at he
  split at he <;> norm_num at he

/-! ## A sharp bound for the symmetric tent family -/

section

variable {s x y : ℝ}

lemma tent_left (s : ℝ) (hx : x ≤ 1/2) : tent s x = s*x := by
  rw [tent,min_eq_left (by linarith : x ≤ 1-x)]

lemma tent_right (s : ℝ) (hx : 1/2 ≤ x) : tent s x = s*(1-x) := by
  rw [tent,min_eq_right (by linarith : 1-x ≤ x)]

lemma tent_unimodal (hs : 1 < s) (hs' : s ≤ 2) : unimodal (tent s) (1/2) := by
  have hp : 0 < s := by linarith
  refine ⟨by unfold tent; fun_prop,?_,by norm_num,?_,?_⟩
  · rintro x ⟨h0,h1⟩
    unfold tent
    have h : min x (1-x) ≤ 1/2 := by
      rcases le_total x (1/2) with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    exact ⟨mul_nonneg hp.le (le_min h0 (sub_nonneg.mpr h1)),
      (mul_le_mul_of_nonneg_left h hp.le).trans (by linarith)⟩
  · intro x hx y hy h
    rw [tent_left s hx.2,tent_left s hy.2]
    exact mul_lt_mul_of_pos_left h hp
  · intro x hx y hy h
    rw [tent_right s hx.1,tent_right s hy.1]
    exact mul_lt_mul_of_pos_left (by linarith) hp

lemma tent_stretch (hs : 1 < s)
    (h : ¬ (x < 1/2 ∧ 1/2 < y)) (h' : ¬ (y < 1/2 ∧ 1/2 < x)) :
    |tent s y - tent s x| = s * |y-x| := by
  have hp : 0 < s := by linarith
  by_cases hl : x ≤ 1/2 ∧ y ≤ 1/2
  · rw [tent_left s hl.1,tent_left s hl.2,← mul_sub,abs_mul,abs_of_pos hp]
  have hr : 1/2 ≤ x ∧ 1/2 ≤ y := by grind
  rw [tent_right s hr.1,tent_right s hr.2,← mul_sub,abs_mul,abs_of_pos hp,
    sub_sub_sub_cancel_left,abs_sub_comm]

end

section

variable {s l t r : ℝ}

lemma stretch_arm (hs : 1 < s) (hs' : s ≤ 2) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l ≤ r) (n : ℕ) (hi : InjOn ((tent s)^[n]) (Icc l r)) :
    |(tent s)^[n] r - (tent s)^[n] l| = s^n*(r-l) := by
  induction n with
  | zero => simp [abs_of_nonneg (sub_nonneg.mpr hlr)]
  | succ n ih =>
    have H := tent_unimodal hs hs'
    have hprev := ih (by rw [iterate_succ'] at hi; exact hi.of_comp)
    have bad (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
        ¬ ((tent s)^[n] x < 1/2 ∧ 1/2 < (tent s)^[n] y) := by
      rintro ⟨ha,hb⟩
      obtain ⟨z,hz,he⟩ := cross_critical (H.1.iterate n) hx hy ha hb
      exact inj_no_cut H hl hr hi hz
        ⟨⟨hl.trans hz.1.le,hz.2.le.trans hr⟩,n,Nat.lt_succ_self _,he⟩
    have hL : l ∈ Icc l r := ⟨le_rfl,hlr⟩
    have hR : r ∈ Icc l r := ⟨hlr,le_rfl⟩
    rw [iterate_succ_apply',iterate_succ_apply',tent_stretch hs (bad l r hL hR)
      (bad r l hR hL),hprev,pow_succ',mul_assoc]

lemma tent_cap (hs : 1 < s) (hs' : s ≤ 2) (hl : 0 ≤ l) (hr : r ≤ 1)
    (ht : t ∈ Ioo l r) (n : ℕ) (hu : turns ((tent s)^[n]) l t r)
    (hm : MapsTo ((tent s)^[n]) (Icc l r) (Icc l r)) : s^n ≤ 2 := by
  have hi : InjOn ((tent s)^[n]) (Icc l t) ∧ InjOn ((tent s)^[n]) (Icc t r) := by
    rcases hu with h|h <;> exact ⟨h.1.injOn,h.2.injOn⟩
  have hL := stretch_arm hs hs' hl (ht.2.le.trans hr) ht.1.le n hi.1
  have hR := stretch_arm hs hs' (hl.trans ht.1.le) hr ht.2.le n hi.2
  have hlr := ht.1.trans ht.2
  have bd (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
      |(tent s)^[n] y - (tent s)^[n] x| ≤ r-l := by
    obtain ⟨h₁,h₂⟩ := hm hx
    obtain ⟨h₃,h₄⟩ := hm hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := bd l t ⟨le_rfl,hlr.le⟩ (Ioo_subset_Icc_self ht)
  have h₂ := bd t r (Ioo_subset_Icc_self ht) ⟨hlr.le,le_rfl⟩
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlr)
  linarith

lemma schedule_lower {D : Set ℕ} {m : ℕ → ℕ} (hs : schedule D m) (i : ℕ)
    (hi : i ∈ D) : 2^i ≤ m i := by
  induction i with
  | zero => simp [hs.2.1]
  | succ i ih =>
    obtain ⟨hi',n,hN,he⟩ := hs.2.2 i hi
    rw [he,pow_succ]
    exact Nat.mul_le_mul (ih hi') hN

lemma depth_upper (hs : 1 < s) (hs' : s ≤ 2) (k : ℕ) (H : ∃ m,
    schedule (Iic k) m ∧ tower (tent s) (Iic k) m) : s^(2^k:ℕ) ≤ 2 := by
  obtain ⟨m,hM,l,r,t,_,_,h,_⟩ := H
  obtain ⟨hl,h₁,h₂,hr,hu,hm⟩ := h k (by simp)
  exact (pow_le_pow_right₀ hs.le (schedule_lower hM k (by simp))).trans
    (tent_cap hs hs' hl hr ⟨h₁,h₂⟩ _ hu hm)

end

/-! ## Affine rescaling of the second iterate -/

section

def zoom (s x : ℝ) : ℝ := (s-(s-1)*x)/(1+s)

variable {s x : ℝ}

lemma zoom_anti (hs : 1 < s) : StrictAnti (zoom s) := by
  intro x y hx
  exact div_lt_div_of_pos_right (by
    have h := mul_lt_mul_of_pos_left hx (sub_pos.mpr hs)
    linarith) (by linarith)

lemma zoom_cont (s : ℝ) : Continuous (zoom s) := by unfold zoom; fun_prop

lemma zoom_mid (hs : 1 < s) : zoom s (1/2) = 1/2 := by
  unfold zoom
  have h : 0 < 1+s := by linarith
  field_simp
  ring

lemma zoom_range (hs : 1 < s) (hx : x ∈ Icc (0:ℝ) 1) :
    zoom s x ∈ Ioo 0 1 := by
  have hp : 0 < 1+s := by linarith
  have h := zoom_anti hs
  constructor
  · exact lt_of_lt_of_le (show 0 < zoom s 1 from
      div_pos (by linarith) hp) (h.antitone hx.2)
  · exact lt_of_le_of_lt (h.antitone hx.1) (show zoom s 0 < 1 from
      (div_lt_iff₀ hp).mpr (by linarith))

lemma zoom_step (hs : 1 < s) (hx : x ∈ Icc (0:ℝ) 1) :
    (tent s)^[2] (zoom s x) = zoom s (tent (s^2) x) := by
  have hp : 0 < 1+s := by linarith
  have h := zoom_anti hs
  have h₁ : 1/2 ≤ tent s (zoom s x) := by
    have a : 1/2 ≤ s * zoom s 1 := by
      unfold zoom
      field_simp; linarith
    have b : 1/2 ≤ s * (1-zoom s 0) := by
      unfold zoom
      field_simp; linarith
    have hsp : 0 ≤ s := by linarith
    unfold tent
    rw [min_def]
    split
    · exact a.trans (mul_le_mul_of_nonneg_left (h.antitone hx.2) hsp)
    · exact b.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (h.antitone hx.1) 1) hsp)
  rw [iterate_succ_apply',iterate_one,tent_right s h₁]
  rcases le_total x (1/2) with hl|hr
  · rw [tent_left (s^2) hl,tent_right s ((zoom_mid hs).symm.le.trans (h.antitone hl))]
    unfold zoom
    field_simp
    ring
  · rw [tent_right (s^2) hr,tent_left s ((h.antitone hr).trans_eq (zoom_mid hs))]
    unfold zoom
    field_simp
    ring

end

section

variable {g f Z : ℝ → ℝ} {s l r t : ℝ}

lemma zoom_iter (hs : 1 < s) (h₂ : s^2 ≤ 2) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (tent s)^[2^(j+1)] (zoom s x) = zoom s ((tent (s^2))^[2^j] x) := by
  have H := tent_unimodal (one_lt_pow₀ hs (by decide : (2:ℕ) ≠ 0)) h₂
  rw [pow_succ',iterate_mul]
  generalize (2:ℕ)^j = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,zoom_step hs (H.2.1.iterate n hx),iterate_succ_apply']

lemma transport_mono (hc : Continuous Z) (hz : StrictAnti Z) (hlr : l ≤ r)
    (he : ∀ x ∈ Icc l r, g (Z x) = Z (f x)) :
    (StrictMonoOn f (Icc l r) → StrictMonoOn g (Icc (Z r) (Z l))) ∧
    (StrictAntiOn f (Icc l r) → StrictAntiOn g (Icc (Z r) (Z l))) := by
  have sur := intermediate_value_Icc' hlr hc.continuousOn
  constructor
  · intro h x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := sur hx
    obtain ⟨v,hv,rfl⟩ := sur hy
    rw [he u hu,he v hv]
    exact hz (h hv hu (lt_of_not_ge fun huv => hxy.not_ge (hz.antitone huv)))
  · intro h x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := sur hx
    obtain ⟨v,hv,rfl⟩ := sur hy
    rw [he u hu,he v hv]
    exact hz (h hv hu (lt_of_not_ge fun huv => hxy.not_ge (hz.antitone huv)))

lemma transport_turn (hc : Continuous Z) (hz : StrictAnti Z) (ht : t ∈ Ioo l r)
    (he : ∀ x ∈ Icc l r, g (Z x) = Z (f x))
    (hu : turns f l t r) (hm : MapsTo f (Icc l r) (Icc l r)) :
    turns g (Z r) (Z t) (Z l) ∧ MapsTo g (Icc (Z r) (Z l)) (Icc (Z r) (Z l)) := by
  have L := transport_mono hc hz ht.1.le (g := g) (f := f)
    (fun x hx => he x ⟨hx.1,hx.2.trans ht.2.le⟩)
  have R := transport_mono hc hz ht.2.le (g := g) (f := f)
    (fun x hx => he x ⟨ht.1.le.trans hx.1,hx.2⟩)
  constructor
  · rcases hu with h|h
    · exact Or.inr ⟨R.2 h.2,L.1 h.1⟩
    · exact Or.inl ⟨R.1 h.2,L.2 h.1⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' (ht.1.trans ht.2).le hc.continuousOn hy
    rw [he x hx]
    exact ⟨hz.antitone (hm hx).2,hz.antitone (hm hx).1⟩

end

/-! ## Attaining the depth bound -/

def attach (a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => f i

lemma base_tent {s : ℝ} (hs : 1 < s) (h₂ : s ≤ 2) :
    tower (tent s) (Iic 0) (fun i => 2^i) := by
  have h := tent_unimodal hs h₂
  refine ⟨fun _ => 0,fun _ => 1,fun _ => 1/2,rfl,rfl,?_,?_⟩
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp only [pow_zero,iterate_one]
    exact ⟨le_rfl,h.2.2.1.1,h.2.2.1.2,le_rfl,Or.inl h.2.2.2,h.2.1⟩
  · intro i hi
    simp at hi

lemma raise_tent {s : ℝ} (hs : 1 < s) (h₂ : s ≤ 2) (hh : s^2 ≤ 2) (k : ℕ)
    (h : tower (tent (s^2)) (Iic k) (fun i => 2^i)) :
    tower (tent s) (Iic (k+1)) (fun i => 2^i) := by
  obtain ⟨l,r,t,hl,hr,hu,hj⟩ := h
  have H := tent_unimodal hs h₂
  have hz := zoom_anti hs
  refine ⟨attach 0 (zoom s ∘ r),attach 1 (zoom s ∘ l),attach (1/2) (zoom s ∘ t),
    rfl,rfl,?_,?_⟩
  · intro i hi
    cases i with
    | zero =>
      simp only [pow_zero,iterate_one]
      exact ⟨le_rfl,H.2.2.1.1,H.2.2.1.2,le_rfl,Or.inl H.2.2.2,H.2.1⟩
    | succ i =>
      obtain ⟨hl',hL,hR,hr',ht,hm⟩ := hu i (Nat.succ_le_succ_iff.mp hi)
      have he := (hL.trans hR).le
      have h₁ := zoom_range hs ⟨hl'.trans he,hr'⟩
      have h₂ := zoom_range hs ⟨hl',he.trans hr'⟩
      have hg := transport_turn (zoom_cont s) hz ⟨hL,hR⟩
        (g := (tent s)^[2^(i+1)]) (f := (tent (s^2))^[2^i])
        (fun x hx => zoom_iter hs hh i (Icc_subset_Icc hl' hr' hx)) ht hm
      exact ⟨h₁.1.le,hz hR,hz hL,h₂.2.le,hg⟩
  · intro i hi
    cases i with
    | zero =>
      simp only [attach,comp_apply,hl,hr]
      have h₁ := zoom_range hs (x := 1) ⟨zero_le_one,le_rfl⟩
      have h₀ := zoom_range hs (x := 0) ⟨le_rfl,zero_le_one⟩
      exact ⟨h₁.1.le,h₀.2.le,Or.inl h₁.1⟩
    | succ i =>
      obtain ⟨h₁,h₂,h₃⟩ := hj i (Nat.succ_le_succ_iff.mp hi)
      exact ⟨hz.antitone h₂,hz.antitone h₁,h₃.elim (fun a => Or.inr (hz a))
        (fun a => Or.inl (hz a))⟩

lemma tent_chain {s : ℝ} (hs : 1 < s) (k : ℕ) (h : s^(2^k : ℕ) ≤ 2) :
    tower (tent s) (Iic k) (fun i => 2^i) := by
  induction k generalizing s with
  | zero => exact base_tent hs (by simpa using h)
  | succ k ih =>
    rw [pow_succ',pow_mul] at h
    have h₂ := (pow_le_pow_right₀ (one_le_pow₀ hs.le) (Nat.one_le_pow k 2 (by decide))).trans h
    rw [pow_one] at h₂
    have h' : s ≤ 2 := by nlinarith
    exact raise_tent hs h' h₂ k (ih (one_lt_pow₀ hs (by decide)) h)

lemma tent_formula {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) (k : ℕ) :
    (∃ m, schedule (Iic k) m ∧ tower (tent s) (Iic k) m) ↔ s ^ (2^k : ℕ) ≤ 2 := by
  refine ⟨depth_upper hs hs' k,fun h =>
    ⟨(fun i => 2^i),⟨Nat.zero_le k,rfl,?_⟩,tent_chain hs k h⟩⟩
  intro i hi
  exact ⟨(Nat.le_succ i).trans hi,2,le_rfl,pow_succ _ _⟩

end

end OMA.S_mo_347886

open OMA.S_mo_347886

theorem OMA.solution : type_of% @OMA.S_mo_347886.main := by
  refine ⟨?_,fun _ ha hA => logistic_unimodal ha hA,
    fun _ ha hA => small_tower ha hA _,once_two,no_once_four,no_decision,
    fun _ hs h₂ => ⟨tent_unimodal hs h₂,tent_formula hs h₂⟩⟩
  exact fun _ _ hf => ⟨hf.finite,fun _ _ hs =>
    ⟨point_of_tower hf hs,tower_of_point hf hs⟩⟩
