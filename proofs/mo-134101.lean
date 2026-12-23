import OMAStatements.S_mo_134101
import Mathlib

-- Problem: mo-134101
-- Upstream: https://mathoverflow.net/questions/134101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_134101

theorem OMA.aux_regopen (P : ForcingPoset) (U : P.P → Prop) : IsRegOpen P (Reg P U) := by
  refine ⟨fun p q hpq h r hr => h r (P.le_trans hr hpq), fun p h q hq => ?_⟩
  obtain ⟨r, hr, hU⟩ := h q hq
  obtain ⟨s, hs, hs'⟩ := hU r (P.le_refl r)
  exact ⟨s, P.le_trans hs hr, hs'⟩

theorem OMA.aux_sub (P : ForcingPoset) (U : P.P → Prop) (hd : DownClosed P U) (p : P.P)
    (h : U p) : Reg P U p := fun q hq => ⟨q, P.le_refl q, hd q p hq h⟩

theorem OMA.aux_compat (P : ForcingPoset) (U V : (ROPos P).P) (p : P.P) (hU : U.val p)
    (hV : V.val p) : Compat (ROPos P) U V := by
  refine ⟨⟨fun x => U.val x ∧ V.val x, ⟨⟨fun a b hab h => ⟨U.2.1.1 a b hab h.1, V.2.1.1 a b hab h.2⟩,
    fun a h => ⟨U.2.1.2 a fun q hq => ?_, V.2.1.2 a fun q hq => ?_⟩⟩, ⟨p, hU, hV⟩⟩⟩,
    fun _ h => h.1, fun _ h => h.2⟩
  · obtain ⟨r, hr, h⟩ := h q hq
    exact ⟨r, hr, h.1⟩
  · obtain ⟨r, hr, h⟩ := h q hq
    exact ⟨r, hr, h.2⟩

theorem OMA.aux_proj (P Q : ForcingPoset) (f : ForcingProjection P Q) : AbsorbedBy Q P := by
  have hd : ∀ q, DownClosed P (fun p => Q.le (f.toFun p) q) :=
    fun q a b hab h => Q.le_trans (f.mono hab) h
  refine ⟨⟨fun q => ⟨Reg P (fun p => Q.le (f.toFun p) q), OMA.aux_regopen _ _, ?_⟩, ?_, ?_, ?_⟩⟩
  · obtain ⟨p, _, hp⟩ := f.lift P.top q (by rw [f.map_top]; exact Q.le_top q)
    exact ⟨p, OMA.aux_sub P _ (hd q) p hp⟩
  · intro q₁ q₂ h p hp r hr
    obtain ⟨s, hs, h'⟩ := hp r hr
    exact ⟨s, hs, Q.le_trans h' h⟩
  · rintro q₁ q₂ h ⟨W, h1, h2⟩
    obtain ⟨p, hp⟩ := W.2.2
    obtain ⟨r, hr, h3⟩ := h1 p hp p (P.le_refl p)
    obtain ⟨s, hs, h4⟩ := h2 p hp r hr
    exact h ⟨f.toFun s, Q.le_trans (f.mono hs) h3, h4⟩
  · intro A hA W
    obtain ⟨p, hp⟩ := W.2.2
    obtain ⟨a, ha, q, hq, hqa⟩ := hA.2 (f.toFun p)
    obtain ⟨p', hp', h'⟩ := f.lift p q hq
    exact ⟨a, ha, OMA.aux_compat P _ _ p' (W.2.1.1 _ _ hp' hp)
      (OMA.aux_sub P _ (hd a) p' (Q.le_trans h' hqa))⟩

theorem OMA.aux_dense (Q D P : ForcingPoset) (h : AbsorbedBy Q D)
    (d : S_mo_134101.DenseEmbedding D P) : AbsorbedBy Q P := by
  obtain ⟨e⟩ := h
  have hd : ∀ q, DownClosed P (fun p => ∃ a, (e.toFun q).val a ∧ P.le p (d.toFun a)) := by
    rintro q a b hab ⟨c, hc, h⟩
    exact ⟨c, hc, P.le_trans hab h⟩
  refine ⟨⟨fun q => ⟨Reg P (fun p => ∃ a, (e.toFun q).val a ∧ P.le p (d.toFun a)),
    OMA.aux_regopen _ _, ?_⟩, ?_, ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := (e.toFun q).2.2
    exact ⟨d.toFun a, OMA.aux_sub P _ (hd q) _ ⟨a, ha, P.le_refl _⟩⟩
  · intro q₁ q₂ h p hp r hr
    obtain ⟨s, hs, a, ha, h'⟩ := hp r hr
    exact ⟨s, hs, a, e.mono h a ha, h'⟩
  · rintro q₁ q₂ h ⟨W, h1, h2⟩
    obtain ⟨p, hp⟩ := W.2.2
    obtain ⟨r, hr, a, ha, h3⟩ := h1 p hp p (P.le_refl p)
    obtain ⟨s, hs, b, hb, h4⟩ := h2 p hp r hr
    obtain ⟨c, hca, hcb⟩ := d.compat_reflect ⟨s, P.le_trans hs h3, h4⟩
    exact e.incompat h (OMA.aux_compat D _ _ c ((e.toFun q₁).2.1.1 _ _ hca ha)
      ((e.toFun q₂).2.1.1 _ _ hcb hb))
  · intro A hA W
    obtain ⟨p, hp⟩ := W.2.2
    obtain ⟨a, ha⟩ := d.dense p
    obtain ⟨q, hq, V, hV1, hV2⟩ := e.maxAntichain A hA ⟨Reg D (fun x => D.le x a),
      OMA.aux_regopen _ _, a, OMA.aux_sub D _ (fun x y hxy h => D.le_trans hxy h) a (D.le_refl a)⟩
    obtain ⟨c, hc⟩ := V.2.2
    obtain ⟨c', hc', h'⟩ := hV1 c hc c (D.le_refl c)
    exact ⟨q, hq, OMA.aux_compat P _ _ (d.toFun c')
      (W.2.1.1 _ _ (P.le_trans (d.mono h') ha) hp)
      (OMA.aux_sub P _ (hd q) _ ⟨c', (e.toFun q).2.1.1 _ _ hc' (hV2 c hc), P.le_refl _⟩)⟩

theorem OMA.aux_cc (Q P : ForcingPoset) (K : Type) (h : AbsorbedBy Q P) (hP : HasCC P K) :
    HasCC Q K := by
  obtain ⟨e⟩ := h
  rintro ⟨f, hf⟩
  choose g hg using fun k => (e.toFun (f k)).2.2
  refine hP ⟨g, fun i j hij => ?_⟩
  rintro ⟨r, h1, h2⟩
  exact e.incompat (hf i j hij) (OMA.aux_compat P _ _ r ((e.toFun (f i)).2.1.1 _ _ h1 (hg i))
    ((e.toFun (f j)).2.1.1 _ _ h2 (hg j)))

def OMA.auxSeq (D : Type) : ForcingPoset where
  P := List D
  le := fun s t => t <+: s
  le_refl := fun s => List.prefix_refl s
  le_trans := fun h1 h2 => h2.trans h1
  top := []
  le_top := fun s => List.nil_prefix

theorem OMA.aux_seqdense (D : Type) (d0 : D) :
    Nonempty (S_mo_134101.DenseEmbedding (OMA.auxSeq D) (ColOmega D)) := by
  refine ⟨⟨fun s => ⟨fun n => (show List D from s)[n]?, (show List D from s).length,
    fun n hn => List.getElem?_eq_none hn⟩, ?_, ?_, ?_⟩⟩
  · have key : ∀ (a b : List D) (n : Nat) (d : D), b <+: a → b[n]? = some d → a[n]? = some d := by
      rintro a b n d ⟨u, rfl⟩ h
      obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.1 h
      rw [List.getElem?_append_left hn]
      exact h
    intro a b hab n d h
    exact key a b n d hab h
  · have key : ∀ (a b : List D) (r : ColCond D), a.length ≤ b.length →
        (∀ n d, a[n]? = some d → r.fn n = some d) → (∀ n d, b[n]? = some d → r.fn n = some d) →
        a <+: b := by
      intro a b r hl ha hb
      rw [List.prefix_iff_getElem?]
      intro i hi
      have h1 := ha i _ (List.getElem?_eq_getElem hi)
      have h2 := hb i _ (List.getElem?_eq_getElem (lt_of_lt_of_le hi hl))
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hl), ← h2, h1]
    rintro a b ⟨r, ha, hb⟩
    rcases le_total (List.length a) (List.length b) with h | h
    · exact ⟨b, key a b r h ha hb, List.prefix_refl _⟩
    · exact ⟨a, List.prefix_refl _, key b a r h hb ha⟩
  · rintro ⟨f, B, hB⟩
    refine ⟨(List.range B).map (fun n => (f n).getD d0), ?_⟩
    intro n d h
    change f n = some d at h
    change ((List.range B).map (fun n => (f n).getD d0))[n]? = some d
    have hn : n < B := by
      by_contra hc
      rw [hB n (not_lt.1 hc)] at h
      cases h
    simp [hn, h]

open Classical in
theorem OMA.aux_levy (Q : ForcingPoset) (D : Type) (φ : D → Q.P)
    (hφ : ∀ q : Q.P, ∃ d : D, φ d = q) : AbsorbedBy Q (ColOmega D) := by
  obtain ⟨d0, _⟩ := hφ Q.top
  obtain ⟨e⟩ := OMA.aux_seqdense D d0
  refine OMA.aux_dense Q (OMA.auxSeq D) _ (OMA.aux_proj _ _ ?_) e
  let st : Q.P → D → Q.P := fun q d => if Q.le (φ d) q then φ d else q
  have hst : ∀ (u : List D) (q : Q.P), Q.le (u.foldl st q) q := by
    intro u
    induction u with
    | nil => exact fun q => Q.le_refl q
    | cons d u ih =>
      intro q
      refine Q.le_trans (ih (st q d)) ?_
      by_cases h : Q.le (φ d) q
      · simpa [st, h] using h
      · simpa [st, h] using Q.le_refl q
  refine ⟨fun s => List.foldl st Q.top s, ?_, rfl, ?_⟩
  · rintro a b ⟨u, rfl⟩
    have h := hst u (List.foldl st Q.top (show List D from b))
    rw [← List.foldl_append] at h
    exact h
  · intro s q hq
    obtain ⟨d, rfl⟩ := hφ q
    refine ⟨(show List D from s) ++ [d], List.prefix_append _ _, ?_⟩
    rw [List.foldl_append]
    change Q.le (st (List.foldl st Q.top s) d) (φ d)
    have : st (List.foldl st Q.top s) d = φ d := if_pos hq
    rw [this]
    exact Q.le_refl _

open Classical in
theorem OMA.aux_ext (D : Type) (p : ColCond D) (n : Nat) (hn : p.fn n = none) (d : D) :
    ∃ q : ColCond D, (ColOmega D).le q p ∧ q.fn n = some d := by
  obtain ⟨f, B, hB⟩ := p
  refine ⟨⟨fun m => if m = n then some d else f m, max B (n + 1), fun m hm => ?_⟩, ?_, if_pos rfl⟩
  · have h1 : m ≠ n := by omega
    simp only [h1, if_false]
    exact hB m (by omega)
  · intro m e h
    change f m = some e at h
    change f n = none at hn
    have h1 : m ≠ n := by
      rintro rfl
      rw [hn] at h
      cases h
    exact (if_neg h1).trans h

theorem OMA.aux_anti (D : Type) : ∃ f : D → (ColOmega D).P, IsIndexedAntichain (ColOmega D) f := by
  choose f _ hf using fun d : D => OMA.aux_ext D ⟨fun _ => none, 0, fun _ _ => rfl⟩ 0 rfl d
  refine ⟨f, fun i j hij => ?_⟩
  rintro ⟨r, h1, h2⟩
  have := (h1 0 i (hf i)).symm.trans (h2 0 j (hf j))
  exact hij (Option.some.inj this)

open Classical in
theorem OMA.aux_prod (I : Type) (Q : I → ForcingPoset) (i : I) :
    AbsorbedBy (Q i) (FinSuppProd Q) := by
  refine OMA.aux_proj _ _ ⟨fun p => p.coord i, fun h => h i, rfl, ?_⟩
  rintro ⟨c, s, hs⟩ q hq
  refine ⟨⟨Function.update c i q, i :: s, fun j hj => ?_⟩, fun j => ?_, ?_⟩
  · have h1 : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
    rw [Function.update_of_ne h1]
    exact hs j (fun h => hj (List.mem_cons_of_mem _ h))
  · change (Q j).le (Function.update c i q j) (c j)
    by_cases h : j = i
    · subst h
      rw [Function.update_self]
      exact hq
    · rw [Function.update_of_ne h]
      exact (Q j).le_refl _
  · change (Q i).le (Function.update c i q i) q
    rw [Function.update_self]
    exact (Q i).le_refl _

theorem OMA.aux_count : Countable (ColCond Bool) := by
  refine Function.Surjective.countable (α := List (Option Bool))
    (f := fun l => ⟨fun n => (l[n]?).join, l.length, fun n hn => by
      rw [List.getElem?_eq_none hn]; rfl⟩) ?_
  rintro ⟨f, B, hB⟩
  refine ⟨(List.range B).map f, ?_⟩
  change ColCond.mk (fun n => (((List.range B).map f)[n]?).join) _ = _
  rw [ColCond.mk.injEq]
  funext n
  by_cases hn : n < B
  · simp [hn]
  · simp [hn, hB n (not_lt.1 hn)]

theorem OMA.solution : type_of% @OMA.S_mo_134101.main := by
  refine ⟨⟨fun P => OMA.aux_proj P P ⟨id, fun h => h, rfl, fun p q h => ⟨q, h, P.le_refl q⟩⟩,
    fun P Q ⟨f⟩ => OMA.aux_proj P Q f, fun Q D P h ⟨d⟩ => OMA.aux_dense Q D P h d,
    OMA.aux_cc⟩, ⟨OMA.aux_levy, ?_, ?_, OMA.aux_anti⟩,
    ⟨OMA.aux_prod, fun I Q D φ h => OMA.aux_levy _ D φ h⟩, ?_, ?_⟩
  · intro D d p
    obtain ⟨B, hB⟩ := p.finite
    obtain ⟨q, h1, h2⟩ := OMA.aux_ext D p B (hB B le_rfl) d
    exact ⟨q, h1, B, h2⟩
  · rintro D ⟨d⟩ n p
    rcases h : p.fn n with _ | e
    · obtain ⟨q, h1, h2⟩ := OMA.aux_ext D p n h d
      exact ⟨q, h1, d, h2⟩
    · exact ⟨p, (ColOmega D).le_refl p, e, h⟩
  · haveI := OMA.aux_count
    haveI : Nonempty (ColCond Bool) := ⟨(ColOmega Bool).top⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat (ColCond Bool)
    have hi : Function.Injective (fun (n m : ℕ) => decide (m = n)) := by
      intro a b h
      simpa using congrFun h a
    exact OMA.aux_levy _ _ (g ∘ Function.invFun (fun (n m : ℕ) => decide (m = n)))
      (hg.comp (Function.invFun_surjective hi))
  · intro h
    refine OMA.aux_cc _ _ (Nat → Bool) h ?_ (OMA.aux_anti _)
    rintro ⟨f, hf⟩
    haveI := OMA.aux_count
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact hf a b hne ⟨f a, (ColOmega Bool).le_refl _, hab ▸ (ColOmega Bool).le_refl _⟩
    have hc : Countable (Nat → Bool) := Function.Injective.countable (β := ColCond Bool) hinj
    obtain ⟨g, hg⟩ := exists_surjective_nat (Nat → Bool)
    obtain ⟨n, hn⟩ := hg (fun n => !(g n n))
    have := congrFun hn n
    simp at this
