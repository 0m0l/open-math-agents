import OMAStatements.S_mo_347989

namespace LimitPower
open OMA.S_mo_347989 Filter Set Cardinal

private abbrev Large {α : Type} (D : Ultrafilter α) (f : α → ℕ) :=
  Tendsto f (D : Filter α) atTop

private lemma large {α : Type} {D : Ultrafilter α} {f : α → ℕ} :
    Large D f ↔ ∀ k : ℕ, ∀ᶠ n in (D : Filter α), k < f n :=
  ⟨fun h k => h.eventually (eventually_gt_atTop k),
    fun h => tendsto_atTop.2 fun k => (h k).mono fun _ e => e.le⟩

private def Weak (p : Ultrafilter ℕ) : Prop :=
  ∀ C : Set (Ultrafilter ℕ), C.Countable →
    ∃ A ∈ p, ∀ q ∈ C, (q : Filter ℕ) ≤ cofinite → A ∈ q → q = p

private structure Wanted (D : Ultrafilter Sample) : Prop where
  escape : ∀ k f, Uses k f → ∀ᶠ t in (D : Filter Sample), entry k t ≠ f t
  weak : Weak (D.map Sigma.fst)
  low : ∀ f, Large D f → ∃ b : ℕ → ℕ, Large (D.map Sigma.fst) b ∧
    ∀ᶠ t in (D : Filter Sample), b t.1 ≤ f t

private lemma upper (f : Sample → ℕ) :
    ∃ b : ℕ → ℕ, ∀ t : Sample, f t ≤ b t.1 := by
  refine ⟨fun n => Finset.univ.sup (fun u : Fin n → Fin n => f ⟨n,u⟩),?_⟩
  rintro ⟨n,u⟩
  exact Finset.le_sup (f := fun u : Fin n → Fin n => f ⟨n,u⟩) (Finset.mem_univ _)

variable {J : Type} [LinearOrder J] {I : J → Type}
  {W : Ultrafilter (Space I)} {U : ∀ j, Ultrafilter (I j)} {D : Ultrafilter Sample}

private lemma splice_has (j : J) (a : Space I) (v : I j) (b : Space I) :
    splice j a v b j = v := by simp [splice]

private lemma ignores {α : Type} {s : Finset J} {x : Space I → α} (hx : On s x)
    {j : J} (hj : j ∉ s) (a b : Space I) (v w : I j) :
    x (splice j a v b) = x (splice j a w b) := by
  apply hx
  intro i hi
  have hn : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp [splice,hn]

private lemma combine {α β γ : Type} {x : Space I → α} {y : Space I → β}
    (hx : Cylinder x) (hy : Cylinder y) (r : α → β → γ) :
    Cylinder (fun a => r (x a) (y a)) := by
  obtain ⟨s,hx⟩ := hx
  obtain ⟨t,hy⟩ := hy
  exact ⟨s ∪ t,fun a b e => congrArg₂ r
    (hx a b fun i hi => e i (Finset.mem_union.mpr (Or.inl hi)))
    (hy a b fun i hi => e i (Finset.mem_union.mpr (Or.inr hi)))⟩

/-- No coordinate outside the support of x can carry an infinite
integer. The auxiliary sort ensures that the conditional laws below
have essentially countable range, even with arbitrary index sets. -/
private lemma outside (hd : Wanted D) (hw : Fubini U W)
    {F : (Space I → ℕ) → Sample → ℕ} {G : (Space I → Aux) → Sample → Aux}
    (hF : MatchRel W D F F) (hG : MatchRel W D G G)
    {s : Finset J} {x : Space I → ℕ} (hx : On s x)
    (he : ∀ᶠ t in (D : Filter Sample), F x t = t.1)
    {j : J} (hj : j ∉ s) (z : I j → ℕ) (hz : Large (U j) z) : False := by
  let y (a : Space I) := z (a j)
  have hy : Cylinder y := by
    refine ⟨{j},fun a b e => congrArg z (e j (Finset.mem_singleton_self j))⟩
  have xc : Cylinder x := ⟨s,hx⟩
  have hf : Large D (F y) := by
    apply large.mpr
    intro k
    apply (hF y y hy hy (fun m _ => k < m)).mp
    apply (hw j _ (combine hy hy (fun m _ => k < m))).mpr
    apply Eventually.of_forall
    intro a
    filter_upwards [large.mp hz k] with v hv
    exact Eventually.of_forall fun b => by simpa [y,splice_has] using hv
  obtain ⟨l,hl,hlo⟩ := hd.low _ hf
  obtain ⟨b,hb⟩ := upper (F y)
  let v₀ := hz.eventually (eventually_gt_atTop 0) |>.exists.choose
  let m (a r : Space I) := x (splice j a v₀ r)
  let q (a : Space I) := W.map (m a)
  let u (a : Space I) : Aux := (fun _ => 0,q a)
  have hc : Cylinder u := by
    refine ⟨s,?_⟩
    intro a a' ha
    have eq : m a = m a' := by
      funext r
      apply hx
      intro i hi
      simp only [splice,ha i hi]
    simp only [u,q,eq]
  let C := Set.range (fun t => (G u t).2)
  have hC : ∀ᶠ a in (W : Filter (Space I)), q a ∈ C :=
    (hG u u hc hc (fun v _ => v.2 ∈ C)).mpr
      (Eventually.of_forall fun t => mem_range_self t)
  obtain ⟨A,hA,havoid⟩ := hd.weak C (countable_range _)
  let R (k v : ℕ) := k ∈ A ∧ l k ≤ v ∧ v ≤ b k
  have hall : ∀ᶠ a in (W : Filter (Space I)), R (x a) (y a) := by
    apply (hF x y xc hy R).mpr
    filter_upwards [he,hlo,show ∀ᶠ t in (D : Filter Sample), t.1 ∈ A from hA] with t ht ht' ha
    rw [ht]
    exact ⟨ha,ht',hb t⟩
  obtain ⟨a,ha,ha'⟩ := (hC.and ((hw j _ (combine xc hy R)).mp hall)).exists
  have hh : ∀ᶠ v in (U j : Filter (I j)), ∀ᶠ k in (q a : Filter ℕ), R k (z v) := by
    filter_upwards [ha'] with v hv
    change ∀ᶠ r in (W : Filter (Space I)), R (m a r) (z v)
    filter_upwards [hv] with r hr
    simpa only [m,y,splice_has,ignores hx hj a r v v₀] using hr
  rcases (q a).le_cofinite_or_eq_pure with hq|⟨k,hk⟩
  · obtain ⟨v,hv⟩ := hh.exists
    have eq := havoid (q a) ha hq (hv.mono fun _ h => h.1)
    rw [eq] at hv
    obtain ⟨k,hk,hk'⟩ := (hv.and (large.mp hl (z v))).exists
    exact hk'.not_ge hk.2.1
  obtain ⟨v,hv,hv'⟩ := (hh.and (large.mp hz (b k))).exists
  rw [hk] at hv
  exact hv'.not_ge (show R k (z v) from hv).2.2

private lemma inactive {A : Type} {V : Ultrafilter A} (h : ∀ z, ¬ Large V z)
    (f : A → Sample → ℕ) : ∃ w, ∀ᶠ u in (V : Filter A), f u = f w := by
  classical
  have hc (t : Sample) : ∃ k, ∀ᶠ u in (V : Filter A), f u t = k := by
    let m (u : A) := f u t
    rcases (V.map m).le_cofinite_or_eq_pure with hg|⟨k,hk⟩
    · rw [Nat.cofinite_eq_atTop] at hg
      exact (h m hg).elim
    refine ⟨k,?_⟩
    change {k} ∈ V.map m
    rw [hk]
    exact mem_singleton _
  choose b hb using hc
  suffices hh : ∀ᶠ u in (V : Filter A), f u = b by
    obtain ⟨w,hw⟩ := hh.exists
    exact ⟨w,hw.symm ▸ hh⟩
  have : Nonempty Sample := ⟨⟨0,id⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat Sample
  by_contra hn
  have hh : ∀ᶠ u in (V : Filter A), ∃ n, f u (e n) ≠ b (e n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with u hu
    by_contra! h'
    exact hu (funext fun t => by obtain ⟨n,rfl⟩ := he t; exact h' n)
  let z (u : A) := if hp : ∃ n, f u (e n) ≠ b (e n) then Nat.find hp else 0
  apply h z
  apply tendsto_atTop.2
  intro k
  have he' : ∀ᶠ u in (V : Filter A), ∀ i ∈ Set.Iio k, f u (e i) = b (e i) :=
    (eventually_all_finite (finite_Iio k)).mpr fun i _ => hb (e i)
  filter_upwards [hh,he'] with u hu hu'
  unfold z
  rw [dif_pos hu]
  exact le_of_not_gt fun hlt => Nat.find_spec hu (hu' _ hlt)

private lemma drop (hw : Fubini U W)
    {F : (Space I → ℕ) → Sample → ℕ} (hF : MatchRel W D F F)
    {s : Finset J} {j : J} (hj : ∀ z, ¬ Large (U j) z)
    (f : Space I → ℕ) (hf : On (insert j s) f) :
    ∃ g, On s g ∧ ∀ᶠ a in (W : Filter (Space I)), f a = g a := by
  classical
  have : Nonempty (Space I) := nonempty_of_neBot (W : Filter (Space I))
  let a₀ := Classical.arbitrary (Space I)
  let sectionAt (a : Space I) (v : I j) (b : Space I) := f (splice j a v b)
  have hc (a : Space I) (v : I j) : Cylinder (sectionAt a v) := by
    refine ⟨insert j s,?_⟩
    intro b b' hb
    apply hf
    intro i hi
    simp only [splice,hb i hi]
  have pick (a : Space I) : ∃ w : I j, ∀ᶠ v in (U j : Filter (I j)),
      ∀ᶠ b in (W : Filter (Space I)), sectionAt a v b = sectionAt a w b := by
    obtain ⟨w,hw⟩ := inactive hj (fun v => F (sectionAt a v))
    refine ⟨w,?_⟩
    filter_upwards [hw] with v hv
    apply (hF _ _ (hc a v) (hc a w) Eq).mpr
    exact Eventually.of_forall (congrFun hv)
  choose w hw' using pick
  let trim (a : Space I) : Space I := fun i => if i ∈ s ∧ i < j then a i else a₀ i
  let g (a : Space I) := f (splice j a (w (trim a)) a)
  have hg : On s g := by
    intro a b hab
    have e : trim a = trim b := by
      funext i
      by_cases hi : i ∈ s
      · simp [trim,hab i hi]
      · simp [trim,hi]
    apply hf
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · simp [splice,e]
    simp [splice,e,hab i hs]
  refine ⟨g,hg,(hw j _ (combine ⟨_,hf⟩ ⟨_,hg⟩ Eq)).mpr ?_⟩
  apply Eventually.of_forall
  intro a
  filter_upwards [hw' (trim a)] with v h
  filter_upwards [h] with b hb
  have ht : trim (splice j a v b) = trim a := by
    funext i
    by_cases hi : i < j
    · simp [trim,splice,hi,hi.ne']
    · simp [trim,hi]
  calc
    f (splice j a v b) = sectionAt (trim a) v b := by
      apply hf
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hs
      · simp [splice]
      by_cases hil : i < j <;> simp [splice,trim,hs,hil]
    _ = sectionAt (trim a) (w (trim a)) b := hb
    _ = g (splice j a v b) := by
      unfold g
      rw [ht]
      apply hf
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hs
      · simp [splice]
      by_cases he : j = i
      · subst i; simp [splice]
      by_cases hil : i < j <;> simp [splice,trim,he,hil,hs]

private lemma noIso (hd : Wanted D) (hw : Fubini U W) : ¬ Iso W D := by
  classical
  rintro ⟨F,G,hf,hg,hF,hG,hGF⟩
  have hx : Short (Sigma.fst : Sample → ℕ) := ⟨0,fun _ _ h _ => h⟩
  obtain ⟨x,⟨s,hs⟩,he⟩ := hf.2 _ hx
  have ho : ∀ j ∉ s, ∀ z, ¬ Large (U j) z :=
    fun _ hj => outside hd hw hF hG hs he hj
  have compress (t : Finset J) (ht : ∀ j ∈ t, j ∉ s) (f : Space I → ℕ)
      (h : On (t ∪ s) f) :
      ∃ g, On s g ∧ ∀ᶠ a in (W : Filter (Space I)), f a = g a := by
    induction t using Finset.induction_on generalizing f with
    | empty => exact ⟨f,by simpa using h,Eventually.of_forall fun _ => rfl⟩
    | @insert j t _ ih =>
      rw [Finset.insert_union] at h
      obtain ⟨g,hg,e⟩ := drop hw hF (ho j (ht j (Finset.mem_insert_self _ _))) f h
      obtain ⟨u,hu,e'⟩ := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) g hg
      exact ⟨u,hu,(e.and e').mono fun _ he => he.1.trans he.2⟩
  have rep (k : ℕ) : ∃ f, On s f ∧ ∀ᶠ t in (D : Filter Sample), F f t = entry k t := by
    obtain ⟨g,⟨t,ht⟩,e⟩ := hf.2 (entry k) ⟨k+1,fun _ _ _ h => h k (Nat.lt_succ_self k)⟩
    have h : On ((t \ s) ∪ s) g := by
      intro a b hab
      apply ht
      intro i hi
      apply hab
      by_cases hs' : i ∈ s
      · exact Finset.mem_union.mpr (Or.inr hs')
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi,hs'⟩))
    obtain ⟨u,hu,hu'⟩ := compress (t \ s) (fun _ h => (Finset.mem_sdiff.mp h).2) g h
    refine ⟨u,hu,?_⟩
    filter_upwards [(hF _ _ ⟨_,ht⟩ ⟨_,hu⟩ Eq).mp hu',e] with t he he'
    exact Eq.trans (Eq.symm he) he'
  choose f hs' he' using rep
  let z (a : Space I) : Aux := (fun k => f k a, pure 0)
  have hc : Cylinder z :=
    ⟨s,fun a b e => Prod.ext (funext fun k => hs' k a b e) rfl⟩
  obtain ⟨k,hk⟩ := hg.1 z hc
  let P (t : Sample) := (G z t).1 k
  have hp : Uses k P := fun t u e h => congrArg (fun r : Aux => r.1 k) (hk t u e h)
  have hrd : ∀ᶠ t in (D : Filter Sample), P t = F (f k) t :=
    (hGF _ _ hc ⟨s,hs' k⟩ (fun u n => u.1 k = n)).mp (Eventually.of_forall fun _ => rfl)
  obtain ⟨t,hn,hr,ht⟩ := ((hd.escape k P hp).and (hrd.and (he' k))).exists
  exact hn (hr.trans ht).symm

/-! A linked family coded by finite tables. The entries in a row
are sets of truncated labels. Any finite prescription on rows can
be made at arbitrarily large codes. -/

private abbrev Label := ℕ → Bool
private abbrev Bits (n : ℕ) := Fin n → Bool
private abbrev DataAt (n : ℕ) := Bits n → Finset (Bits n)
private abbrev Table := Σ n : ℕ, DataAt n
private def bits (d : ℕ) (x : Label) : Bits d := fun i => x i

private structure Matrix where
  size : Label → ℕ → ℕ
  hit : Label → Label → Set ℕ
  room : ∀ r (S : Finset Label), ∀ᶠ n in atTop,
    (∀ a ∈ S, n ∈ hit r a) → S.card ≤ size r n
  many : ∀ (R : Finset Label) (T : Label → Finset Label) (k : ℕ),
    ∃ n ≥ k, ∀ r ∈ R, size r n ≤ (T r).card ∧ ∀ a ∈ T r, n ∈ hit r a

private lemma sep (S : Finset Label) : ∀ᶠ d : ℕ in atTop, InjOn (bits d) (↑S : Set Label) := by
  have H (a b : Label) : ∀ᶠ d : ℕ in atTop, bits d a = bits d b → a = b := by
    by_cases h : a = b
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    filter_upwards [eventually_gt_atTop i] with d hd
    exact fun e => (hi (congrFun e ⟨i,hd⟩)).elim
  have he : ∀ᶠ d : ℕ in atTop, ∀ a ∈ S, ∀ b ∈ S, bits d a = bits d b → a = b :=
    (eventually_all_finset S).mpr fun a _ => (eventually_all_finset S).mpr fun b _ => H a b
  exact he.mono fun _ h _ ha _ hb => h _ ha _ hb

private lemma matrix_exists : Nonempty Matrix := by
  classical
  have hinf : Infinite Table :=
    Infinite.of_injective (fun d => (⟨d,fun _ => ∅⟩ : Table))
      (fun _ _ h => congrArg Sigma.fst h)
  have hc : #Table = #ℕ := by
    rw [mk_nat]
    exact le_antisymm mk_le_aleph0 (aleph0_le_mk _)
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let L (n : ℕ) (r : Label) := (e.symm n).2 (bits (e.symm n).1 r)
  refine ⟨fun r n => (L n r).card,fun r a => {n | bits (e.symm n).1 a ∈ L n r},?_,?_⟩
  · intro r S
    obtain ⟨d,hd⟩ := eventually_atTop.mp (sep S)
    have hfin : (⋃ i ∈ Set.Iio d, range (fun t : DataAt i => e ⟨i,t⟩)).Finite :=
      (finite_Iio d).biUnion fun i _ => finite_range _
    obtain ⟨k,hk⟩ := hfin.bddAbove
    filter_upwards [eventually_gt_atTop k] with n hn
    have hg : d ≤ (e.symm n).1 := by
      by_contra! h
      exact hn.not_ge (hk (mem_biUnion h (mem_range.mpr ⟨(e.symm n).2,e.apply_symm_apply n⟩)))
    intro h
    exact Finset.card_le_card_of_injOn _ (fun _ ha => h _ ha) (hd _ hg)
  intro R T k
  obtain ⟨m,hm⟩ := ((finite_Iio k).image (fun n => (e.symm n).1)).bddAbove
  obtain ⟨d,hd,hi⟩ := ((eventually_gt_atTop m).and (sep R)).exists
  let f : R → Bits d := fun r => bits d r
  have hf : Function.Injective f :=
    fun a b h => Subtype.ext (hi a.property b.property h)
  let t : DataAt d := Function.extend f (fun r => (T r).image (bits d)) (fun _ => ∅)
  refine ⟨e ⟨d,t⟩,?_,?_⟩
  · by_contra! h
    have he := hm (mem_image_of_mem (fun n => (e.symm n).1) (show e ⟨d,t⟩ ∈ Iio k from h))
    simp only [Equiv.symm_apply_apply] at he
    exact hd.not_ge he
  intro r hr
  have ht : t (bits d r) = (T r).image (bits d) :=
    hf.extend_apply (fun r => (T r).image (bits d)) (fun _ => ∅) ⟨r,hr⟩
  simp only [L,mem_ofPred_eq]
  rw [e.symm_apply_apply]
  dsimp only
  rw [ht]
  exact ⟨Finset.card_image_le,fun _ h => Finset.mem_image_of_mem _ h⟩

private structure Rule where
  k : ℕ
  f : Sample → ℕ
  uses : Uses k f

private def Avoid (s : Finset Rule) (t : Sample) : Prop :=
  ∀ r ∈ s, entry r.k t ≠ r.f t

private lemma possible (s : Finset Rule) (x : ℕ) (hx : s.card < x)
    (hx' : ∀ r ∈ s, r.k < x) : ∃ t, t.1 = x ∧ Avoid s t := by
  classical
  have H (i : ℕ) (hi : i ≤ x) : ∃ u : Fin x → Fin x,
      ∀ r ∈ s, r.k < i → entry r.k ⟨x,u⟩ ≠ r.f ⟨x,u⟩ := by
    induction i with
    | zero => exact ⟨id,fun r _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      let t : Sample := ⟨x,u⟩
      have hh : (s.image (fun r => r.f t)).card < (Finset.range x).card :=
        by rw [Finset.card_range]; exact Finset.card_image_le.trans_lt hx
      obtain ⟨v,hv,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
      let a : Fin x := ⟨i,hi⟩
      let w := Function.update u a (⟨v,Finset.mem_range.mp hv⟩ : Fin x)
      let z : Sample := ⟨x,w⟩
      have he (m : ℕ) (hm : m < i) : entry m z = entry m t := by
        have hmx : m < x := by omega
        have e : (⟨m,hmx⟩ : Fin x) ≠ a := fun e => hm.ne (congrArg Fin.val e)
        simp [entry,z,t,w,hmx,Function.update_of_ne e]
      refine ⟨w,?_⟩
      intro r hr hi'
      have e : r.f z = r.f t := r.uses z t rfl (fun m h => he m (by omega))
      change entry r.k z ≠ r.f z
      rw [e]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h|h
      · rw [he _ h]
        exact hu r hr h
      rw [h]
      have ez : entry i z = v := by
        have hix : i < x := hi
        simp [z,entry,hix,w,a]
      rw [ez]
      exact fun he => hn (Finset.mem_image.mpr ⟨r,hr,he.symm⟩)
  obtain ⟨u,hu⟩ := H x le_rfl
  exact ⟨⟨x,u⟩,rfl,fun r hr => hu r hr (hx' r hr)⟩

open scoped Classical in
private def start : Filter Sample where
  sets := {A | ∃ (s : Finset Rule) (k : ℕ), ∀ t : Sample, k ≤ t.1 → Avoid s t → t ∈ A}
  univ_sets := ⟨∅,0,fun _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro a b ⟨s,k,h⟩ he
    exact ⟨s,k,fun t hk ha => he (h t hk ha)⟩
  inter_sets := by
    rintro a b ⟨s,k,h⟩ ⟨t,l,h'⟩
    refine ⟨s ∪ t,max k l,fun z hz ha => ⟨h z ((le_max_left _ _).trans hz) ?_,
      h' z ((le_max_right _ _).trans hz) ?_⟩⟩
    · exact fun r hr => ha r (Finset.mem_union.mpr (Or.inl hr))
    · exact fun r hr => ha r (Finset.mem_union.mpr (Or.inr hr))

private def Pat (M : Matrix) (R : Finset Label) (T : Label → Finset Label)
    (t : Sample) : Prop :=
  ∀ r ∈ R, M.size r t.1 ≤ (T r).card ∧ ∀ a ∈ T r, t.1 ∈ M.hit r a

private def Rich (M : Matrix) (L : Filter Sample) (used : Set Label) : Prop :=
  ∀ R T, (∀ r ∈ R, r ∉ used) → ∃ᶠ t in L, Pat M R T t

private lemma start_rich (M : Matrix) : Rich M start ∅ := by
  intro R T _
  apply frequently_iff.mpr
  rintro A ⟨s,k,h⟩
  obtain ⟨x,hx,hp⟩ := M.many R T (k + s.card + s.sup Rule.k + 1)
  have ht (r : Rule) (hr : r ∈ s) : r.k < x := by
    have := Finset.le_sup (f := Rule.k) hr
    omega
  obtain ⟨t,he,ha⟩ := possible s x (by omega) ht
  refine ⟨t,h t (by omega) ha,?_⟩
  unfold Pat
  rwa [he]

variable {M : Matrix} {L : Filter Sample} {B : Set Label}

/-- Disjoint prescriptions can be met together. -/
private lemma together (h : Rich M L B) {R S : Finset Label}
    (T V : Label → Finset Label) (hr : ∀ r ∈ R, r ∉ B) (hs : ∀ r ∈ S, r ∉ B)
    (hd : ∀ r ∈ R, r ∉ S) : ∃ᶠ t in L, Pat M R T t ∧ Pat M S V t := by
  classical
  let A (r : Label) := if r ∈ R then T r else V r
  have he : ∀ r ∈ R ∪ S, r ∉ B := by
    intro r h
    exact (Finset.mem_union.mp h).elim (hr r) (hs r)
  apply (h (R ∪ S) A he).mono
  intro t ht
  constructor
  · intro r hr
    simpa only [A,if_pos hr] using ht r (Finset.mem_union.mpr (Or.inl hr))
  intro r hs
  have hn : r ∉ R := fun hr => hd r hr hs
  simpa only [A,if_neg hn] using ht r (Finset.mem_union.mpr (Or.inr hs))

private def extendRow (M : Matrix) (L : Filter Sample) (r : Label)
    (f : Sample → ℕ) : Filter Sample where
  sets := {A | ∃ S : Finset Label, ∀ᶠ t in L,
    M.size r t.1 ≤ f t → (∀ a ∈ S, t.1 ∈ M.hit r a) → t ∈ A}
  univ_sets := ⟨∅,Eventually.of_forall fun _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro a b ⟨S,h⟩ he
    exact ⟨S,h.mono fun _ hh hl ha => he (hh hl ha)⟩
  inter_sets := by
    classical
    rintro a b ⟨S,h⟩ ⟨T,h'⟩
    refine ⟨S ∪ T,?_⟩
    filter_upwards [h,h'] with t ht ht'
    exact fun hl ha => ⟨ht hl fun i hi => ha i (Finset.mem_union.mpr (Or.inl hi)),
      ht' hl fun i hi => ha i (Finset.mem_union.mpr (Or.inr hi))⟩

private def Handled (M : Matrix) (L : Filter Sample) (f : Sample → ℕ) : Prop :=
  (∃ k : ℕ, ∀ᶠ t in L, f t ≤ k) ∨ ∃ r : Label,
    (∀ᶠ t in L, M.size r t.1 ≤ f t) ∧ ∀ a, ∀ᶠ t in L, t.1 ∈ M.hit r a

private lemma fresh (hb : #B < 𝔠) {A : Set Label} (ha : A.Countable) :
    ∃ r, r ∉ B ∪ A := by
  have he : #(B ∪ A : Set Label) < 𝔠 := by
    apply (mk_union_le _ _).trans_lt
    exact Cardinal.add_lt_of_lt aleph0_le_continuum hb
      ((mk_le_aleph0_iff.mpr ha.to_subtype).trans_lt aleph0_lt_continuum)
  by_contra! h
  have hh : B ∪ A = (univ : Set Label) := eq_univ_of_forall h
  rw [hh,mk_univ] at he
  change #(ℕ → Bool) < 𝔠 at he
  rw [← power_def,mk_bool,mk_nat] at he
  exact (lt_irrefl _ he)

private lemma next_filter (h : Rich M L B) (hb : #B < 𝔠) (f : Sample → ℕ) :
    ∃ (L' : Filter Sample) (C : Set Label), C.Countable ∧ L' ≤ L ∧
      Rich M L' (B ∪ C) ∧ Handled M L' f := by
  classical
  by_cases hh : ∃ k : ℕ, Rich M (L ⊓ 𝓟 {t | f t ≤ k}) B
  · obtain ⟨k,hk⟩ := hh
    exact ⟨_,∅,countable_empty,inf_le_left,by simpa using hk,
      Or.inl ⟨k,mem_inf_of_right (mem_principal_self _)⟩⟩
  have bad (k : ℕ) : ∃ (R : Finset Label) (T : Label → Finset Label),
      (∀ r ∈ R, r ∉ B) ∧ ∀ᶠ t in L, Pat M R T t → k < f t := by
    have hn : ¬ Rich M (L ⊓ 𝓟 {t | f t ≤ k}) B := fun he => hh ⟨k,he⟩
    unfold Rich at hn
    push Not at hn
    obtain ⟨R,T,hr,ht⟩ := hn
    refine ⟨R,T,hr,?_⟩
    have he : ∀ᶠ t in L, f t ≤ k → ¬ Pat M R T t := by
      exact eventually_inf_principal.mp (show ∀ᶠ t in L ⊓ 𝓟 {t | f t ≤ k},
        ¬ Pat M R T t from by simpa [Filter.Frequently] using ht)
    exact he.mono fun _ h h' => lt_of_not_ge fun hl => h hl h'
  choose R T hr ht using bad
  let A : Set Label := ⋃ k, (R k : Set Label)
  have hc : A.Countable := countable_iUnion fun k => (R k).countable_toSet
  obtain ⟨r,hout⟩ := fresh hb hc
  have hB : r ∉ B := fun he => hout (Or.inl he)
  have hA (k : ℕ) : r ∉ R k := fun he => hout (Or.inr (mem_iUnion.mpr ⟨k,he⟩))
  refine ⟨extendRow M L r f,insert r A,hc.insert _,?_,?_,?_⟩
  · intro X hX
    exact ⟨∅,(eventually_mem_set.mpr hX).mono fun _ e _ _ => e⟩
  · intro S V hs
    apply frequently_iff.mpr
    rintro X ⟨P,hP⟩
    let k := P.card
    let Q := insert r S
    let Z (a : Label) := if a = r then P else V a
    have hq : ∀ a ∈ Q, a ∉ B := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hB
      exact fun he => hs a ha (Or.inl he)
    have hd : ∀ a ∈ Q, a ∉ R k := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hA _
      exact fun he => hs a ha (Or.inr (mem_insert_of_mem _ (mem_iUnion.mpr ⟨k,he⟩)))
    obtain ⟨t,⟨hq',hr'⟩,he,hp⟩ := frequently_iff_forall_eventually_exists_and.mp
      (together h Z (T k) hq (hr k) hd) ((ht k).and hP)
    have hh : M.size r t.1 ≤ k ∧ ∀ a ∈ P, t.1 ∈ M.hit r a := by
      simpa [Z,k] using hq' r (Finset.mem_insert_self _ _)
    refine ⟨t,hp (hh.1.trans (he hr').le) hh.2,?_⟩
    intro a ha
    have hn : a ≠ r := fun e => hs a ha (Or.inr (Or.inl e))
    simpa [Z,hn] using hq' a (Finset.mem_insert_of_mem ha)
  · right
    refine ⟨r,⟨∅,Eventually.of_forall fun _ he _ => he⟩,fun a => ?_⟩
    exact ⟨{a},Eventually.of_forall fun _ _ he => he a (Finset.mem_singleton_self _)⟩

private abbrev Stage := Filter Sample × Set Label

private def prior {T : Type} (w : T → Stage) : Filter Sample :=
  start ⊓ ⨅ i, (w i).1

private def spent {T : Type} (w : T → Stage) : Set Label :=
  ⋃ i, (w i).2

private lemma rich_prior {T : Type} [LinearOrder T] {w : T → Stage}
    (hs : ∀ i, (w i).1 ≤ start) (hm : ∀ i j, i < j → (w j).1 ≤ (w i).1)
    (hr : ∀ i, Rich M (w i).1 (spent w)) : Rich M (prior w) (spent w) := by
  cases isEmpty_or_nonempty T with
  | inl he =>
    intro R V h
    have H := start_rich M R V (fun _ _ => notMem_empty _)
    simpa [prior] using H
  | inr he =>
    have hd : Directed (· ≥ ·) (fun i => (w i).1) := by
      intro i j
      rcases lt_trichotomy i j with h|rfl|h
      · exact ⟨j,hm i j h,le_rfl⟩
      · exact ⟨i,le_rfl,le_rfl⟩
      · exact ⟨i,le_rfl,hm j i h⟩
    let a := Classical.choice he
    have ha : (⨅ i, (w i).1) ≤ start := iInf_le_of_le a (hs a)
    unfold prior
    rw [inf_eq_right.mpr ha]
    intro R V h hn
    obtain ⟨i,hi⟩ := (mem_iInf_of_directed hd {t | ¬ Pat M R V t}).mp hn
    exact hr i R V h hi

private lemma small_spent {T : Type} (ht : #T < 𝔠) {w : T → Stage}
    (hc : ∀ i, (w i).2.Countable) : #(spent w) < 𝔠 := by
  apply (Cardinal.mk_iUnion_le (fun i => (w i).2)).trans_lt
  apply Cardinal.mul_lt_of_lt aleph0_le_continuum ht
  exact lt_of_le_of_lt (ciSup_le' fun i => mk_le_aleph0_iff.mpr (hc i).to_subtype)
    aleph0_lt_continuum

private abbrev Index := (𝔠 : Cardinal.{0}).ord.ToType

private def Valid (M : Matrix) (f : Sample → ℕ) (L : Filter Sample) (B : Set Label)
    (w : Stage) : Prop :=
  w.2.Countable ∧ w.1 ≤ L ∧ Rich M w.1 (B ∪ w.2) ∧ Handled M w.1 f

private lemma rich_mono {A : Set Label} (h : Rich M L B) (ha : B ⊆ A) : Rich M L A :=
  fun R T hr => h R T (fun r he hb => hr r he (ha hb))

private lemma build (M : Matrix) : ∃ D : Ultrafilter Sample,
    (D : Filter Sample) ≤ start ∧ ∀ f, Handled M (D : Filter Sample) f := by
  classical
  have : Infinite Sample :=
    Infinite.of_injective (fun n => (⟨n,id⟩ : Sample)) (fun _ _ h => congrArg Sigma.fst h)
  have he : #Index = #(Sample → ℕ) := by
    rw [← power_def,mk_nat,mk_eq_aleph0 Sample,aleph0_power_aleph0]
    exact mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let body (j : Index) (p : (i : Index) → i < j → Stage) : Stage :=
    let w := fun i : Iio j => p i i.property
    if h : ∃ a, Valid M (e j) (prior w) (spent w) a then h.choose else (start,∅)
  let W : Index → Stage := wellFounded_lt.fix body
  let pre (j : Index) (i : Iio j) := W i
  have ok (j : Index) : Valid M (e j) (prior (pre j)) (spent (pre j)) (W j) := by
    refine wellFounded_lt.induction
      (C := fun j => Valid M (e j) (prior (pre j)) (spent (pre j)) (W j)) j ?_
    intro j ih
    have hc : #(spent (pre j)) < 𝔠 :=
      small_spent (by simpa [Index] using mk_Iio_lt j) fun i => (ih i i.property).1
    have hr : Rich M (prior (pre j)) (spent (pre j)) := by
      apply rich_prior
      · exact fun i => (ih i i.property).2.1.trans inf_le_left
      · intro a b hab
        apply (ih b b.property).2.1.trans
        exact inf_le_of_right_le (iInf_le (fun i : Iio b.val => (pre b i).1) ⟨a,hab⟩)
      intro i
      apply rich_mono (ih i i.property).2.2.1
      rintro r (h|h)
      · obtain ⟨a,ha⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨a,mem_Iio.mpr (lt_trans (mem_Iio.mp a.property) (mem_Iio.mp i.property))⟩,ha⟩
      exact mem_iUnion.mpr ⟨i,h⟩
    obtain ⟨L,C,hL⟩ := next_filter hr hc (e j)
    have H : ∃ a, Valid M (e j) (prior (pre j)) (spent (pre j)) a := ⟨(L,C),hL⟩
    have defW : W j = body j (fun i _ => W i) := WellFounded.fix_eq _ _ _
    rw [defW]
    change Valid _ _ _ _ (if h : ∃ a, Valid M (e j) (prior (pre j)) (spent (pre j)) a
      then h.choose else (start,∅))
    rw [dif_pos H]
    exact H.choose_spec
  have hr : Rich M (prior W) (spent W) := by
    apply rich_prior
    · exact fun i => (ok i).2.1.trans inf_le_left
    · intro a b hab
      apply (ok b).2.1.trans
      exact inf_le_of_right_le (iInf_le (fun i : Iio b => (pre b i).1) ⟨a,hab⟩)
    intro i
    apply rich_mono (ok i).2.2.1
    rintro r (h|h)
    · obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨a,ha⟩
    exact mem_iUnion.mpr ⟨i,h⟩
  have hn : (prior W).NeBot := by
    refine ⟨fun h => hr ∅ (fun _ => ∅) (by simp) ?_⟩
    rw [h]
    simp
  let D := Ultrafilter.of (prior W)
  have hd : (D : Filter Sample) ≤ prior W := Ultrafilter.of_le _
  refine ⟨D,hd.trans inf_le_left,?_⟩
  intro f
  obtain ⟨i,rfl⟩ := e.surjective f
  have hl : (D : Filter Sample) ≤ (W i).1 :=
    hd.trans (inf_le_of_right_le (iInf_le _ i))
  rcases (ok i).2.2.2 with ⟨k,hk⟩|⟨r,hb,ha⟩
  · exact Or.inl ⟨k,hk.filter_mono hl⟩
  exact Or.inr ⟨r,hb.filter_mono hl,fun a => (ha a).filter_mono hl⟩

private lemma row_large {p : Ultrafilter ℕ} (hp : (p : Filter ℕ) ≤ cofinite)
    {r : Label} (hh : ∀ a, M.hit r a ∈ p) : Large p (M.size r) := by
  classical
  rw [Nat.cofinite_eq_atTop] at hp
  apply tendsto_atTop.2
  intro k
  obtain ⟨S,hS⟩ := Finset.exists_card_eq (α := Label) k
  have he : ∀ᶠ n in (p : Filter ℕ), ∀ a ∈ S, n ∈ M.hit r a :=
    (eventually_all_finset S).mpr fun a _ => hh a
  filter_upwards [he,(M.room r S).filter_mono hp] with n hn ht
  exact hS ▸ ht hn

private lemma unbounded {p : Ultrafilter ℕ}
    (h : ∀ f, Handled M (D : Filter Sample) f) (he : p = D.map Sigma.fst)
    (f : Sample → ℕ) (hf : Large D f) :
    ∃ r, (∀ᶠ t in (D : Filter Sample), M.size r t.1 ≤ f t) ∧ ∀ a, M.hit r a ∈ p := by
  rcases h f with ⟨k,hk⟩|⟨r,hr,ha⟩
  · obtain ⟨t,h₁,h₂⟩ := ((large.mp hf k).and hk).exists
    exact (h₁.not_ge h₂).elim
  exact ⟨r,hr,fun a => by rw [he]; exact ha a⟩

private lemma weak_point {p : Ultrafilter ℕ} (hp : (p : Filter ℕ) ≤ cofinite)
    (h : ∀ f, Handled M (D : Filter Sample) f) (he : p = D.map Sigma.fst) : Weak p := by
  classical
  intro C hc
  by_cases hn : C.Nonempty
  swap
  · exact ⟨univ,univ_mem,fun q hq => (hn ⟨q,hq⟩).elim⟩
  obtain ⟨q,hq⟩ := hc.exists_eq_range hn
  have hh (i : ℕ) : ∃ A ∈ p, A ∈ q i → q i = p := by
    by_cases hi : q i = p
    · exact ⟨univ,univ_mem,fun _ => hi⟩
    by_contra! h'
    exact hi (Ultrafilter.eq_of_le fun a ha => (h' a ha).1)
  choose A ha hA using hh
  have ex (n : ℕ) : ∃ i, n ≤ i ∨ n ∉ A i := ⟨n,Or.inl le_rfl⟩
  let f (n : ℕ) := Nat.find (ex n)
  have hf : Large p f := by
    apply tendsto_atTop.2
    intro k
    have hh' : ∀ᶠ n in (p : Filter ℕ), ∀ i ∈ Iio k, n ∈ A i :=
      (eventually_all_finite (finite_Iio k)).mpr fun i _ => ha i
    rw [Nat.cofinite_eq_atTop] at hp
    filter_upwards [hh',(eventually_ge_atTop k).filter_mono hp] with n hn hn'
    by_contra! hlt
    exact (Nat.find_spec (ex n)).elim (fun h => hlt.not_ge (hn'.trans h))
      (fun h => h (hn _ hlt))
  obtain ⟨r,hr,ha'⟩ := unbounded h he (fun t => f t.1) (by rw [he] at hf; exact hf)
  let E := {n | M.size r n ≤ f n}
  have hE : E ∈ p := by rw [he]; exact hr
  let Bad (i : ℕ) := {a | M.hit r a ∩ E ∈ q i ∧ (q i : Filter ℕ) ≤ cofinite ∧ q i ≠ p}
  have fin (i : ℕ) : (Bad i).Finite := by
    by_contra hi
    obtain ⟨s,hs,hc'⟩ := Set.Infinite.exists_subset_card_eq hi (i+1)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨h₁,h₂,h₃⟩ := hs ha
    have hall : ∀ᶠ n in (q i : Filter ℕ), ∀ a ∈ s, n ∈ M.hit r a :=
      (eventually_all_finset s).mpr fun a h => mem_of_superset (hs h).1 inter_subset_left
    apply h₃
    apply hA i
    rw [Nat.cofinite_eq_atTop] at h₂
    change ∀ᶠ n in (q i : Filter ℕ), n ∈ A i
    filter_upwards [hall,h₁,(M.room r s).filter_mono h₂] with n hn hn' hr'
    have hlt : i < f n := lt_of_lt_of_le (by omega : i < s.card) ((hr' hn).trans hn'.2)
    exact of_not_not fun h => Nat.find_min (ex n) hlt (Or.inr h)
  obtain ⟨a,ha⟩ : ∃ a : Label, a ∉ ⋃ i, Bad i := by
    by_contra! hall
    have hh : (univ : Set Label).Countable :=
      (countable_iUnion fun i => (fin i).countable).mono (by intro a _; exact hall a)
    have hle : #Label ≤ ℵ₀ := mk_le_aleph0_iff.mpr (countable_univ_iff.mp hh)
    change #(ℕ → Bool) ≤ ℵ₀ at hle
    rw [← power_def,mk_bool,mk_nat] at hle
    exact aleph0_lt_continuum.not_ge hle
  refine ⟨M.hit r a ∩ E,inter_mem (ha' a) hE,?_⟩
  rw [hq]
  rintro _ ⟨i,rfl⟩ hi he'
  exact of_not_not fun e => ha (mem_iUnion.mpr ⟨i,he',hi,e⟩)

private lemma exists_wanted : ∃ D, Wanted D := by
  classical
  obtain ⟨M⟩ := matrix_exists
  obtain ⟨D,hd,h⟩ := build M
  let p := D.map Sigma.fst
  have hp : (p : Filter ℕ) ≤ cofinite := by
    rw [Nat.cofinite_eq_atTop]
    exact (show Large D (Sigma.fst : Sample → ℕ) from tendsto_atTop.2 fun k =>
      hd (show {t : Sample | k ≤ t.1} ∈ start from ⟨∅,k,fun _ e _ => e⟩))
  refine ⟨D,?_,weak_point hp h rfl,?_⟩
  · intro k f hf
    let r : Rule := ⟨k,f,hf⟩
    exact hd (show {t | entry k t ≠ f t} ∈ start from
      ⟨{r},0,fun _ _ ha => ha r (Finset.mem_singleton_self _)⟩)
  intro f hf
  obtain ⟨r,hr,ha⟩ := unbounded (p := p) h rfl f hf
  exact ⟨M.size r,row_large hp ha,hr⟩

end LimitPower

open LimitPower

theorem OMA.solution : type_of% @OMA.S_mo_347989.main := by
  obtain ⟨D,hd⟩ := exists_wanted
  exact ⟨D,fun _ _ _ _ _ hw => noIso hd hw⟩
