import OMAStatements.S_mo_510194

open Ordinal Cardinal Set Filter OMA.S_mo_510194

namespace Luzin

def Starts {α : Type} (s : List α) (x : ℕ → α) : Prop :=
  ∀ i (h : i < s.length), s[i] = x i

theorem Starts.shorter {α : Type} {s t : List α} {x : ℕ → α}
    (h : Starts t x) (hst : s <+: t) : Starts s x :=
  fun i hi => (hst.getElem hi).trans (h i _)

theorem Starts.take {α : Type} {s t : List α} {x : ℕ → α}
    (hs : Starts s x) (ht : Starts t x) (hle : s.length ≤ t.length) :
    t.take s.length = s := by
  apply List.ext_getElem
  · simp [hle]
  · intro i hi hj
    rw [List.getElem_take, ht, hs]

theorem Starts.next {α : Type} {s : List α} {x : ℕ → α}
    (hs : Starts s x) : Starts (s ++ [x s.length]) x := by
  intro i hi
  by_cases h : i < s.length
  · rw [List.getElem_append_left h, hs]
  · simp at hi
    have e : i = s.length := by omega
    subst i
    simp

abbrev Seq := ℕ → OmegaOne
abbrev Word := List OmegaOne
abbrev Op := Word → Word

def Meets (F : ℕ → Op) (x : Seq) : Prop :=
  ∀ n k : ℕ, ∃ u : Word, k ≤ u.length ∧ Starts (u ++ F n u) x

def Possible (P : Seq → Prop) (s : Word) : Prop :=
  ∀ F : ℕ → Op, ∃ x, Starts s x ∧ P x ∧ Meets F x

def Stable (P : Seq → Prop) (s : Word) : Prop :=
  ∀ t, s <+: t → Possible P t

theorem avoid {P : Seq → Prop} {s : Word} (h : ¬Possible P s) :
    ∃ F, ∀ x, Starts s x → P x → ¬Meets F x := by
  unfold Possible at h
  push Not at h
  exact h

theorem refine_possible {P : Seq → Prop} {s : Word} (h : Possible P s) :
    ∃ t, s <+: t ∧ Stable P t := by
  classical
  by_contra! hn
  have bad (u : Word) : ∃ v, s <+: u → ¬Possible P (u ++ v) := by
    by_cases hu : s <+: u
    · have ht := hn u hu
      unfold Stable at ht
      push Not at ht
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := ht
      exact ⟨v, fun _ => hv⟩
    · exact ⟨[], fun h' => (hu h').elim⟩
  choose g hg using bad
  have localBad (t : Word) : ∃ F, ¬Possible P t → ∀ x, Starts t x → P x → ¬Meets F x := by
    by_cases ht : Possible P t
    · exact ⟨fun _ _ => [], fun h' => (h' ht).elim⟩
    · exact ⟨_, fun _ => (avoid ht).choose_spec⟩
  choose G hG using localBad
  let F : ℕ → Op
    | 0 => g
    | n + 1 => fun u => G (u.take n.unpair.1) n.unpair.2 u
  obtain ⟨x, hx, hp, hm⟩ := h F
  obtain ⟨u, hu, hgu⟩ := hm 0 s.length
  change Starts (u ++ g u) x at hgu
  have hsu : s <+: u := List.prefix_iff_eq_take.mpr
    (hx.take (hgu.shorter (List.prefix_append _ _)) hu).symm
  let t := u ++ g u
  apply hG t (hg u hsu) x hgu hp
  intro n k
  obtain ⟨v, hv, hfv⟩ := hm (Nat.pair t.length n + 1) (max k t.length)
  have he : v.take t.length = t :=
    hgu.take (hfv.shorter (List.prefix_append _ _)) (le_of_max_le_right hv)
  exact ⟨v, le_of_max_le_left hv, by simpa [F, Nat.unpair_pair, he] using hfv⟩

theorem possible_union {P : Seq → Prop} {Q : ℕ → Seq → Prop} {s : Word}
    (h : Possible P s) (hQ : ∀ x, P x → ∃ n, Q n x) : ∃ n, Possible (Q n) s := by
  by_contra! hn
  choose F hF using fun n => avoid (hn n)
  obtain ⟨x, hx, hp, hm⟩ := h (fun k => F k.unpair.1 k.unpair.2)
  obtain ⟨n, hq⟩ := hQ x hp
  apply hF n x hx hq
  intro i k
  simpa only [Nat.unpair_pair] using hm (Nat.pair n i) k

theorem thread {α : Type} (p : ℕ → List α)
    (hp : ∀ n, p n <+: p (n+1)) (hl : ∀ n, (p n).length < (p (n+1)).length) :
    ∃ x, (∀ n, Starts (p n) x) ∧ ∀ n, n ≤ (p n).length := by
  have hm (i j : ℕ) (h : i ≤ j) : p i <+: p j := by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hp _)
  have hn : ∀ n, n ≤ (p n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact lt_of_le_of_lt ih (hl n)
  refine ⟨fun i => (p (i+1))[i]'(hn (i+1)), ?_, hn⟩
  intro n i hi
  exact ((hm n (max n (i+1)) (le_max_left ..)).getElem hi).trans
    ((hm (i+1) (max n (i+1)) (le_max_right ..)).getElem (hn (i+1))).symm

def Fits (a : OmegaOne) (s : Word) : Prop := ∀ b ∈ s, b < a

def ClosedFor (a : OmegaOne) (F : ℕ → Op) : Prop :=
  ∀ n s, Fits a s → Fits a (F n s)

theorem Fits.append {a : OmegaOne} {s t : Word} (h : Fits a s) (h' : Fits a t) :
    Fits a (s ++ t) := by
  intro b hb
  exact (List.mem_append.mp hb).elim (h b) (h' b)

theorem Fits.add {a : OmegaOne} {s : Word} (h : Fits a s) (b : Iio a) :
    Fits a (s ++ [b.val]) :=
  h.append (by simp only [Fits, List.mem_singleton, forall_eq]; exact b.property)

theorem enumerate {a : OmegaOne} {e : ℕ → Iio a} (he : Function.Surjective e)
    {p : ℕ → Word} {x : Seq} (hp : ∀ n, Starts (p n) x)
    (hl : ∀ n, n ≤ (p n).length) (ha : ∀ n, Fits a (p n))
    (hm : ∀ n, (e n).val ∈ p (n+1)) : range x = Iio a := by
  ext b
  constructor
  · rintro ⟨i, rfl⟩
    rw [← hp (i+1) i (hl (i+1))]
    exact ha _ _ (List.getElem_mem _)
  · intro hb
    obtain ⟨n, hn⟩ := he ⟨b, hb⟩
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem (hm n)
    exact ⟨i, (hp _ i hi).symm.trans (hi'.trans (congrArg Subtype.val hn))⟩

theorem meet_all {a : OmegaOne} {F : ℕ → Op} (hc : ClosedFor a F)
    (e : ℕ → Iio a) (he : Function.Surjective e) :
    ∃ x, range x = Iio a ∧ Meets F x := by
  let u (n : ℕ) (s : Word) := s ++ [(e n).val]
  let p : ℕ → Word := Nat.rec [] fun n s => u n s ++ F n.unpair.1 (u n s)
  have step (n : ℕ) : u n (p n) <+: p (n+1) := List.prefix_append _ _
  have extn (n : ℕ) : p n <+: p (n+1) := (List.prefix_append _ _).trans (step n)
  have grow (n : ℕ) : (p n).length < (p (n+1)).length := by
    exact lt_of_lt_of_le (by simp [u]) (step n).length_le
  obtain ⟨x, hx, hl⟩ := thread p extn grow
  have fit (n : ℕ) : Fits a (p n) := by
    induction n with
    | zero => exact fun b h => by simp [p] at h
    | succ n ih =>
      have h := ih.add (e n)
      exact h.append (hc _ _ h)
  refine ⟨x, enumerate he hx hl fit (fun n => (step n).mem (by simp [u])), ?_⟩
  intro i k
  let n := Nat.pair i k
  have hk : k ≤ n := Nat.right_le_pair _ _
  refine ⟨u n (p n), hk.trans ((hl n).trans (List.prefix_append _ _).length_le), ?_⟩
  have h := hx (n+1)
  change Starts (u n (p n) ++ F n.unpair.1 (u n (p n))) x at h
  rwa [show n.unpair.1 = i by simp [n]] at h

theorem represent {A : Set OmegaOne} (ha : MeasureTheory.AnalyticSet (codeSet A)ᶜ) :
    ∃ f : (ℕ → ℕ) → Code, Continuous f ∧ range f = (codeSet A)ᶜ := by
  obtain ⟨β, top, pol, g, hg, hr⟩ :=
    MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp ha
  have hn : (fun _ => true) ∈ (codeSet A)ᶜ := by
    rintro ⟨a, _, e, _, h⟩
    exact (lt_irrefl (e 0)) ((h 0 0).mp rfl)
  rw [← hr] at hn
  obtain ⟨b, _⟩ := hn
  let _ : Nonempty β := ⟨b⟩
  obtain ⟨u, hu, hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  exact ⟨g ∘ u, hg.comp hu, by rw [range_comp, hs.range_eq, image_univ, hr]⟩

noncomputable def coding (x : Seq) : Code := fun p => decide (x p.1 < x p.2)

abbrev MapCode := (ℕ → ℕ) → Code

def Witness (f : MapCode) (t : List ℕ) (x : Seq) : Prop :=
  ∃ y, Starts t y ∧ f y = coding x

theorem limit_witness {f : MapCode} (hf : Continuous f)
    {p : ℕ → Word} {q : ℕ → List ℕ} {x : Seq} {y : ℕ → ℕ}
    (hp : ∀ n, Starts (p n) x) (hq : ∀ n, Starts (q n) y)
    (lp : ∀ n, n ≤ (p n).length) (lq : ∀ n, n ≤ (q n).length)
    (hs : ∀ n, Stable (Witness f (q n)) (p n)) : f y = coding x := by
  have h (n : ℕ) : ∃ w z, Starts (p n) w ∧ Starts (q n) z ∧ f z = coding w := by
    obtain ⟨w, hw, ⟨z, hz, he⟩, _⟩ := hs n _ List.prefix_rfl (fun _ _ => [])
    exact ⟨w, z, hw, hz, he⟩
  choose w z hw hz he using h
  have ht : Tendsto z atTop (nhds y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (hz n i (hn.trans_le (lq n))).symm.trans (hq n i _)
  apply tendsto_nhds_unique ((hf.tendsto y).comp ht)
  apply tendsto_pi_nhds.mpr
  rintro ⟨i, j⟩
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  have eq (k : ℕ) (hk : k < n) : w n k = x k :=
    (hw n k (hk.trans_le (lp n))).symm.trans (hp n k _)
  simp only [Function.comp_apply, he, coding, eq i hi, eq j hj]

theorem advance (f : MapCode) (t : List ℕ) (u : Word) :
    ∃ (v : Word) (d : ℕ), Possible (Witness f t) u →
      u <+: v ∧ Stable (Witness f (t ++ [d])) v := by
  by_cases hu : Possible (Witness f t) u
  · have h (x : Seq) (hx : Witness f t x) : ∃ d : ℕ, Witness f (t ++ [d]) x := by
      obtain ⟨y, hy, he⟩ := hx
      exact ⟨_, y, hy.next, he⟩
    obtain ⟨d, hd⟩ := possible_union (Q := fun d => Witness f (t ++ [d])) hu h
    obtain ⟨v, hv, hs⟩ := refine_possible hd
    exact ⟨v, d, fun _ => ⟨hv, hs⟩⟩
  · exact ⟨[], 0, fun h => (hu h).elim⟩

theorem realize {f : MapCode} (hf : Continuous f) {s : Word}
    (hs : Stable (Witness f []) s) :
    ∃ F, ∀ a, ClosedFor a F → ∀ e : ℕ → Iio a, Function.Surjective e →
      ∃ x, range x = Iio a ∧ coding x ∈ range f := by
  choose v d hv using advance f
  obtain ⟨r, hr⟩ := exists_surjective_nat (List ℕ)
  let F : ℕ → Op
    | 0 => fun _ => s
    | n+1 => v (r n)
  refine ⟨F, ?_⟩
  intro a hc e he
  have fit (t : List ℕ) (u : Word) (h : Fits a u) : Fits a (v t u) := by
    obtain ⟨n, rfl⟩ := hr t
    exact hc (n+1) u h
  let step (n : ℕ) (z : Word × List ℕ) : Word × List ℕ :=
    let u := z.1 ++ [(e n).val]
    (v z.2 u, z.2 ++ [d z.2 u])
  let z : ℕ → Word × List ℕ := Nat.rec (s, []) step
  let p (n : ℕ) := (z n).1
  let q (n : ℕ) := (z n).2
  let u (n : ℕ) := p n ++ [(e n).val]
  have st (n : ℕ) : Stable (Witness f (q n)) (p n) := by
    induction n with
    | zero => exact hs
    | succ n ih => exact (hv (q n) (u n) (ih _ (List.prefix_append _ _))).2
  have extn (n : ℕ) : u n <+: p (n+1) :=
    (hv (q n) (u n) (st n _ (List.prefix_append _ _))).1
  have fits (n : ℕ) : Fits a (p n) := by
    induction n with
    | zero => exact hc 0 [] (by simp [Fits])
    | succ n ih => exact fit (q n) (u n) (ih.add (e n))
  have qt (n : ℕ) : q (n+1) = q n ++ [d (q n) (u n)] := rfl
  obtain ⟨x, hx, lx⟩ := thread p
    (fun n => (List.prefix_append _ _).trans (extn n))
    (fun n => lt_of_lt_of_le (by simp [u]) (extn n).length_le)
  obtain ⟨y, hy, ly⟩ := thread q (fun n => by rw [qt]; exact List.prefix_append _ _)
    (fun n => by rw [qt]; simp)
  exact ⟨x, enumerate he hx lx fits (fun n => (extn n).mem (by simp [u])),
    y, limit_witness hf hx hy lx ly st⟩

theorem dichotomy {f : MapCode} (hf : Continuous f) :
    ∃ (F : ℕ → Op) (b : Prop), ∀ a, ClosedFor a F → ∀ e : ℕ → Iio a,
      Function.Surjective e → ∃ x, range x = Iio a ∧ (coding x ∈ range f ↔ b) := by
  by_cases h : Possible (Witness f []) []
  · obtain ⟨s, _, hs⟩ := refine_possible h
    obtain ⟨F, hF⟩ := realize hf hs
    exact ⟨F, True, fun a hc e he => by simpa using hF a hc e he⟩
  · obtain ⟨F, hF⟩ := avoid h
    refine ⟨F, False, fun a hc e he => ?_⟩
    obtain ⟨x, hx, hm⟩ := meet_all hc e he
    refine ⟨x, hx, iff_false_intro ?_⟩
    rintro ⟨y, hy⟩
    exact hF x (by simp [Starts]) ⟨y, by simp [Starts], hy⟩ hm

theorem compare_names {x y : Seq} {a : OmegaOne} (hx : range x = Iio a)
    (h : ∀ i j, x i < x j → y i < y j) (i : ℕ) : x i ≤ y i := by
  have wf : WellFounded (fun i j => x i < x j) := InvImage.wf x wellFounded_lt
  induction i using wf.induction with
  | h i ih =>
    by_contra! hi
    have ha : x i ∈ Iio a := hx ▸ mem_range_self i
    have hm : y i ∈ range x := hx.symm ▸ (show y i ∈ Iio a from hi.trans ha)
    obtain ⟨j, hj⟩ := hm
    have hj' : x j < x i := hj.symm ▸ hi
    exact (h j i hj').not_ge (hj ▸ ih j hj' : y i ≤ y j)

theorem code_iff {a : OmegaOne} {x : Seq} (hx : range x = Iio a) (A : Set OmegaOne) :
    coding x ∈ codeSet A ↔ a ∈ A := by
  constructor
  · rintro ⟨b, hb, e, he, hc⟩
    let y : Seq := fun i => (e i).val
    have hy : range y = Iio b := by
      ext c
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro h
        obtain ⟨i, hi⟩ := he ⟨c, h⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have h (i j : ℕ) : x i < x j ↔ y i < y j := by
      change x i < x j ↔ e i < e j
      simpa only [coding, decide_eq_true_eq] using hc i j
    have eq : x = y := funext fun i => le_antisymm
      (compare_names hx (fun i j => (h i j).mp) i)
      (compare_names hy (fun i j => (h i j).mpr) i)
    have hab : a = b := Iio_injective (hx.symm.trans ((congrArg range eq).trans hy))
    exact hab.symm ▸ hb
  · intro ha
    let e : ℕ → Iio a := fun i => ⟨x i, by rw [← hx]; exact mem_range_self i⟩
    refine ⟨a, ha, e, ?_, ?_⟩
    · intro c
      have h : c.val ∈ range x := by rw [hx]; exact c.property
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Subtype.ext hi⟩
    · intro i j
      exact decide_eq_true_iff

theorem decide_set {A : Set OmegaOne} (ha : MeasureTheory.AnalyticSet (codeSet A)ᶜ) :
    ∃ (F : ℕ → Op) (b : Prop), ∀ a, ClosedFor a F → ∀ e : ℕ → Iio a,
      Function.Surjective e → (a ∈ A ↔ b) := by
  obtain ⟨f, hf, hr⟩ := represent ha
  obtain ⟨F, b, h⟩ := dichotomy hf
  refine ⟨F, ¬b, fun a hc e he => ?_⟩
  obtain ⟨x, hx, hb⟩ := h a hc e he
  rw [hr, mem_compl_iff, code_iff hx] at hb
  exact not_not.symm.trans (not_congr hb)

theorem size : #OmegaOne = ℵ₁ := by
  unfold OmegaOne
  rw [mk_toType, card_omega]

theorem small (a : OmegaOne) : (Iio a).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff, ← Ordinal.card_type
    (α := Iio a) LT.lt, type_Iio_lt]
  have h := (isInitial_omega 1).card_lt_card.mpr (typein_lt_self a)
  rwa [card_omega] at h

def enlarge (F : ℕ → ℕ → Op) (S : Set OmegaOne) : Set OmegaOne :=
  S ∪ (⋃ b : S, Iio b.val) ∪
    ⋃ i, ⋃ j, ⋃ u : List S, {b | b ∈ F i j (u.map Subtype.val)}

theorem enlarge_countable (F : ℕ → ℕ → Op) {S : Set OmegaOne} (h : S.Countable) :
    (enlarge F S).Countable := by
  classical
  let _ := h.to_subtype
  apply (h.union (countable_iUnion (fun b : S => small b.val))).union
  apply countable_iUnion
  intro i
  apply countable_iUnion
  intro j
  apply countable_iUnion
  intro u
  simpa using (F i j (u.map Subtype.val)).toFinset.finite_toSet.countable

theorem lift_word {S : Set OmegaOne} (s : Word) (h : ∀ b ∈ s, b ∈ S) :
    ∃ u : List S, u.map Subtype.val = s := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨u, hu⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨⟨a, h a (by simp)⟩ :: u, by simp [hu]⟩

theorem bound_word {S : ℕ → Set OmegaOne} (hm : Monotone S)
    (s : Word) (h : ∀ b ∈ s, b ∈ ⋃ n, S n) : ∃ n, ∀ b ∈ s, b ∈ S n := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h a (by simp))
    obtain ⟨j, hj⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max i j, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | ht
    · exact hm (le_max_left ..) hi
    · exact hm (le_max_right ..) (hj b ht)

theorem closed_above (F : ℕ → ℕ → Op) (c : OmegaOne) :
    ∃ a : OmegaOne, c < a ∧ ∀ i, ClosedFor a (F i) := by
  let S : ℕ → Set OmegaOne := Nat.rec {c} (fun _ => enlarge F)
  have hs (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact enlarge_countable F ih
  have hm : Monotone S :=
    monotone_nat_of_le_succ (fun _ _ h => Or.inl (Or.inl h))
  let X := ⋃ n, S n
  have hx : X.Countable := countable_iUnion hs
  have hn : Xᶜ.Nonempty := by
    by_contra h
    have hu : X = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    rw [hu, ← le_aleph0_iff_set_countable, mk_univ, size] at hx
    exact aleph0_lt_aleph_one.not_ge hx
  let a := wellFounded_lt.min Xᶜ hn
  have ha : a ∉ X := wellFounded_lt.min_mem Xᶜ hn
  have iff_lt (b : OmegaOne) : b ∈ X ↔ b < a := by
    constructor
    · intro hb
      rcases lt_trichotomy b a with h | rfl | h
      · exact h
      · exact (ha hb).elim
      · obtain ⟨n, hn'⟩ := mem_iUnion.mp hb
        apply False.elim
        apply ha
        exact mem_iUnion.mpr ⟨n+1, Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b, hn'⟩, h⟩))⟩
    · intro h
      by_contra hb
      exact wellFounded_lt.not_lt_min Xᶜ hb h
  refine ⟨a, (iff_lt c).mp (mem_iUnion.mpr ⟨0, mem_singleton c⟩), ?_⟩
  intro i j s h b hb
  obtain ⟨n, h'⟩ := bound_word hm s (fun d hd => (iff_lt d).mpr (h d hd))
  obtain ⟨u, hu⟩ := lift_word s h'
  apply (iff_lt b).mp
  refine mem_iUnion.mpr ⟨n+1, ?_⟩
  change b ∈ enlarge F (S n)
  exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr
    ⟨u, show b ∈ F i j (u.map Subtype.val) by rwa [hu]⟩⟩⟩)

theorem contradiction_of_analytic
    (H : ∀ A : Set OmegaOne, MeasureTheory.AnalyticSet (codeSet A)ᶜ) : False := by
  have hcard : #OmegaOne ≤ #(Set ℕ) := by
    rw [size, mk_set_nat]
    exact aleph_one_le_continuum
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hcard
  choose F b hb using fun i : ℕ => decide_set (H {a | i ∈ g a})
  have unique (a c : OmegaOne) (hca : c < a) (hc : ∀ i, ClosedFor a (F i)) :
      g a = {i | b i} := by
    let _ : Nonempty (Iio a) := ⟨⟨c, hca⟩⟩
    let _ := (small a).to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat (Iio a)
    ext i
    exact hb i a (hc i) e he
  obtain ⟨c⟩ : Nonempty OmegaOne := mk_ne_zero_iff.mp (by
    rw [size]
    exact (lt_of_le_of_lt (bot_le : (0 : Cardinal) ≤ ℵ₀) aleph0_lt_aleph_one).ne')
  obtain ⟨a, ha, hFa⟩ := closed_above F c
  obtain ⟨d, hd, hFd⟩ := closed_above F a
  exact hd.ne (g.injective ((unique a c ha hFa).trans (unique d a hd hFd).symm))

end Luzin

theorem OMA.solution : type_of% @OMA.S_mo_510194.main := by
  intro H
  exact (Luzin.contradiction_of_analytic H).elim
