import OMAStatements.S_mo_143455

open OMA.S_mo_143455
namespace WBound
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {n : ℕ} {p q : X → Prop}

def L (x : Baire) : Baire := fun i => x (2*i)
def R (x : Baire) : Baire := fun i => x (2*i+1)

lemma ml : Measurable L := measurable_pi_lambda _ fun _ => measurable_pi_apply _
lemma mr : Measurable R := measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma pair (a b : Baire) : ∃ c, L c = a ∧ R c = b := by
  refine ⟨fun i => if i % 2 = 0 then a (i/2) else b (i/2), ?_, ?_⟩
  · funext i
    simp [L]
  · funext i
    simp [R, show (2*i+1)/2 = i by omega]

lemma changeP (h : SigmaLevel n p) (e : ∀ x, p x ↔ q x) : SigmaLevel n q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

lemma pre (h : SigmaLevel n p) {f : Y → X} (hf : Measurable f) :
    SigmaLevel n (fun y => p (f y)) := by
  induction n generalizing X Y with
  | zero =>
    rw [SigmaLevel] at *
    exact hf h
  | succ k ih =>
    rw [SigmaLevel] at *
    obtain ⟨a, ha, e⟩ := h
    exact ⟨_, ih ha ((hf.comp measurable_fst).prodMk measurable_snd), fun y => e (f y)⟩

lemma both (h : SigmaLevel n p) (g : SigmaLevel n q) :
    SigmaLevel n (fun x => p x ∧ q x) ∧ SigmaLevel n (fun x => p x ∨ q x) := by
  induction n generalizing X with
  | zero =>
    simp only [SigmaLevel] at *
    exact ⟨h.inter g, h.union g⟩
  | succ k ih =>
    simp only [SigmaLevel] at *
    obtain ⟨a, ha, ea⟩ := h
    obtain ⟨b, hb, eb⟩ := g
    constructor
    · have t := (ih (pre ha (measurable_fst.prodMk (ml.comp measurable_snd)))
        (pre hb (measurable_fst.prodMk (mr.comp measurable_snd)))).2
      refine ⟨_, t, fun x => ?_⟩
      rw [ea, eb]
      constructor
      · rintro ⟨⟨u, hu⟩, v, hv⟩
        obtain ⟨c, hc, hd⟩ := pair u v
        exact ⟨c, by simp [hc, hd, hu, hv]⟩
      · rintro ⟨c, hc⟩
        exact ⟨⟨L c, fun z => hc (.inl z)⟩, R c, fun z => hc (.inr z)⟩
    · refine ⟨_, (ih ha hb).1, fun x => ?_⟩
      rw [ea, eb]
      grind

lemma borel (n : ℕ) (h : MeasurableSet {x | p x}) : SigmaLevel n p := by
  induction n generalizing X with
  | zero => rwa [SigmaLevel]
  | succ k ih =>
    rw [SigmaLevel]
    refine ⟨fun z => ¬ p z.1, ih (measurable_fst h.compl), fun x => ?_⟩
    simp

lemma up (h : SigmaLevel n p) : SigmaLevel (n+1) p := by
  induction n generalizing X with
  | zero => exact borel _ (by simpa [SigmaLevel] using h)
  | succ k ih =>
    rw [SigmaLevel] at h ⊢
    obtain ⟨a, ha, e⟩ := h
    exact ⟨a, ih ha, e⟩

lemma exReal {a : X × Baire → Prop} (h : SigmaLevel (n+1) a) :
    SigmaLevel (n+1) (fun x => ∃ y, a (x,y)) := by
  rw [SigmaLevel] at h ⊢
  obtain ⟨b, hb, e⟩ := h
  refine ⟨_, pre hb ((measurable_fst.prodMk (ml.comp measurable_snd)).prodMk
    (mr.comp measurable_snd)), fun x => ?_⟩
  simp only [e, Function.comp_apply]
  constructor
  · rintro ⟨u,v,hv⟩
    obtain ⟨c,hc,hd⟩ := pair u v
    exact ⟨c, by simpa [hc, hd]⟩
  · rintro ⟨c,hc⟩
    exact ⟨L c, R c, hc⟩

def Rep (k : ℕ) (d a : X → Prop) : Prop :=
  ∃ b, SigmaLevel k b ∧ ∀ x, d x → (a x ↔ b x)

def Amb (k : ℕ) (d a : X → Prop) : Prop :=
  Rep k d a ∧ Rep k d (fun x => ¬ a x)

variable {d : X → Prop}

lemma Rep.congr (h : Rep n d p) (e : ∀ x, d x → (p x ↔ q x)) : Rep n d q := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,ha,fun x hx => (e x hx).symm.trans (ea x hx)⟩

lemma Rep.join (h : Rep n d p) (g : Rep n d q) :
    Rep n d (fun x => p x ∧ q x) ∧ Rep n d (fun x => p x ∨ q x) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  exact ⟨⟨_, (both ha hb).1, fun x hx => and_congr (ea x hx) (eb x hx)⟩,
    ⟨_, (both ha hb).2, fun x hx => or_congr (ea x hx) (eb x hx)⟩⟩

lemma Amb.neg (h : Amb n d p) : Amb n d (fun x => ¬ p x) :=
  ⟨h.2, h.1.congr fun _ _ => not_not.symm⟩

lemma Amb.conj (h : Amb n d p) (g : Amb n d q) : Amb n d (fun x => p x ∧ q x) :=
  ⟨(h.1.join g.1).1, (h.2.join g.2).2.congr fun _ _ => by tauto⟩

lemma Amb.disj (h : Amb n d p) (g : Amb n d q) : Amb n d (fun x => p x ∨ q x) :=
  ⟨(h.1.join g.1).2, (h.2.join g.2).1.congr fun _ _ => by tauto⟩

lemma Amb.congr (h : Amb n d p) (e : ∀ x, d x → (p x ↔ q x)) : Amb n d q :=
  ⟨h.1.congr e, h.2.congr fun x hx => not_congr (e x hx)⟩

lemma Amb.pull (h : Amb n d p) {f : Y → X} (hf : Measurable f) :
    Amb n (fun y => d (f y)) (fun y => p (f y)) := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := h
  exact ⟨⟨_,pre ha hf,fun y => ea (f y)⟩,⟨_,pre hb hf,fun y => eb (f y)⟩⟩

lemma strat (hn : n ≠ 0) {a : (X × Baire) × Baire → Prop}
    (h : Rep n (fun z => d z.1.1) (fun z => ¬ a z)) :
    Rep (n+1) d (fun x => ∃ s, ∀ m, a ((x,s),m)) := by
  obtain ⟨b,hb,eb⟩ := h
  refine ⟨fun x => ∃ s, ¬ ∃ m, b ((x,s),m), ?_, fun x hx => ?_⟩
  · rw [SigmaLevel]
    cases n with
    | zero => contradiction
    | succ k => exact ⟨_,exReal hb,fun _ => Iff.rfl⟩
  · simp only [not_exists, ← fun s m => eb ((x,s),m) hx, not_not]

lemma win (P : Plays) {A B : X → Baire → Prop}
    (ha : Amb n (fun z : X × Baire => d z.1) (fun z => A z.1 z.2))
    (hb : Amb n (fun z : X × Baire => d z.1) (fun z => B z.1 z.2)) :
    Amb n (fun z : (X × Baire) × Baire => d z.1.1)
      (fun z => P.win (A z.1.1) (B z.1.1) (z.1.2,z.2)) := by
  have hm : Measurable (fun z : (X × Baire) × Baire => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hl : Amb n (fun z : (X × Baire) × Baire => d z.1.1)
      (fun z => P.legal (z.1.2,z.2)) :=
    ⟨⟨_,borel n (hm P.measurable_legal),fun _ _ => Iff.rfl⟩,
     ⟨_,borel n (hm P.measurable_legal.compl),fun _ _ => Iff.rfl⟩⟩
  have l := ha.pull ((measurable_fst.comp measurable_fst).prodMk (P.measurable_left.comp hm))
  have r := hb.pull ((measurable_fst.comp measurable_fst).prodMk (P.measurable_right.comp hm))
  apply (hl.conj ((l.conj r).disj (l.neg.conj r.neg))).congr
  intro z _
  simp only [Plays.win, Function.comp_apply]
  tauto

lemma game (hn : n ≠ 0) (G : WadgeGames n) {A B : X → Baire → Prop}
    (ha : Amb n (fun z : X × Baire => d z.1) (fun z => A z.1 z.2))
    (hb : Amb n (fun z : X × Baire => d z.1) (fun z => B z.1 z.2))
    (da : ∀ x, d x → DeltaLevel n (A x)) (db : ∀ x, d x → DeltaLevel n (B x)) :
    Amb (n+1) d (fun x => WadgeLE (A x) (B x)) := by
  constructor
  · exact (strat hn (win G.second ha hb).2).congr fun x hx =>
      (G.second_spec _ _ (da x hx) (db x hx)).symm
  · exact (strat hn (win G.first ha hb).neg.2).congr fun x hx =>
      (G.first_spec _ _ (da x hx) (db x hx)).symm

variable (N : CompleteNorm n) (C : ContinuousCodes)

def valid (x : Baire) := N.U (L x)
def cut (x y : Baire) := N.belowPi (C.eval (R x,y), L x)

lemma code {f : X → Baire} (hf : Measurable f) (hd : ∀ x, d x → valid N (f x)) :
    Amb n (fun z : X × Baire => d z.1) (fun z => cut N C (f z.1) z.2) := by
  have hm : Measurable (fun z : X × Baire => (C.eval (R (f z.1), z.2), L (f z.1))) :=
    (C.measurable_eval.comp ((mr.comp (hf.comp measurable_fst)).prodMk measurable_snd)).prodMk
      (ml.comp (hf.comp measurable_fst))
  exact ⟨⟨_,pre N.sigma_class hm, fun z hz =>
    (N.pi_spec _ (hd _ hz) _).trans (N.sigma_spec _ (hd _ hz) _).symm⟩,
    ⟨_,pre N.pi_class hm,fun _ _ => Iff.rfl⟩⟩

lemma delta (x : Baire) (hx : valid N x) : DeltaLevel n (cut N C x) := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ :=
    code N C measurable_id (d := valid N) (fun _ h => h)
  exact ⟨changeP (pre ha (measurable_const.prodMk measurable_id)) (fun y => (ea (x,y) hx).symm),
    changeP (pre hb (measurable_const.prodMk measurable_id)) (fun y => (eb (x,y) hx).symm)⟩

lemma represent (k : ℕ) (M : CompleteNorm (k+1)) (A : Baire → Prop)
    (h : DeltaLevel (k+1) A) :
    ∃ x, valid M x ∧ cut M C x = A := by
  obtain ⟨f,hf⟩ := M.complete A h.2
  obtain ⟨c,hc⟩ := C.codes f
  have he : MeasurableSet {z : Baire × Baire | f z.2 = z.1} :=
    measurableSet_eq_fun (f.continuous.measurable.comp measurable_snd) measurable_fst
  obtain ⟨t,ht,bt⟩ := M.bounded _ (exReal (both (pre h.1 measurable_snd)
    (borel _ he)).1) (by
      rintro y ⟨x,hx,heq⟩
      change f x = y at heq
      subst y
      exact (hf x).mp hx)
  obtain ⟨x,hx,hc'⟩ := pair t c
  refine ⟨x, by simpa [valid,hx], ?_⟩
  funext y
  apply propext
  simp only [cut,hx,hc',hc,M.pi_spec t ht, ← hf]
  exact ⟨And.left,fun hy => ⟨hy,bt _ ⟨y,hy,rfl⟩⟩⟩

lemma full (h : DeltaLevel n d) (a : Amb n d p) :
    DeltaLevel n (fun x => d x ∧ p x) := by
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := a
  exact ⟨changeP (both h.1 hu).1 (fun x => by by_cases e : d x <;> simp [e, eu]),
    changeP (both h.2 hv).2 (fun x => by by_cases e : d x <;> simp [e, ev])⟩

lemma toAmb (h : DeltaLevel n p) : Amb n (fun _ => True) p :=
  ⟨⟨_,h.1,fun _ _ => Iff.rfl⟩,⟨_,h.2,fun _ _ => Iff.rfl⟩⟩

lemma ofAmb (h : Amb n (fun _ => True) p) : DeltaLevel n p := by
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := h
  exact ⟨changeP hu fun x => (eu x trivial).symm,changeP hv fun x => (ev x trivial).symm⟩

lemma domain {f : X → Baire} (hf : Measurable f) :
    DeltaLevel (n+1) (fun x => valid N (f x)) := by
  have h := pre N.coanalytic (ml.comp hf)
  refine ⟨?_,up h⟩
  rw [SigmaLevel]
  exact ⟨_, pre h measurable_fst, fun x => by simp [valid,Function.comp_apply]⟩

open Order Cardinal

lemma bound {α : Ordinal.{0}} {r : Baire → Set.Iio α} (hr : Function.Surjective r)
    (h : DeltaLevel n (fun z : Baire × Baire => r z.1 ≤ r z.2)) :
    α ≤ projectiveOrdinal n := by
  unfold projectiveOrdinal
  refine le_csSup ?_ ⟨r, hr, h⟩
  refine ⟨(succ (#Baire)).ord, ?_⟩
  rintro β ⟨f,hf,_⟩
  apply le_of_lt
  rw [Cardinal.lt_ord, lt_succ_iff]
  have hle := Cardinal.lift_mk_le_lift_mk_of_surjective hf
  simpa only [Cardinal.lift_lift, Cardinal.mk_Iio_ordinal, Cardinal.lift_le] using hle

variable {α : Ordinal.{0}} (W : WadgeRanking n α)

open Classical in
noncomputable def value (x : Baire) : Set.Iio (succ α) :=
  if h : valid N x then
    ⟨(W.rank ⟨cut N C x,delta N C x h⟩).val, lt_trans (W.rank _).property (lt_succ α)⟩
  else ⟨α,lt_succ α⟩

lemma invalid : ∃ x, ¬ valid N x := by
  by_contra! h
  obtain ⟨t,ht,bt⟩ := N.bounded (fun _ => True) (borel _ (by simp)) (by
    intro x _
    obtain ⟨c,hc,_⟩ := pair x x
    simpa [valid,hc] using h c)
  exact lt_irrefl _ (bt t trivial)

lemma onto (k : ℕ) (M : CompleteNorm (k+1)) (V : WadgeRanking (k+1) α) :
    Function.Surjective (value M C V) := by
  rintro ⟨β,hβ⟩
  change β < succ α at hβ
  rcases (lt_succ_iff.mp hβ).eq_or_lt with e|lt
  · obtain ⟨x,hx⟩ := invalid M
    exact ⟨x,Subtype.ext (by simp [value,hx,e])⟩
  · obtain ⟨⟨A,hA⟩,e⟩ := V.onto ⟨β,lt⟩
    obtain ⟨x,hx,ex⟩ := represent C k M A hA
    refine ⟨x,Subtype.ext ?_⟩
    subst A
    simp [value,hx,e]

lemma comparison (hn : n ≠ 0) (G : WadgeGames n) :
    DeltaLevel (n+1) (fun z : Baire × Baire => value N C W z.1 ≤ value N C W z.2) := by
  let D := fun z : Baire × Baire => valid N z.1 ∧ valid N z.2
  have a := code N C (d := D) measurable_fst (fun _ h => h.1)
  have b := code N C (d := D) measurable_snd (fun _ h => h.2)
  have da : ∀ z, D z → DeltaLevel n (cut N C z.1) := fun z h => delta N C _ h.1
  have db : ∀ z, D z → DeltaLevel n (cut N C z.2) := fun z h => delta N C _ h.2
  have dc : ∀ z, D z → DeltaLevel n (fun y => ¬ cut N C z.2 y) :=
    fun z h => ofAmb (toAmb (db z h)).neg
  have g := (game hn G a b da db).disj (game hn G a b.neg da dc)
  have l := toAmb (domain N (measurable_fst (α := Baire) (β := Baire)))
  have r := toAmb (domain N (measurable_snd (α := Baire) (β := Baire)))
  have u := full (ofAmb (l.conj r)) g
  apply ofAmb
  apply (r.neg.disj (toAmb u)).congr
  rintro ⟨x,y⟩ _
  by_cases hx : valid N x
  · by_cases hy : valid N y
    · simp only [value,dif_pos hx,dif_pos hy,Subtype.mk_le_mk,hx,hy,not_true,
        false_or,true_and]
      exact (W.compare ⟨_,delta N C x hx⟩ ⟨_,delta N C y hy⟩).symm
    · simp [value,hx,hy,Subtype.mk_le_mk]
      exact le_of_lt (W.rank ⟨_,delta N C x hx⟩).property
  · by_cases hy : valid N y
    · simp [value,hx,hy,Subtype.mk_le_mk]
      exact (W.rank ⟨_,delta N C y hy⟩).property
    · simp [value,hx,hy]
end WBound

theorem OMA.solution : type_of% @OMA.S_mo_143455.main := by
  intro n hn α N C G W
  obtain ⟨k,rfl⟩ := hn
  exact lt_of_lt_of_le (Order.lt_succ α)
    (WBound.bound (WBound.onto C (2*k) N W) (WBound.comparison N C W (by omega) G))
