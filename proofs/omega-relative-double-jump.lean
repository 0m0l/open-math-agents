import OMAStatements.S_omega_relative_double_jump
import Mathlib

namespace OMAPf
open OMA.S_omega_relative_double_jump
open Encodable

/-! ## Part A: a degenerate universal machine -/

def U0 : Set ℕ → List Bool →. List Bool := fun _ _ => Part.none

lemma hU0 : IsUniversal U0 := by
  refine ⟨fun X => ⟨RecursiveIn.none, ?_⟩, fun X g _ => ⟨0, fun s => ?_⟩⟩
  · intro p q _ hp
    exact absurd hp Part.not_none_dom
  · have hset : {l | ∃ p : List Bool, p.length = l ∧ s ∈ U0 X p} = (∅ : Set ℕ) := by
      ext l
      simp [U0]
    have h : KM (U0 X) s = 0 := by
      unfold KM
      rw [hset]
      exact Nat.sInf_empty
    omega

lemma halting_U0 (X : Set ℕ) : halting (U0 X) = 0 := by
  simp [halting, U0]

lemma bits_zero : bits 0 = ∅ := by
  ext n
  simp only [bits, Set.mem_setOf_eq, zero_mul, Int.floor_zero, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk⟩
  omega

lemma chi_empty : chi ∅ = fun _ => Part.some 0 := by
  funext n
  simp [chi]

/-! ## Part B: the diagonal argument -/

lemma diag (A : Set ℕ) (hA : Partrec (chi A)) :
    ∃ d : ℕ →. ℕ, Partrec d ∧ ∀ a, (d a).Dom ↔ a ∉ A := by
  refine ⟨fun a => Nat.rfind fun _ => (chi A a).map fun v => decide (v = 0), ?_, ?_⟩
  · apply Partrec.rfind
    apply Partrec.map (hA.comp Computable.fst)
    exact (Primrec.eq.comp Primrec.snd (Primrec.const (0:ℕ))).decide.to₂.to_comp
  · intro a
    by_cases ha : a ∈ A
    · simp [chi, ha]
      intro hd
      obtain ⟨n, hn, -⟩ := Nat.rfind_dom.mp hd
      exact absurd (Part.mem_some_iff.mp hn) (by decide)
    · simp [chi, ha]
      exact Nat.rfind_dom.mpr ⟨0, Part.mem_some _, fun h => absurd h (Nat.not_lt_zero _)⟩

lemma not_partrec (ev : ℕ → ℕ →. ℕ) (hev : IsJumpUniversal ev) :
    ¬ Partrec (chi (jump2 ev)) := by
  intro hA
  obtain ⟨d, hd, hdd⟩ := diag _ hA
  obtain ⟨e, he⟩ := hev.2 d hd.recursiveIn
  have h1 := hdd e
  subst he
  have h2 : e ∈ jump2 ev ↔ (ev e e).Dom := Iff.rfl
  exact iff_not_self (h2.trans h1)

/-! ## Part C: a universal machine relative to the halting problem -/

open Classical in
noncomputable def x0 : ℕ → Bool := fun n => decide (n ∈ jump0)

def realOracle (x : ℕ → Bool) (n : ℕ) : Part ℕ := Part.some (x n).toNat

lemma chi_jump0 : chi jump0 = realOracle x0 := by
  funext n
  by_cases h : n ∈ jump0 <;> simp [chi, realOracle, x0, h]

def pre {α : Type} (x : ℕ → α) (n : ℕ) : List α := List.ofFn (fun i : Fin n => x i)

@[simp] lemma plen {α : Type} (x : ℕ → α) (n : ℕ) : (pre x n).length = n := by simp [pre]

lemma ps {α : Type} (x : ℕ → α) (n : ℕ) : pre x (n+1) = pre x n ++ [x n] := by
  unfold pre
  rw [List.ofFn_succ', List.concat_eq_append]; rfl

section OC
open Filter

inductive OCode
  | zero | succ | left | right | query
  | pair (a b : OCode) | comp (a b : OCode) | prec (a b : OCode) | rfind (a : OCode)

def OCode.eval (q : ℕ →. ℕ) : OCode → ℕ →. ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => n.unpair.1
  | .right => fun n => n.unpair.2
  | .query => q
  | .pair a b => fun n => Nat.pair <$> a.eval q n <*> b.eval q n
  | .comp a b => fun n => (b.eval q n).bind (a.eval q)
  | .prec a b => fun p =>
      p.unpair.2.rec (a.eval q p.unpair.1) fun i ih => ih.bind fun u =>
        b.eval q (Nat.pair p.unpair.1 (Nat.pair i u))
  | .rfind a => fun n => Nat.rfind fun i => (fun m => m = 0) <$> a.eval q (Nat.pair n i)

theorem recursiveIn_code (q : ℕ →. ℕ) (f : ℕ →. ℕ) (hf : Nat.RecursiveIn {q} f) :
    ∃ c : OCode, c.eval q = f := by
  induction hf with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle g hg => exact ⟨.query, (Set.mem_singleton_iff.mp hg).symm⟩
  | pair _ _ i j => obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j; exact ⟨.pair a b,rfl⟩
  | comp _ _ i j => obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j; exact ⟨.comp a b,rfl⟩
  | prec _ _ i j => obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j; exact ⟨.prec a b,rfl⟩
  | rfind _ i => obtain ⟨a,rfl⟩ := i; exact ⟨.rfind a,rfl⟩

theorem OCode.eventually_eval {I : Type*} (l : Filter I) {q : ℕ →. ℕ} {p : I → ℕ →. ℕ}
    (hp : ∀ n a, a ∈ q n → ∀ᶠ i in l, a ∈ p i n) (c : OCode) :
    ∀ n a, a ∈ c.eval q n → ∀ᶠ i in l, a ∈ c.eval (p i) n := by
  induction c with
  | zero | succ | left | right => exact fun _ _ h => Eventually.of_forall (fun _ => h)
  | query => exact hp
  | pair a b ia ib =>
    intro n r h
    change r ∈ ((a.eval q n).map Nat.pair).bind (fun f => (b.eval q n).map f) at h
    obtain ⟨_,hh,hb⟩ := Part.mem_bind_iff.mp h
    obtain ⟨u,hu,rfl⟩ := (Part.mem_map_iff _).mp hh
    obtain ⟨v,hv,rfl⟩ := (Part.mem_map_iff _).mp hb
    filter_upwards [ia n u hu, ib n v hv] with i hi hj
    exact Part.mem_bind_iff.mpr ⟨_, Part.mem_map _ hi, Part.mem_map _ hj⟩
  | comp a b ia ib =>
    intro n r h
    obtain ⟨u,hu,hr⟩ := Part.mem_bind_iff.mp h
    filter_upwards [ib n u hu, ia u r hr] with i hi hj
    exact Part.mem_bind_iff.mpr ⟨u,hi,hj⟩
  | prec a b ia ib =>
    intro n
    unfold eval
    induction n.unpair.2 with
    | zero => exact ia _
    | succ k ih =>
      intro r h
      obtain ⟨u,hu,hr⟩ := Part.mem_bind_iff.mp h
      filter_upwards [ih u hu, ib _ r hr] with i hi hj
      exact Part.mem_bind_iff.mpr ⟨u,hi,hj⟩
  | rfind a ia =>
    intro n r h
    have he (m : ℕ) (v : Bool) :
        v ∈ ((a.eval q (Nat.pair n m)).map (fun i => decide (i=0))) →
        ∀ᶠ k in l, v ∈ ((a.eval (p k) (Nat.pair n m)).map (fun i => decide (i=0))) := by
      intro hm
      obtain ⟨v',hv',rfl⟩ := (Part.mem_map_iff _).mp hm
      filter_upwards [ia _ v' hv'] with k hk
      exact Part.mem_map _ hk
    have ht := he r true (Nat.rfind_spec h)
    have hf := eventually_all.mpr fun i : Fin r => he i false (Nat.rfind_min h i.isLt)
    filter_upwards [ht,hf] with k h₁ h₂
    exact Nat.mem_rfind.mpr ⟨h₁,fun {m} hm => h₂ ⟨m,hm⟩⟩

def wordOracle (w : List Bool) (n : ℕ) : Part ℕ := (Part.ofOption w[n]?).map Bool.toNat

theorem wordOracle_sound {w : List Bool} {x : ℕ → Bool}
    (hw : ∀ i : Fin w.length, x i = w[i]) :
    ∀ n a, a ∈ wordOracle w n → a ∈ realOracle x n := by
  intro n a ha
  by_cases hn : n < w.length
  · simpa [wordOracle, List.getElem?_eq_getElem hn, realOracle, hw ⟨n,hn⟩] using ha
  · simp [wordOracle, List.getElem?_eq_none (by omega : w.length ≤ n)] at ha

theorem eval_word_sound (c : OCode) {w : List Bool} {x : ℕ → Bool}
    (hw : ∀ i : Fin w.length, x i = w[i]) {n a : ℕ} :
    a ∈ c.eval (wordOracle w) n → a ∈ c.eval (realOracle x) n := by
  apply c.eventually_eval (pure ()) (p := fun _ => realOracle x)
  exact fun n a ha => Eventually.of_forall (fun _ => wordOracle_sound hw n a ha)

theorem eval_initial_eventually (c : OCode) (x : ℕ → Bool) {n a : ℕ} :
    a ∈ c.eval (realOracle x) n → ∀ᶠ k : ℕ in atTop, a ∈ c.eval (wordOracle (pre x k)) n := by
  refine c.eventually_eval atTop (p := fun k : ℕ => wordOracle (pre x k)) ?_ n a
  intro m r hr
  filter_upwards [eventually_gt_atTop m] with k hk
  simpa [wordOracle, pre, List.getElem?_eq_getElem
    (by simpa : m < (List.ofFn fun i : Fin k => x i).length), realOracle] using hr

open Computable in
theorem OCode.word_partrec (c : OCode) : Partrec₂ (fun w n => c.eval (wordOracle w) n) := by
  let unp : Computable Nat.unpair := Primrec.unpair.to_comp
  let np : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  induction c with
  | zero => exact (Computable.const 0).partrec
  | succ => exact (Computable.succ.comp snd).partrec
  | left => exact (fst.comp (unp.comp snd)).partrec
  | right => exact (snd.comp (unp.comp snd)).partrec
  | query => exact (Computable.ofOption list_getElem?).map ((Primrec.dom_bool Bool.toNat).to_comp.comp snd).to₂
  | pair a b ia ib =>
    have h : Partrec (fun s : List Bool × ℕ => (a.eval (wordOracle s.1) s.2).bind (fun u =>
        (b.eval (wordOracle s.1) s.2).map (Nat.pair u))) :=
      ia.bind (((ib.comp (fst.comp fst) (snd.comp fst)).map
        ((np.comp (snd.comp fst) snd).to₂)).to₂)
    exact h.of_eq fun s => by
      apply Part.ext
      intro r
      simp [OCode.eval, Seq.seq, Part.mem_bind_iff, Part.mem_map_iff]
  | comp a b ia ib =>
    exact ib.bind (ia.comp (fst.comp fst) snd).to₂
  | prec a b ia ib =>
    exact Partrec.nat_rec (snd.comp (unp.comp snd)) (ia.comp fst (fst.comp (unp.comp snd)))
      (ib.comp (fst.comp fst) (np.comp (fst.comp (unp.comp (snd.comp fst))) (np.comp
        (fst.comp snd) (snd.comp snd)))).to₂
  | rfind a ia =>
    apply Partrec.rfind
    apply Partrec.map (ia.comp (fst.comp fst) (np.comp (snd.comp fst) snd))
    exact (Primrec.eq.comp Primrec.snd (Primrec.const (0:ℕ))).decide.to₂.to_comp

theorem eval_initial_iff (c : OCode) (x : ℕ → Bool) (n a : ℕ) :
    a ∈ c.eval (realOracle x) n ↔ ∃ k, a ∈ c.eval (wordOracle (pre x k)) n := by
  constructor
  · exact fun h => (eval_initial_eventually c x h).exists
  · rintro ⟨k,h⟩
    apply eval_word_sound c _ h
    intro i
    exact (List.get_ofFn (fun j : Fin k => x j) i).symm

theorem eval_word_code (c : OCode) : ∃ e : Nat.Partrec.Code, ∀ w n,
    Nat.Partrec.Code.eval e (Encodable.encode (w,n)) = c.eval (wordOracle w) n := by
  obtain ⟨e,he⟩ := Nat.Partrec.Code.exists_code.mp c.word_partrec
  refine ⟨e, fun w n => ?_⟩
  simp [he, Encodable.encodek, Part.map_id']

end OC

/-! ### Closure framework for total functions computable in an oracle -/

section CF
variable {O : Set (ℕ →. ℕ)} {A B D : Type} [Primcodable A] [Primcodable B] [Primcodable D]

def C (O : Set (ℕ →. ℕ)) (f : A → B) : Prop :=
  ∃ g, Nat.RecursiveIn O g ∧ ∀ x, g (encode x) = Part.some (encode (f x))

lemma into {f : A → B} (h : ComputableIn O f) : C O f := by
  unfold ComputableIn RecursiveIn at h
  exact ⟨_, h, fun x => by simp⟩

lemma pr {f : A → B} (h : Primrec f) : C O f := into h.to_comp.computableIn
lemma cI : C O (fun a : A => a) := pr Primrec.id
lemma cK (b : B) : C O (fun _ : A => b) := pr (Primrec.const b)
lemma cL : C O (fun x : A × B => x.1) := pr Primrec.fst
lemma cR : C O (fun x : A × B => x.2) := pr Primrec.snd
lemma C.cp {f : B → D} {g : A → B} (h : C O f) (i : C O g) :
    C O (fun a => f (g a)) := by
  obtain ⟨_,h,e⟩ := h
  obtain ⟨_,i,d⟩ := i
  exact ⟨_, h.comp i, fun a => by simp [Bind.bind,d]; exact (Part.bind_some _ _).trans (e _)⟩
lemma C.p {f : A → B} {g : A → D} (h : C O f) (i : C O g) :
    C O (fun a => (f a,g a)) := by
  obtain ⟨_,h,e⟩ := h
  obtain ⟨_,i,d⟩ := i
  exact ⟨_, h.pair i, fun a => by rw [e,d]; simp [Seq.seq,Functor.map,Part.map_some,Part.bind_some]⟩

lemma loop {f : A → B} {s : A × ℕ × B → B} (h : C O f) (i : C O s) :
    C O (fun a : A × ℕ => Nat.rec (motive := fun _ => B) (f a.1)
      (fun j b => s (a.1,j,b)) a.2) := by
  obtain ⟨g,h,e⟩ := h
  obtain ⟨t,i,d⟩ := i
  refine ⟨_, h.prec i, ?_⟩
  rintro ⟨a,n⟩
  rw [show encode (a,n) = Nat.pair (encode a) n from rfl, Nat.unpair_pair]
  induction n with
  | zero => exact e a
  | succ n ih =>
    simp only [ih]
    exact (Part.bind_some _ _).trans (d (a,n,_))

lemma two {f : B → D → A} {X : Type} [Primcodable X] {u : X → B} {v : X → D}
    (h : Primrec₂ f) (i : C O u) (j : C O v) : C O (fun a => f (u a) (v a)) :=
  (pr (f := fun a : B × D => f a.1 a.2) h).cp (i.p j)

lemma snoc {u : A → List B} {v : A → B} (i : C O u) (j : C O v) :
    C O (fun a => u a ++ [v a]) :=
  two Primrec.list_append i (two Primrec.list_cons j (cK []))

lemma pc {x : ℕ → A} (h : C O x) : C O (pre x) := by
  have t := (loop (O := O) (A := ℕ) (cK ([] : List A))
    (snoc (cR.cp cR) (h.cp (cL.cp cR)))).cp ((cK 0).p cI)
  convert t using 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ps, ih]

end CF

/-! ### The machine -/

noncomputable def T (e n m : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln m.unpair.2 (Denumerable.ofNat Nat.Partrec.Code e)
    (Encodable.encode (pre x0 m.unpair.1, n))

noncomputable def ev0 (e n : ℕ) : Part ℕ :=
  (Nat.rfind fun m => Part.some (T e n m).isSome).map fun m => (T e n m).getD 0

lemma hev0_2 (g : ℕ →. ℕ) (hg : RecursiveIn {chi jump0} g) : ∃ e, ev0 e = g := by
  rw [RecursiveIn.iff_nat, chi_jump0] at hg
  obtain ⟨c, rfl⟩ := recursiveIn_code _ _ hg
  obtain ⟨e', he'⟩ := eval_word_code c
  have hT : ∀ n m b, T (encode e') n m = some b → b ∈ c.eval (realOracle x0) n := by
    intro n m b h
    unfold T at h
    rw [Denumerable.ofNat_encode] at h
    have h2 := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr h)
    rw [he'] at h2
    exact (eval_initial_iff c x0 n b).mpr ⟨_, h2⟩
  refine ⟨encode e', funext fun n => Part.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · unfold ev0 at ha
    obtain ⟨m, hm, rfl⟩ := (Part.mem_map_iff _).mp ha
    have hs : (T (encode e') n m).isSome = true :=
      (Part.mem_some_iff.mp (Nat.rfind_spec hm)).symm
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    rw [hb]
    exact hT n m b hb
  · obtain ⟨k, hk⟩ := (eval_initial_iff c x0 n a).mp ha
    rw [← he'] at hk
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hk
    have hTs : T (encode e') n (Nat.pair k s) = some a := by
      unfold T
      rw [Denumerable.ofNat_encode, Nat.unpair_pair]
      exact Option.mem_def.mp hs
    obtain ⟨m, hm, -⟩ := Nat.rfind_min' (p := fun m => (T (encode e') n m).isSome)
      (m := Nat.pair k s) (by simp only [hTs, Option.isSome_some])
    have hs' : (T (encode e') n m).isSome = true :=
      (Part.mem_some_iff.mp (Nat.rfind_spec hm)).symm
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'
    have hab : a = b := Part.mem_unique ha (hT n m b hb)
    subst hab
    unfold ev0
    exact (Part.mem_map_iff _).mpr ⟨m, hm, by simp [hb]⟩

lemma Cx0 : C {chi jump0} x0 := by
  refine ⟨chi jump0, Nat.RecursiveIn.oracle _ (Set.mem_singleton _), fun n => ?_⟩
  by_cases h : n ∈ jump0 <;> simp [chi, x0, h]

lemma CT : C {chi jump0} (fun q : (ℕ × ℕ) × ℕ => T q.1.1 q.1.2 q.2) := by
  have hpre : C {chi jump0} (pre x0) := pc Cx0
  have h1 : Primrec (fun z : ((ℕ × ℕ) × ℕ) × List Bool => z.1.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have h2 : Primrec (fun z : ((ℕ × ℕ) × ℕ) × List Bool =>
      Denumerable.ofNat Nat.Partrec.Code z.1.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have h3 : Primrec (fun z : ((ℕ × ℕ) × ℕ) × List Bool => Encodable.encode (z.2, z.1.1.2)) :=
    Primrec.encode.comp (Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hG : Primrec (fun z : ((ℕ × ℕ) × ℕ) × List Bool =>
      Nat.Partrec.Code.evaln z.1.2.unpair.2 (Denumerable.ofNat Nat.Partrec.Code z.1.1.1)
        (Encodable.encode (z.2, z.1.1.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp ((h1.pair h2).pair h3)
  have hk : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  exact (pr hG).cp (cI.p (hpre.cp (pr hk)))

lemma comp_map {O : Set (ℕ →. ℕ)} {Rf v : ℕ →. ℕ} (hR : Nat.RecursiveIn O Rf)
    (hv : Nat.RecursiveIn O v) :
    Nat.RecursiveIn O (fun a => (Rf a).bind fun m => v (Nat.pair a m)) := by
  refine (hv.comp ((Nat.Partrec.recursiveIn Nat.Partrec.some).pair hR)).of_eq fun a => ?_
  have e1 : (Nat.pair <$> Part.some a <*> Rf a) = (Rf a).map (Nat.pair a) := by
    simp [Seq.seq]
  exact (congrArg (fun x => Part.bind x v) e1).trans (Part.bind_map _ _ _)

lemma hev0_1 : RecursiveIn {chi jump0} (fun x : ℕ × ℕ => ev0 x.1 x.2) := by
  have hc : Primrec (fun o : Option ℕ => bif o.isSome then (0:ℕ) else 1) :=
    Primrec.cond Primrec.option_isSome (Primrec.const 0) (Primrec.const 1)
  have hd : Primrec (fun o : Option ℕ => o.getD 0) :=
    Primrec.option_getD.comp Primrec.id (Primrec.const 0)
  obtain ⟨gt, hgt, et⟩ := (pr (O := {chi jump0}) hc).cp CT
  obtain ⟨gv, hgv, evv⟩ := (pr (O := {chi jump0}) hd).cp CT
  have h := comp_map (Nat.RecursiveIn.rfind hgt) hgv
  unfold RecursiveIn
  refine h.of_eq fun a => ?_
  obtain ⟨x, rfl⟩ : ∃ x : ℕ × ℕ, encode x = a :=
    ⟨Denumerable.ofNat _ a, Denumerable.encode_ofNat a⟩
  have hb : ∀ b : Bool, (fun m : ℕ => decide (m = 0)) <$>
      Part.some (encode (bif b then (0:ℕ) else 1)) = Part.some b := by
    intro b
    cases b <;> rfl
  have h1 : ∀ n, (fun m : ℕ => decide (m = 0)) <$> gt (Nat.pair (encode x) n) =
      Part.some (T x.1 x.2 n).isSome := by
    intro n
    have e1 : gt (Nat.pair (encode x) n) = _ := et (x, n)
    rw [e1]
    exact hb _
  have h2 : ∀ m, gv (Nat.pair (encode x) m) = Part.some ((T x.1 x.2 m).getD 0) := by
    intro m
    have e2 : gv (Nat.pair (encode x) m) = _ := evv (x, m)
    rw [e2]
    rfl
  simp only [h1, h2, Part.bind_some_eq_map, Encodable.encodek, Part.coe_some, Part.bind_some,
    ev0]
  exact (Part.map_id' (f := (encode : ℕ → ℕ)) (fun _ => rfl) _).symm

lemma hev0 : IsJumpUniversal ev0 := ⟨hev0_1, hev0_2⟩

end OMAPf

theorem OMA.disproof : ¬ (type_of% @OMA.S_omega_relative_double_jump.main) := by
  intro h
  obtain ⟨X, hX⟩ := h OMAPf.U0 OMAPf.hU0 OMAPf.ev0 OMAPf.hev0
  rw [OMAPf.halting_U0, OMAPf.bits_zero, OMAPf.chi_empty] at hX
  exact OMAPf.not_partrec _ OMAPf.hev0 hX.partrec_of_const
