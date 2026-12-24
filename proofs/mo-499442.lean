import OMAStatements.S_mo_499442
import Mathlib
open MeasureTheory Computability OMA.S_mo_499442
open scoped ENNReal
namespace Aux
open Encodable
variable {O : Set (ℕ →. ℕ)} {A B D : Type} [Primcodable A] [Primcodable B] [Primcodable D]
def C (O : Set (ℕ →. ℕ)) (f : A → B) :=
  ∃ g, Nat.RecursiveIn O g ∧ ∀ x, g (encode x) = Part.some (encode (f x))

lemma into {f : A → B} (h : ComputableIn O f) : C O f := by
  unfold ComputableIn RecursiveIn at h
  exact ⟨_, h, fun x => by simp⟩

lemma C.out {f : A → B} (h : C O f) : ComputableIn O f := by
  obtain ⟨g,hg,e⟩ := h
  have i : ComputableIn O (@id A) := Computable.id.computableIn
  unfold ComputableIn RecursiveIn at *
  apply (hg.comp i).of_eq
  intro n
  cases h : decode (α := A) n with
  | none => simp [bind,Part.bind_none]; exact Part.bind_none _
  | some a => simp [bind,Part.bind_some]; exact (Part.bind_some _ _).trans (e a)

lemma pr {f : A → B} (h : Primrec f) : C O f := into h.to_comp.computableIn
lemma I : C O (fun a : A => a) := pr Primrec.id
lemma K (b : B) : C O (fun _ : A => b) := pr (Primrec.const b)
lemma L : C O (fun x : A × B => x.1) := pr Primrec.fst
lemma R : C O (fun x : A × B => x.2) := pr Primrec.snd
lemma C.cp {f : B → D} {g : A → B} (h : C O f) (i : C O g) :
    C O (fun a => f (g a)) := by
  obtain ⟨_,h,e⟩ := h
  obtain ⟨_,i,d⟩ := i
  exact ⟨_, h.comp i, fun a => by simp [bind,d]; exact (Part.bind_some _ _).trans (e _)⟩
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
lemma sel {b : A → Bool} {u v : A → B} (h : C O b) (i : C O u) (j : C O v) :
    C O (fun a => bif b a then u a else v a) :=
  (pr (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd))).cp (h.p (i.p j))
lemma plus {u v : A → ℕ} (i : C O u) (j : C O v) : C O (fun a => u a + v a) :=
  two Primrec.nat_add i j
lemma snoc {u : A → List B} {v : A → B} (i : C O u) (j : C O v) :
    C O (fun a => u a ++ [v a]) :=
  two Primrec.list_append i (two Primrec.list_cons j (K []))
lemma pow2 : C O (fun n : ℕ => 2^n : ℕ → ℕ) := by
  have h := (loop (O := O) (A := ℕ) (K 1)
    (two Primrec.nat_mul (R.cp R) (K 2))).cp (I.p I)
  convert h using 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ]; rw [ih]

lemma searchC {p : A × ℕ → Bool} (h : C O p) (e : ∀ a, ∃ n, p (a,n) = true) :
    ∃ f : A → ℕ, C O f ∧ ∀ a, p (a,f a) = true := by
  obtain ⟨g,hg,d⟩ := sel h (K (0:ℕ)) (K 1)
  have ex (a : A) : ∃ n ∈ Nat.rfind (fun i => (fun m => decide (m = 0)) <$>
      g (Nat.pair (encode a) i)), p (a,n) = true := by
    have eq : (fun i => (fun m => decide (m = 0)) <$> g (Nat.pair (encode a) i)) =
        (fun i => Part.some (p (a,i))) := by
      funext i
      rw [show Nat.pair (encode a) i = encode (a,i) from rfl, d]
      dsimp
      cases p (a,i) <;> rfl
    rw [eq]
    obtain ⟨m,hm⟩ := e a
    obtain ⟨n,hn,_⟩ := Nat.rfind_min' (p := fun i => p (a,i)) hm
    exact ⟨n,hn, (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm⟩
  choose f hf he using ex
  exact ⟨f,⟨_,hg.rfind,fun a => Part.eq_some_iff.mpr (hf a)⟩,he⟩

def pre (x : ℕ → A) (n : ℕ) := List.ofFn (fun i : Fin n => x i)
omit [Primcodable A] in
@[simp] lemma plen (x : ℕ → A) (n) : (pre x n).length = n := by simp [pre]
omit [Primcodable A] in
lemma ps (x : ℕ → A) (n) : pre x (n+1) = pre x n ++ [x n] := by
  unfold pre
  rw [List.ofFn_succ',List.concat_eq_append]; rfl
lemma pc {x : ℕ → A} (h : C O x) : C O (pre x) := by
  have t := (loop (O := O) (A := ℕ) (K ([] : List A))
    (snoc (R.cp R) (h.cp (L.cp R)))).cp ((K 0).p I)
  convert t using 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ps,ih]

def cyl (w : List A) : Set (ℕ → A) := {x | ∀ i : Fin w.length, x i.1 = w[i.1]}
lemma cm (x : ℕ → A) (w : List A) : x ∈ cyl w ↔ pre x w.length = w := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hj
    simpa [pre] using h ⟨i,hj⟩
  · intro h i
    have e := congrArg (fun l : List A => l[i.val]?) h
    simpa [pre,i.isLt] using e
lemma pm (x : ℕ → A) (n) : x ∈ cyl (pre x n) := (cm ..).mpr (by simp)
lemma cs (w : List A) (b : A) (x : ℕ → A) :
    x ∈ cyl (w ++ [b]) ↔ x ∈ cyl w ∧ x w.length = b := by
  simp [cm,ps]
omit [Primcodable A] in
lemma meas [MeasurableSpace A] [MeasurableSingletonClass A] (w : List A) :
    MeasurableSet (cyl w) := by
  unfold cyl
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)

lemma dir [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq A]
    {x : ℕ → A} (h : C O x) : IsComputableMeasure cyl O (Measure.dirac x) := by
  refine ⟨_, (sel (two Primrec.eq.decide ((pc h).cp ((pr Primrec.list_length).cp L)) L)
    (pow2.cp R) (K 0)).out, ?_⟩
  intro w k
  rw [Measure.dirac_apply' _ (meas w)]
  by_cases e : x ∈ cyl w
  · simp [Set.indicator_of_mem e,(cm ..).mp e]
  · simp [Set.indicator_of_notMem e,mt (cm x w).mpr e]

lemma iter {f : A → A} (h : C O f) (a : A) : C O (fun n : ℕ => f^[n] a) := by
  have t := (loop (O := O) (A := ℕ) (K a) (h.cp (R.cp R))).cp ((K 0).p I)
  convert t using 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]

lemma ant (x : ℕ → A) : Antitone (fun n => cyl (pre x n)) := by
  apply antitone_nat_of_succ_le
  intro n y hy
  rw [ps] at hy
  exact ((cs ..).mp hy).1

lemma atom (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (x : ℕ → Bool)
    (hc : IsComputableMeasure cantorCyl ∅ μ) (ha : 0 < μ {x}) : Computable x := by
  obtain ⟨q,hq,h⟩ := hc
  have hp : 0 < μ.real {x} := ENNReal.toReal_pos ha.ne' (measure_ne_top μ _)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < μ.real {x} / 3 by positivity)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  have he : (0:ℝ) < 2⁻¹ ^ k := by positivity
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (μ := μ) (fun n => (meas _).nullMeasurableSet)
      (ant x) ⟨0,measure_ne_top μ _⟩)
  have eq : (⋂ n, cyl (pre x n)) = {x} := by
    ext y
    constructor
    · intro hy
      apply funext
      intro i
      have hh := Set.mem_iInter.mp hy (i+1)
      rw [ps] at hh
      simpa using ((cs ..).mp hh).2
    · rintro rfl
      exact Set.mem_iInter.mpr (pm _)
  rw [eq] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds
    (show μ.real {x} < μ.real {x} + (2:ℝ)⁻¹ ^ k by linarith))).exists
  change μ.real (cyl (pre x m)) < _ at hm
  let bit := fun w => decide (2 ≤ q (w ++ [true],k))
  have cb : C ∅ bit := two Primrec.nat_le.decide (K 2)
    ((into hq).cp ((snoc I (K true)).p (K k)))
  have good (n : ℕ) (hn : m ≤ n) : bit (pre x n) = x n := by
    let s := cyl (pre x n ++ [true])
    have hh : |(q (pre x n ++ [true],k) : ℝ) / 2^k - μ.real s| ≤ (2:ℝ)⁻¹^k := h _ _
    rw [div_eq_mul_inv, ← inv_pow] at hh
    unfold bit
    cases ex : x n with
    | true =>
      have hs : {x} ⊆ s := Set.singleton_subset_iff.mpr ((cs ..).mpr ⟨pm x n,by simpa⟩)
      simp only [decide_eq_true_eq]
      by_contra! hlt
      have hlt' : (q (pre x n ++ [true],k) : ℝ) < 2 := by exact_mod_cast hlt
      linarith [(abs_le.mp hh).1, measureReal_mono (μ := μ) hs, mul_lt_mul_of_pos_right hlt' he]
    | false =>
      have hs : s ⊆ cyl (pre x m) \ {x} := by
        intro y hy
        obtain ⟨hy,hb⟩ := (cs ..).mp hy
        refine ⟨ant x hn hy, ?_⟩
        rintro rfl
        simp [ex] at hb
      have sm := measureReal_mono (μ := μ) hs
      rw [measureReal_sdiff (Set.singleton_subset_iff.mpr (pm x m)) (measurableSet_singleton _)] at sm
      simp only [decide_eq_false_iff_not]
      intro hle
      have hl : (2:ℝ) ≤ q (pre x n ++ [true],k) := by exact_mod_cast hle
      linarith [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right hl he.le]
  let f := fun w => w ++ [bit w]
  have cf : C ∅ f := snoc I cb
  have ef (n : ℕ) : f^[n] (pre x m) = pre x (m+n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, ps]
      simp [f,good]
  have cc := two Primrec.option_getD (two Primrec.list_getElem?
    ((iter cf (pre x m)).cp (plus I (K 1))) I) (K false)
  apply recursiveIn_empty_iff.mp
  apply C.out
  convert cc using 1
  funext n
  rw [ef]
  simp [pre,-List.ofFn_succ,show n < m + (n+1) by omega]

abbrev State := List ℕ × ℕ
def step (s : State) (b : Bool) : State :=
  bif b then (s.1,s.2+1) else (s.1 ++ [s.2],0)
def parse (w : List Bool) := w.foldl step (([],0) : State)
lemma parseC : C O parse := by
  have t : Primrec (fun a : State × Bool => step a.1 a.2) :=
    Primrec.cond Primrec.snd
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
      ((Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const []))).pair
        (Primrec.const 0))
  exact pr (Primrec.list_foldl (h := fun _ a => step a.1 a.2) Primrec.id
    (Primrec.const ([],0)) (t.comp Primrec.snd))
lemma parseS (w : List Bool) (b) : parse (w ++ [b]) = step (parse w) b := by
  simp [parse]
def region (s : State) : Set (ℕ → ℕ) := {x | x ∈ cyl s.1 ∧ s.2 ≤ x s.1.length}

lemma spec (x : ℕ → ℕ) (w : List Bool) :
    (baireToCantor x ∈ cyl w ↔ x ∈ region (parse w)) ∧
    (baireToCantor x ∈ cyl w → ∀ p, baireToCantor x (w.length+p) =
      baireToCantorAux x (parse w).1.length (x (parse w).1.length - (parse w).2) p) := by
  induction w using List.reverseRecOn with
  | nil => simp [parse,region,cyl,baireToCantor]
  | append_singleton w b ih =>
    rw [cs,parseS]
    obtain ⟨eq,h⟩ := ih
    generalize es : parse w = s at *
    rcases s with ⟨u,r⟩
    by_cases hw : baireToCantor x ∈ cyl w
    · have h0 := h hw 0
      obtain ⟨hu,hr⟩ := eq.mp hw
      change r ≤ x u.length at hr
      simp only [Nat.add_zero] at h0
      simp only [hw,true_and,h0,List.length_append,List.length_singleton]
      generalize ed : x u.length - r = d at *
      cases d <;> cases b <;>
        simp [step,region,cs,hu,baireToCantorAux] <;>
        first | omega | refine ⟨by omega, fun p => ?_⟩; rw [Nat.add_assoc,Nat.add_comm 1,h hw]; simp [baireToCantorAux] <;> congr 1 <;> omega
    · have hn := mt eq.mpr hw
      cases b <;> simp [hw,region,step,cs] <;> simp [region] at hn <;> grind

lemma sur (u : List ℕ) (r : ℕ) : ∃ w, parse w = (u,r) := by
  induction r with
  | zero =>
    induction u using List.reverseRecOn with
    | nil => exact ⟨[],rfl⟩
    | append_singleton u n ih =>
      have t (k : ℕ) : ∃ w, parse w = (u,k) := by
        induction k with
        | zero => exact ih
        | succ k h =>
          obtain ⟨w,e⟩ := h
          exact ⟨w ++ [true],by rw [parseS,e]; rfl⟩
      obtain ⟨w,e⟩ := t n
      exact ⟨w ++ [false],by rw [parseS,e]; rfl⟩
  | succ k h =>
    obtain ⟨w,e⟩ := h
    exact ⟨w ++ [true],by rw [parseS,e]; rfl⟩

lemma readback (x : ℕ → ℕ) (n) :
    (parse (pre (baireToCantor x) n)).1 =
      pre x (parse (pre (baireToCantor x) n)).1.length :=
  ((cm ..).mp (((spec x _).1.mp (pm _ n)).1)).symm
lemma reach (x : ℕ → ℕ) (i) : ∃ n, (parse (pre (baireToCantor x) n)).1.length = i := by
  obtain ⟨w,e⟩ := sur (pre x i) 0
  have hw := (spec x w).1.mpr (by rw [e]; exact ⟨pm _ _,Nat.zero_le _⟩)
  exact ⟨w.length,by rw [(cm ..).mp hw,e]; simp⟩
lemma inj : Function.Injective baireToCantor := by
  intro x y he
  funext i
  obtain ⟨n,h⟩ := reach x (i+1)
  have a := readback x n
  rw [h,he] at a
  rw [he] at h
  have b := readback y n
  rw [h] at b
  have e := a.symm.trans b
  rw [ps,ps] at e
  simpa using List.append_inj_right e (by simp)
lemma backward (x : ℕ → ℕ) (h : C O (baireToCantor x)) : C O x := by
  have t := L.cp (parseC.cp (pc h))
  obtain ⟨f,hf,e⟩ := searchC (two Primrec.eq.decide
    (((pr Primrec.list_length).cp t).cp R) (plus L (K 1)))
    (by intro i; simpa using reach x (i+1))
  have cc := two Primrec.option_getD (two Primrec.list_getElem? (t.cp hf) I) (K 0)
  convert cc using 1
  funext i
  have hi := readback x (f i)
  rw [of_decide_eq_true (e i)] at hi
  rw [hi]
  simp [pre,-List.ofFn_succ]

def advance (x : ℕ → ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  bif decide (s.2 = 0) then (s.1+1,x (s.1+1)) else (s.1,s.2-1)

lemma forward (x : ℕ → ℕ) (h : C O x) : C O (baireToCantor x) := by
  have t : C O (advance x) := sel (two Primrec.eq.decide R (K 0))
    ((plus L (K 1)).p (h.cp (plus L (K 1)))) (L.p (two Primrec.nat_sub R (K 1)))
  let b := fun s : ℕ × ℕ => decide (1 ≤ s.2)
  have e (n : ℕ) (s : ℕ × ℕ) :
      baireToCantorAux x s.1 s.2 n = b ((advance x)^[n] s) := by
    induction n generalizing s with
    | zero => rcases s with ⟨k,_|r⟩ <;> rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,← ih]
      rcases s with ⟨k,_|r⟩ <;> rfl
  convert (two Primrec.nat_le.decide (K 1) (R.cp (iter t (0,x 0)))) using 1
  funext n
  exact e n (0,x 0)

lemma ox (x : ℕ → ℕ) : C {baireOracle x} x :=
  into (RecursiveIn.oracle _ (Set.mem_singleton _))
lemma oy (y : ℕ → Bool) : C {cantorOracle y} y := by
  have h : C {cantorOracle y} (fun n => if y n then 1 else (0:ℕ)) :=
    into (RecursiveIn.oracle _ (Set.mem_singleton _))
  convert two Primrec.eq.decide h (K 1) using 1
  funext n
  cases y n <;> rfl

lemma degree (x : ℕ → ℕ) : TuringEquivalent (cantorOracle (baireToCantor x)) (baireOracle x) := by
  refine ⟨?_,(backward x (oy _)).out⟩
  have h := sel (forward x (ox x)) (K (1:ℕ)) (K 0)
  have e : (fun n => bif baireToCantor x n then 1 else (0:ℕ)) =
      (fun n => if baireToCantor x n then 1 else 0) := by
    funext n
    cases baireToCantor x n <;> rfl
  rw [e] at h
  exact h.out

def pull (p : List Bool × ℕ) : Option (List ℕ) :=
  some ((parse p.1).1 ++ [(parse p.1).2+p.2])

lemma pulls : ∃ f : List Bool × ℕ → Option (List ℕ), ComputableIn O f ∧
    ∀ w, baireToCantor ⁻¹' cantorCyl w = ⋃ k : ℕ, match f (w,k) with
    | some u => baireCyl u | none => ∅ := by
  refine ⟨pull, ((pr Primrec.option_some).cp (snoc (L.cp (parseC.cp L))
    (plus (R.cp (parseC.cp L)) R))).out, ?_⟩
  intro w
  ext x
  change baireToCantor x ∈ cyl w ↔ x ∈ ⋃ k : ℕ, cyl ((parse w).1 ++ [(parse w).2+k])
  rw [(spec ..).1,Set.mem_iUnion]
  simp only [cs,region,Set.mem_ofPred_eq]
  exact ⟨fun ⟨h,e⟩ => ⟨_,h,(Nat.add_sub_of_le e).symm⟩,by rintro ⟨k,h,e⟩; exact ⟨h,by omega⟩⟩

lemma bm : Measurable baireToCantor := by
  apply measurable_pi_iff.mpr
  intro i s _
  have eq : {x | baireToCantor x i ∈ s} =
      ⋃ w : {w : List Bool // w.length = i+1 ∧ w[i]? ∈ some '' s},
        baireToCantor ⁻¹' cantorCyl w.val := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨pre (baireToCantor x) (i+1),by simp,
        _,h,by simp [pre,-List.ofFn_succ]⟩,pm _ _⟩
    · rintro ⟨⟨w,hw,b,hb,eb⟩,hx⟩
      change some b = w[i]? at eb
      rw [← (cm (baireToCantor x) w).mp hx,hw] at eb
      simp [pre,-List.ofFn_succ] at eb
      change baireToCantor x i ∈ s
      exact eb ▸ hb
  change MeasurableSet {x | baireToCantor x i ∈ s}
  rw [eq]
  obtain ⟨f,_,e⟩ := pulls (O := ∅)
  apply MeasurableSet.iUnion
  intro w
  rw [e]
  apply MeasurableSet.iUnion
  intro k
  split
  · exact meas _
  · exact MeasurableSet.empty

def joinE (e : ℕ × ℕ → Option (List Bool)) (f : List Bool × ℕ → Option (List ℕ))
    (p : ℕ × ℕ) :=
  bif decide (e (p.1,p.2.unpair.1) = none) then none
  else f ((e (p.1,p.2.unpair.1)).getD [],p.2.unpair.2)

lemma push (F : (ℕ → ℕ) → (ℕ → Bool)) (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ))
    (hm : Measurable F)
    (hp : ∃ f : List Bool × ℕ → Option (List ℕ), ComputableIn O f ∧
    ∀ w, F ⁻¹' cantorCyl w = ⋃ k : ℕ, match f (w,k) with
    | some u => baireCyl u | none => ∅)
    (x) (hx : IsMLRandom baireCyl O μ x) : IsMLRandom cantorCyl O (Measure.map F μ) (F x) := by
  obtain ⟨f,hf,ef⟩ := hp
  rintro U ⟨e,he,rfl',hu⟩ hi
  apply hx (fun n => F ⁻¹' U n) _ (Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hi n)
  have t := (into he).cp (L.p (L.cp ((pr Primrec.unpair).cp R)))
  refine ⟨joinE e f,(sel (two Primrec.eq.decide t (K none)) (K none)
    ((into hf).cp ((two Primrec.option_getD t (K [])).p
      (R.cp ((pr Primrec.unpair).cp R))))).out,?_,?_⟩
  · intro n
    dsimp only
    rw [rfl',enumOpen,Set.preimage_iUnion]
    ext y
    simp only [enumOpen,Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      cases h : e (n,i) with
      | none => simp [h] at hi
      | some w =>
        simp only [h,ef,Set.mem_iUnion] at hi
        obtain ⟨j,hj⟩ := hi
        exact ⟨Nat.pair i j,by cases z : f (w,j) <;> simpa [joinE,h,z] using hj⟩
    · rintro ⟨k,hk⟩
      refine ⟨k.unpair.1,?_⟩
      cases h : e (n,k.unpair.1) with
      | none => simp [joinE,h] at hk
      | some w =>
        simp only [ef,Set.mem_iUnion]
        exact ⟨k.unpair.2,by cases z : f (w,k.unpair.2) <;> simpa [joinE,h,z] using hk⟩
  · intro n
    rw [← Measure.map_apply hm]
    · exact hu n
    · rw [rfl',enumOpen]
      apply MeasurableSet.iUnion
      intro k
      split
      · exact meas _
      · exact MeasurableSet.empty

lemma rand [MeasurableSpace A] (μ : Measure (ℕ → A)) (O : Set (ℕ →. ℕ)) (x)
    (ha : 0 < μ {x}) : IsMLRandom cyl O μ x := by
  rintro U ⟨_,_,_,hu⟩ hi
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2:ℝ≥0∞)⁻¹ < 1 by norm_num)
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds ha)).exists
  exact hn.not_ge ((measure_mono (Set.singleton_subset_iff.mpr (Set.mem_iInter.mp hi n))).trans (hu n))

lemma normM (μ : Measure (ℕ → ℕ)) (hs : SigmaFinite μ) (hne : μ ≠ 0) :
    ∃ ν : Measure (ℕ → ℕ), IsProbabilityMeasure ν ∧ μ ≪ ν ∧ ν ≪ μ ∧
      (∀ x, 0 < μ {x} ↔ 0 < ν {x}) := by
  obtain ⟨ρ,hr,a,b⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have hn : ρ Set.univ ≠ 0 := fun h => hne (Measure.measure_univ_eq_zero.mp (a h))
  let c := (ρ Set.univ)⁻¹
  have f : μ ≪ c • ρ :=
    a.trans (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))
  have g : c • ρ ≪ μ := b.smul_left _
  refine ⟨c • ρ,⟨?_⟩,f,g,fun x => ?_⟩
  · rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)
  · simp only [pos_iff_ne_zero]
    exact ⟨mt (fun h => f h),mt (fun h => g h)⟩

def approx (q : List ℕ × ℕ → ℕ) (u : List ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => q (u,k)
  | r+1 => approx q u k r - q (u ++ [r],k)
lemma ac {q : List ℕ × ℕ → ℕ} (h : C O q) :
    C O (fun a : (List ℕ × ℕ) × ℕ => approx q a.1.1 a.1.2 a.2) := by
  have t := loop h (two Primrec.nat_sub (R.cp R)
    (h.cp ((snoc (L.cp L) (L.cp R)).p (R.cp L))))
  convert t using 1
  funext ⟨⟨u,k⟩,r⟩
  induction r with
  | zero => rfl
  | succ r ih => simp only [approx, ih]

lemma err (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    (q : List ℕ × ℕ → ℕ) (h : ∀ w k, |(q (w,k) : ℝ) / 2^k -
      (μ (baireCyl w)).toReal| ≤ (2⁻¹:ℝ)^k) (u : List ℕ) (k r : ℕ) :
    |(approx q u k r : ℝ) - μ.real (region (u,r)) * 2^k| ≤ (2:ℝ)^r := by
  have hq (w : List ℕ) : |(q (w,k) : ℝ) - μ.real (cyl w) * 2^k| ≤ 1 := by
    have hh := h w k
    rw [div_sub' (by positivity : (2:ℝ)^k ≠ 0), mul_comm ((2:ℝ)^k), abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 2^k),div_le_iff₀ (by positivity),inv_pow,
      inv_mul_cancel₀ (by positivity)] at hh
    exact hh
  induction r with
  | zero =>
    rw [show region (u,0) = cyl u by ext; simp [region],pow_zero]
    exact hq u
  | succ r ih =>
    have sub : cyl (u ++ [r]) ⊆ region (u,r) := by
      intro x hx
      obtain ⟨a,b⟩ := (cs ..).mp hx
      exact ⟨a,b.ge⟩
    have e : region (u,r+1) = region (u,r) \ cyl (u ++ [r]) := by
      ext x
      simp only [Set.mem_sdiff,cs,region,Set.mem_ofPred_eq]
      grind
    have nn : 0 ≤ μ.real (region (u,r+1)) * 2^k :=
      mul_nonneg measureReal_nonneg (by positivity)
    rw [e,measureReal_sdiff sub (meas _)] at nn ⊢
    rw [approx,pow_succ]
    have one : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    have hh := hq (u ++ [r])
    rw [abs_le] at ih hh ⊢
    by_cases hz : q (u ++ [r],k) ≤ approx q u k r
    · rw [Nat.cast_sub hz]
      constructor <;> linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hz),Nat.cast_zero]
      have ht : (approx q u k r : ℝ) < q (u ++ [r],k) := by exact_mod_cast not_le.mp hz
      constructor <;> linarith

lemma rounding (a r k : ℕ) (v : ℝ)
    (h : |(a:ℝ) - v * 2^(k+(r+1))| ≤ 2^r) :
    |(((a+2^r) / 2^(r+1) : ℕ) : ℝ) / 2^k - v| ≤ (2⁻¹:ℝ)^k := by
  let d := (a+2^r) / 2^(r+1)
  have lo : (d:ℝ) * 2^(r+1) ≤ a + (2:ℝ)^r := by
    exact_mod_cast Nat.div_mul_le_self (a+2^r) (2^(r+1))
  have hi : (a:ℝ) + 2^r < ((d:ℝ)+1) * 2^(r+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (a+2^r) (show 0 < 2^(r+1) by positivity) |>.trans_le
      (Nat.mul_comm _ _).le
  change |(d:ℝ) / 2^k - v| ≤ _
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),
    div_le_iff₀ (by positivity),inv_pow,inv_mul_cancel₀ (by positivity),abs_le]
  rw [pow_add,abs_le] at h
  have hp : (0:ℝ) < 2^(r+1) := by positivity
  rw [pow_succ] at lo hi h hp
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith

lemma mapC (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] (O : Set (ℕ →. ℕ))
    (h : IsComputableMeasure baireCyl O μ) :
    IsComputableMeasure cantorCyl O (Measure.map baireToCantor μ) := by
  obtain ⟨q,hq,e⟩ := h
  have t : C O (fun a : List Bool × ℕ => (parse a.1).2) := R.cp (parseC.cp L)
  have f := (ac (into hq)).cp (((L.cp (parseC.cp L)).p (plus R (plus t (K 1)))).p t)
  refine ⟨_,(two Primrec.nat_div (plus f (pow2.cp t)) (pow2.cp (plus t (K 1)))).out,?_⟩
  intro w k
  rw [Measure.map_apply bm (show MeasurableSet (cantorCyl w) from meas w),
    show baireToCantor ⁻¹' cantorCyl w = region (parse w) from Set.ext fun x => (spec x w).1]
  exact rounding _ (parse w).2 k _ (err μ q e (parse w).1 _ (parse w).2)
end Aux

open Aux

theorem OMA.solution : type_of% @OMA.S_mo_499442.main := by
  refine ⟨rand,rand,atom,?_,?_,?_,push,inj,bm,degree,?_,mapC,normM⟩
  · intro x O
    exact ⟨rand _ _ _ (by simp),dir (oy x)⟩
  · intro x O
    exact ⟨rand _ _ _ (by simp),dir (ox x)⟩
  · intro μ h x
    exact measure_singleton x
  · intro μ O
    exact push _ μ O bm pulls
