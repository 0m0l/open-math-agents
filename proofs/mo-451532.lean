import OMAStatements.S_mo_451532

noncomputable section

namespace TraceModel

open OMA.S_mo_451532 OMA.S_mo_451532.Pos Filter

variable {A C Q : Type} {J : W → W}

lemma later {f g : ℕ → A} (h : f =ᶠ[atTop] g) :
    shift f =ᶠ[atTop] shift g := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨k,fun i hi => hk _ (hi.trans (Nat.le_succ i))⟩

lemma tailEq {f g : ℕ → A} (h : shift f =ᶠ[atTop] shift g) :
    f =ᶠ[atTop] g := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨k+1,fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ i => exact hk i (by omega)

variable {B : Set (Pos → Prop)}

lemma gap (hb : Model B) {x : Pos → Prop} (hx : x ∈ B) :
    BoundedBits (x ∘ L) ↔ BoundedBits (x ∘ R) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    let y := fun i => x i ∧ ¬ before i (L k)
    have hy : y ∈ B := hb.diff x hx _ (hb.initial (L k))
    have no : ∀ i, ¬ y (L i) := by
      intro i hi
      have hlt : ¬ i ≤ k := hi.2
      exact hk i (by omega) hi.1
    by_cases hn : ∃ i, y i
    · obtain ⟨p,hp,hm⟩ := (hb.ends y hy hn).1
      cases p with
      | L i => exact (no i hp).elim
      | R i =>
        refine eventually_atTop.2 ⟨i+1,fun j hj he => ?_⟩
        have hji : j ≤ i := hm (R j) ⟨he,by simp [before]⟩
        omega
      | T i => exact Eventually.of_forall fun j he => hm (R j) ⟨he,by simp [before]⟩
    · exact Eventually.of_forall fun j he => hn ⟨R j,he,by simp [before]⟩
  · intro h
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    let y := fun i => x i ∧ before i (R k)
    have hy : y ∈ B := hb.inter x hx _ (hb.initial (R k))
    by_cases hn : ∃ i, y i
    · obtain ⟨p,hp,hm⟩ := (hb.ends y hy hn).2
      cases p with
      | R i => exact (hk i hp.2 hp.1).elim
      | T i => exact False.elim hp.2
      | L i =>
        refine eventually_atTop.2 ⟨i+1,fun j hj he => ?_⟩
        have hji : j ≤ i := hm (L j) ⟨he,trivial⟩
        omega
    · exact Eventually.of_forall fun j he => hn ⟨L j,he,trivial⟩

lemma traceEq (hb : Model B) {x y : Pos → Prop} (hx : x ∈ B) (hy : y ∈ B) :
    x ∘ L =ᶠ[atTop] y ∘ L ↔ x ∘ R =ᶠ[atTop] y ∘ R := by
  have a := gap hb (hb.diff x hx y hy)
  have b := gap hb (hb.diff y hy x hx)
  simp only [BoundedBits,Function.comp_def] at *
  constructor
  · intro h
    filter_upwards [a.mp (h.mono fun i hi => by simp [hi]),
      b.mp (h.mono fun i hi => by simp [hi])] with i hi hj
    exact propext (by tauto)
  · intro h
    filter_upwards [a.mpr (h.mono fun i hi => by simp [hi]),
      b.mpr (h.mono fun i hi => by simp [hi])] with i hi hj
    exact propext (by tauto)

lemma necessary (h : Realizable) : ∃ J, Reverses J := by
  obtain ⟨B,hb,ht⟩ := h
  choose X hx he using ht
  let J : W → W := fun x => X x ∘ R
  have aux (x : W) {y : Pos → Prop} (hy : y ∈ B) (heq : ∀ i, y (L i) = x i) :
      J x =ᶠ[atTop] y ∘ R :=
    (traceEq hb (hx x) hy).mp (Eventually.of_forall fun i => (he x i).trans (heq i).symm)
  refine ⟨J,?_,?_,?_,?_,?_⟩
  · intro x y
    have e := (traceEq hb (hx x) (hx y)).symm
    rw [show X x ∘ L = x from funext (he x), show X y ∘ L = y from funext (he y)] at e
    exact e
  · simpa [Function.comp_def,before] using aux (fun _ => True) (hb.initial (R 0)) (fun _ => rfl)
  · intro x y
    exact aux _ (hb.inter _ (hx x) _ (hx y)) (fun i => by simp only [he])
  · intro x
    have h := aux (fun i => ¬ x i) (hb.diff _ (hb.initial (R 0)) _ (hx x))
      (fun i => by simp [before,he])
    simpa [Function.comp_def,before,J] using h
  · intro x
    exact later (aux (shift x) (hb.prev _ (hx x)) (fun i => he x (i+1)))

def Match (J : W → W) (x y : ℕ → A) : Prop :=
  ∀ p : A → Prop, J (p ∘ x) =ᶠ[atTop] p ∘ y

variable {x y : ℕ → A} {u v : ℕ → C}

lemma Match.map (h : Match J x y) (f : A → C) :
    Match J (f ∘ x) (f ∘ y) := fun p => h (p ∘ f)

lemma Match.const (hj : Reverses J) (a : A) :
    Match J (fun _ => a) (fun _ => a) := by
  intro p
  by_cases ha : p a
  · simpa [Function.comp_def,ha] using hj.top
  · have hh := hj.neg (fun _ => True)
    filter_upwards [hh,hj.top] with n hn ht
    simpa [Function.comp_def,ha,ht] using hn

lemma Match.pair [Finite A] (hj : Reverses J) (h : Match J x y) (g : Match J u v) :
    Match J (fun n => (x n,u n)) (fun n => (y n,v n)) := by
  intro p
  have one (a : A) : ∀ᶠ n in atTop, y n = a →
      J (fun i => p (x i,u i)) n = p (y n,v n) := by
    let s := fun i => x i = a
    let t := fun i => p (x i,u i)
    let w := fun i => p (a,u i)
    have he : (fun i => s i ∧ t i) = (fun i => s i ∧ w i) := by
      funext i
      by_cases hi : x i = a <;> simp [s,t,w,hi]
    have hm := hj.meet s t
    rw [he] at hm
    filter_upwards [hm,hj.meet s w,h (fun z => z = a),g (fun z => p (a,z))]
      with n h1 h2 h3 h4 hn
    have hs : J s n := h3.mpr hn
    have hw : J w n = p (a,v n) := h4
    have htw := h1.symm.trans h2
    simpa [hs,hw,hn,t] using htw
  filter_upwards [eventually_all.mpr one] with n hn
  exact hn (y n) rfl

lemma Match.right [Finite A] (h : Match J x y) {z : ℕ → A} (g : Match J x z) :
    y =ᶠ[atTop] z := by
  filter_upwards [eventually_all.mpr (fun a : A => (h (a = ·)).symm.trans (g (a = ·)))]
    with n hn
  exact (hn (y n)).mp rfl

lemma Match.left [Finite A] (hj : Reverses J) (h : Match J x y)
    {z : ℕ → A} (g : Match J z y) : x =ᶠ[atTop] z := by
  have hp (a : A) := (hj.faithful _ _).mp ((h (a = ·)).trans (g (a = ·)).symm)
  filter_upwards [eventually_all.mpr hp] with n hn
  exact (hn (x n)).mp rfl

lemma Match.congr (hj : Reverses J) (h : Match J x y) {x1 y1 : ℕ → A}
    (a : x =ᶠ[atTop] x1) (b : y =ᶠ[atTop] y1) : Match J x1 y1 := by
  intro p
  exact ((hj.faithful _ _).mpr (a.symm.fun_comp p)).trans ((h p).trans (b.fun_comp p))

lemma Match.prop (hj : Reverses J) {a b : W} (h : J a =ᶠ[atTop] b) : Match J a b := by
  intro p
  have he : (p = fun _ => True) ∨ (p = fun _ => False) ∨ (p = id) ∨ (p = Not) := by
    by_cases ht : p True <;> by_cases hf : p False
    · left; funext t; by_cases h : t <;> simp [h,ht,hf]
    · right; right; left; funext t; by_cases h : t <;> simp [h,ht,hf]
    · right; right; right; funext t; by_cases h : t <;> simp [h,ht,hf]
    · right; left; funext t; by_cases h : t <;> simp [h,ht,hf]
  rcases he with rfl|rfl|rfl|rfl
  · exact hj.top
  · exact Match.const hj False id
  · exact h
  · exact (hj.neg a).trans (h.fun_comp Not)

lemma liftRight [Finite A] (hj : Reverses J) (x : ℕ → A) :
    ∃ y, Match J x y := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have aux (s : Finset A) :
      ∃ y, Match J (fun n => if x n ∈ s then x n else x 0) y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => x 0, by simpa using Match.const hj (x 0)⟩
    | @insert a s _ ih =>
      obtain ⟨y,hy⟩ := ih
      let z := fun n => x n = a
      have hm := ((Match.prop hj (a := z) EventuallyEq.rfl).pair hj hy).map
        (fun p => if p.1 then a else p.2)
      refine ⟨fun n => if J z n then a else y n, ?_⟩
      convert hm using 1 <;> try rfl
      funext i
      by_cases h : x i = a <;> simp [z,h]
  simpa using aux Finset.univ

lemma liftLeft [Finite A] (hj : Reverses J) (ho : Onto J) (y : ℕ → A) :
    ∃ x, Match J x y := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have aux (s : Finset A) :
      ∃ x, Match J x (fun n => if y n ∈ s then y n else y 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => y 0, by simpa using Match.const hj (y 0)⟩
    | @insert a s _ ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨z,hz⟩ := ho (fun n => y n = a)
      have hm := ((Match.prop hj hz).pair hj hx).map
        (fun p => if p.1 then a else p.2)
      refine ⟨fun n => if z n then a else x n, ?_⟩
      convert hm using 1 <;> try rfl
      funext i
      by_cases h : y i = a <;> simp [h]
  simpa using aux Finset.univ

lemma Match.next (hj : Reverses J) (h : Match J x (shift y)) :
    Match J (shift x) y := by
  intro p
  apply tailEq
  exact (hj.rev _).trans (h p)

lemma Match.undo (hj : Reverses J) (h : Match J (shift x) y) :
    Match J x (shift y) := by
  intro p
  exact (hj.rev _).symm.trans (later (h p))

def Fit (J : W → W) (x : Pos → A) := Match J (x ∘ L) (x ∘ R)

def family (J : W → W) : Set (Pos → Prop) :=
  {x | Fit J x ∧ BoundedBits (x ∘ T)}

def weave (f g h : ℕ → A) : Pos → A
  | L i => f i
  | R i => g i
  | T i => h i

lemma extremes {a : W} (ha : ∃ n, a n) (hb : BoundedBits a) :
    ∃ n, a n ∧ ∀ m, a m → m ≤ n := by
  classical
  obtain ⟨k,hk⟩ := eventually_atTop.1 hb
  let s := (Finset.range k).filter a
  have he (n : ℕ) (hn : a n) : n ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge (fun e => hk n e hn)),hn⟩
  obtain ⟨m,hm⟩ := ha
  have hs : s.Nonempty := ⟨m,he m hm⟩
  exact ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,
    fun j hj => Finset.le_max' _ _ (he j hj)⟩

lemma fitGap (hj : Reverses J) {p : Pos → Prop} (hp : Fit J p) :
    BoundedBits (p ∘ L) ↔ BoundedBits (p ∘ R) := by
  have h0 := Match.const hj False
  constructor
  · intro h
    have e : p ∘ L =ᶠ[atTop] fun _ => False := h.mono fun _ hi => eq_false hi
    have a := (Match.congr hj hp e EventuallyEq.rfl).right h0
    exact a.mono fun _ hi he => hi.mp he
  · intro h
    have e : p ∘ R =ᶠ[atTop] fun _ => False := h.mono fun _ hi => eq_false hi
    have a := (Match.congr hj hp EventuallyEq.rfl e).left hj h0
    exact a.mono fun _ hi he => hi.mp he

lemma hasEnds (hj : Reverses J) (p : Pos → Prop) (hp : p ∈ family J) (hn : ∃ i, p i) :
    (∃ i, p i ∧ ∀ j, p j → before i j) ∧ (∃ i, p i ∧ ∀ j, p j → before j i) := by
  classical
  have he := fitGap hj hp.1
  constructor
  · by_cases hl : ∃ i, p (L i)
    · refine ⟨L (Nat.find hl), Nat.find_spec hl, ?_⟩
      rintro (j|j|j) hj1
      · exact Nat.find_min' hl hj1
      · trivial
      · trivial
    by_cases hr : ∃ i, p (R i)
    · obtain ⟨n,h1,h2⟩ := extremes (a := p ∘ R) hr
        (he.mp (Eventually.of_forall fun i hi => hl ⟨i,hi⟩))
      refine ⟨R n,h1,?_⟩
      rintro (j|j|j) h
      · exact (hl ⟨j,h⟩).elim
      · exact h2 j h
      · trivial
    have ht : ∃ i, p (T i) := by
      obtain ⟨i,h⟩ := hn
      cases i with
      | L j => exact (hl ⟨j,h⟩).elim
      | R j => exact (hr ⟨j,h⟩).elim
      | T j => exact ⟨j,h⟩
    refine ⟨T (Nat.find ht),Nat.find_spec ht,?_⟩
    rintro (j|j|j) h
    · exact (hl ⟨j,h⟩).elim
    · exact (hr ⟨j,h⟩).elim
    · exact Nat.find_min' ht h
  · by_cases ht : ∃ i, p (T i)
    · obtain ⟨n,h1,h2⟩ := extremes (a := p ∘ T) ht hp.2
      refine ⟨T n,h1,?_⟩
      rintro (j|j|j) h
      · trivial
      · trivial
      · exact h2 j h
    by_cases hr : ∃ i, p (R i)
    · refine ⟨R (Nat.find hr),Nat.find_spec hr,?_⟩
      rintro (j|j|j) h
      · trivial
      · exact Nat.find_min' hr h
      · exact (ht ⟨j,h⟩).elim
    have hl : ∃ i, p (L i) := by
      obtain ⟨i,h⟩ := hn
      cases i with
      | L j => exact ⟨j,h⟩
      | R j => exact (hr ⟨j,h⟩).elim
      | T j => exact (ht ⟨j,h⟩).elim
    obtain ⟨n,h1,h2⟩ := extremes (a := p ∘ L) hl
      (he.mpr (Eventually.of_forall fun i hi => hr ⟨i,hi⟩))
    refine ⟨L n,h1,?_⟩
    rintro (j|j|j) h
    · exact h2 j h
    · exact (hr ⟨j,h⟩).elim
    · exact (ht ⟨j,h⟩).elim

def run (s : Q) (d : Q → A → Q) (x : ℕ → A) : ℕ → Q
  | 0 => s
  | n+1 => d (run s d x n) (x n)

def Path (J : W → W) (s : Q) (d : Q → A → Q) (x : Pos → A) (b : ℕ → Q) :=
  Match J (run s d (x ∘ L)) (shift b) ∧ ∀ n, b n = d (b (n+1)) (x (R n))

lemma repair (d : ℕ → Q → Q) (b : ℕ → Q) (n : ℕ)
    (h : ∀ i ≥ n, b i = d i (b (i+1))) :
    ∃ c : ℕ → Q, b =ᶠ[atTop] c ∧ ∀ i, c i = d i (c (i+1)) := by
  induction n generalizing b with
  | zero => exact ⟨b,EventuallyEq.rfl,fun i => h i (Nat.zero_le _)⟩
  | succ n ih =>
    let f := fun i => if i = n then d n (b (n+1)) else b i
    have e : ∀ i ≥ n, f i = d i (f (i+1)) := by
      intro i hi
      by_cases he : i = n
      · subst i; simp [f]
      · simp [f,he,show i+1 ≠ n by omega,h i (by omega)]
    obtain ⟨c,hc,g⟩ := ih f e
    refine ⟨c,EventuallyEq.trans ?_ hc,g⟩
    filter_upwards [eventually_gt_atTop n] with i hi
    simp [f,hi.ne']

lemma pathExists [Finite Q] (hj : Reverses J) (s : Q) (d : Q → A → Q)
    {x : Pos → A} (hx : Fit J x) : ∃ b, Path J s d x b := by
  obtain ⟨b,hb⟩ := liftRight hj (shift (run s d (x ∘ L)))
  have hb1 := hb.undo hj
  have he := hb.right ((hb1.pair hj hx).map (fun p => d p.1 p.2))
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  obtain ⟨c,hc,h⟩ := repair (fun i z => d z (x (R i))) b n hn
  exact ⟨c,hb1.congr hj EventuallyEq.rfl (later hc),h⟩

lemma pathUnique [Finite Q] {s : Q} {d : Q → A → Q}
    {x : Pos → A} {b c : ℕ → Q} (hb : Path J s d x b) (hc : Path J s d x c) :
    b = c := by
  have he := tailEq (hb.1.right hc.1)
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  funext i
  by_cases hi : n ≤ i
  · exact hn i hi
  · have aux : ∀ k j : ℕ, n ≤ j+k → b j = c j := by
      intro k
      induction k with
      | zero => exact hn
      | succ k ih =>
        intro j hj
        exact (hb.2 j).trans ((congrArg (fun w => d w (x (R j)))
          (ih (j+1) (by omega))).trans (hc.2 j).symm)
    exact aux n i (by omega)

lemma pass {a b : W} (hj : Reverses J) (h : Match J a b) :
    (∀ᶠ n in atTop, a n) ↔ ∀ᶠ n in atTop, b n := by
  have ht := Match.const hj True
  constructor
  · intro ha
    have e : a =ᶠ[atTop] fun _ => True := ha.mono fun _ hi => eq_true hi
    exact ((h.congr hj e EventuallyEq.rfl).right ht).mono fun _ he => he.mpr trivial
  · intro hb
    have e : b =ᶠ[atTop] fun _ => True := hb.mono fun _ hi => eq_true hi
    exact ((h.congr hj EventuallyEq.rfl e).left hj ht).mono fun _ he => he.mpr trivial

def zip {I : Type} (x : I → A) (z : I → Prop) : I → A × Prop := fun i => (x i,z i)

def rest (x : ℕ → A) (n : ℕ) : ℕ → A := fun i => x (n+i)

def Reads (J : W → W) (f : Sentence A) (s : Q)
    (d : Q → A → Q) (t : Q → (ℕ → A) → Prop) : Prop :=
  (∀ (x : ℕ → A) n, Holds {p | BoundedBits p} Nat.succ f x ↔
    t (run s d x n) (rest x n)) ∧
  ∀ (x : Pos → A), Fit J x → ∀ b, Path J s d x b →
    (Holds (family J) step f x ↔ t (b 0) (x ∘ T))

def Regular (J : W → W) (f : Sentence A) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (s : Q) (d : Q → A → Q) (t : Q → (ℕ → A) → Prop),
    Reads J f s d t

lemma runCongr {x y : ℕ → A} (s : Q) (d : Q → A → Q) {n : ℕ}
    (h : ∀ i < n, x i = y i) : run s d x n = run s d y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

def imageStep (d : Q → (A × Prop) → Q) (S : Set Q) (a : A) : Set Q :=
  {u | ∃ v ∈ S, ∃ bit, d v (a,bit) = u}

lemma reach (s : Q) (d : Q → (A × Prop) → Q) (x : ℕ → A) (n : ℕ) (u : Q) :
    u ∈ run {s} (imageStep d) x n ↔ ∃ z : W, run s d (zip x z) n = u := by
  induction n generalizing u with
  | zero => simp [run,eq_comm]
  | succ n ih =>
    rw [run]
    constructor
    · rintro ⟨v,hv,bit,rfl⟩
      obtain ⟨z,rfl⟩ := (ih v).mp hv
      let w := fun i => if i < n then z i else bit
      have hw : run s d (zip x w) n = run s d (zip x z) n := by
        apply runCongr
        intro i hi
        simp [zip,w,hi]
      exact ⟨w, by rw [run,hw]; simp [zip,w]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,(ih _).mpr ⟨z,rfl⟩,z n,rfl⟩

lemma tailReach (s : Q) (d : Q → (A × Prop) → Q) (x : ℕ → A) (n : ℕ)
    (t : Q → (ℕ → A × Prop) → Prop) :
    (∃ z : W, BoundedBits z ∧ t (run s d (zip x z) n) (rest (zip x z) n)) ↔
      ∃ u ∈ run {s} (imageStep d) x n, ∃ v : W, BoundedBits v ∧ t u (zip (rest x n) v) := by
  constructor
  · rintro ⟨z,hz,ht⟩
    refine ⟨_,(reach s d x n _).mpr ⟨z,rfl⟩,rest z n,?_,ht⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 hz
    exact eventually_atTop.2 ⟨k,fun i hi => hk _ (hi.trans (Nat.le_add_left _ _))⟩
  · rintro ⟨u,hu,v,hv,ht⟩
    obtain ⟨z,rfl⟩ := (reach s d x n u).mp hu
    let w := fun i => if i < n then z i else v (i-n)
    refine ⟨w,?_,?_⟩
    · obtain ⟨k,hk⟩ := eventually_atTop.1 hv
      refine eventually_atTop.2 ⟨n+k,fun i hi => ?_⟩
      simp only [w,if_neg (by omega : ¬ i < n)]
      exact hk _ (by omega)
    · have he : run s d (zip x w) n = run s d (zip x z) n :=
        runCongr _ _ fun i hi => by simp [zip,w,hi]
      have ht1 : rest (zip x w) n = zip (rest x n) v := by
        funext i
        simp [rest,zip,w]
      rwa [he,ht1]

lemma backward {d : Q → (A × Prop) → Q} {a : ℕ → A} {U : ℕ → Set Q} {u : Q}
    (hu : u ∈ U 0) (he : ∀ i, U i = imageStep d (U (i+1)) (a i)) :
    ∃ (b : ℕ → Q) (v : W), b 0 = u ∧ (∀ i, b i ∈ U i) ∧
      ∀ i, b i = d (b (i+1)) (a i,v i) := by
  have aux (i : ℕ) (p : U i) : ∃ q : U (i+1), ∃ bit, d q.val (a i,bit) = p.val := by
    have hp := (Set.ext_iff.mp (he i) p.val).mp p.property
    obtain ⟨q,hq,hb⟩ := hp
    exact ⟨⟨q,hq⟩,hb⟩
  choose prev bit hbit using aux
  let f : (n : ℕ) → U n := Nat.rec (motive := fun i => U i) ⟨u,hu⟩ prev
  exact ⟨fun i => (f i).val,fun i => bit i (f i),rfl,
    fun i => (f i).property,fun i => (hbit i (f i)).symm⟩

lemma splice (s : Q) (d : Q → (A × Prop) → Q) (x : ℕ → A)
    (a : ℕ → Q) (w : W)
    (h1 : ∀ᶠ n in atTop, a n ∈ run {s} (imageStep d) x n)
    (h2 : ∀ᶠ n in atTop, a (n+1) = d (a n) (x n,w n)) :
    ∃ z, w =ᶠ[atTop] z ∧ a =ᶠ[atTop] run s d (zip x z) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (h1.and h2)
  obtain ⟨p,hp⟩ := (reach s d x k _).mp (hk k le_rfl).1
  let z := fun i => if i < k then p i else w i
  refine ⟨z,eventually_atTop.2 ⟨k,fun i hi => by simp [z,hi.not_gt]⟩,
    eventually_atTop.2 ⟨k,?_⟩⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base =>
    exact hp.symm.trans (runCongr _ _ fun j hj => by simp [zip,z,hj])
  | succ i hi ih =>
    rw [(hk i hi).2,run,ih]
    simp [zip,z,hi.not_gt]

lemma nonstandardReach [Finite Q] [Finite A] (hj : Reverses J) (ho : Onto J)
    {s : Q} {d : Q → (A × Prop) → Q} {x : Pos → A} (hx : Fit J x)
    {U : ℕ → Set Q} (hU : Path J {s} (imageStep d) x U) (u : Q) (hu : u ∈ U 0)
    (tail : W) (ht : BoundedBits tail) :
    ∃ z ∈ family J, z ∘ T = tail ∧ ∃ b, Path J s d (zip x z) b ∧ b 0 = u := by
  obtain ⟨b,v,hb,hmem,hstep⟩ := backward (a := x ∘ R) (d := d) hu hU.2
  obtain ⟨w,hw⟩ := liftLeft hj ho v
  obtain ⟨a,ha⟩ := liftLeft hj ho (shift b)
  have h1 := (ha.pair hj hU.1).map (fun p => p.1 ∈ p.2)
  have hm := (pass hj h1).mpr (Eventually.of_forall fun i => hmem (i+1))
  have hz : Match J (zip (x ∘ L) w) (zip (x ∘ R) v) := Match.pair hj hx hw
  have h3 := (ha.pair hj hz).map (fun p => d p.1 p.2)
  have h4 : Match J (fun n => d (a n) (x (L n),w n)) b :=
    h3.congr hj EventuallyEq.rfl (Eventually.of_forall fun n => (hstep n).symm)
  have he := (ha.next hj).left hj h4
  obtain ⟨z,hz1,hz2⟩ := splice s d (x ∘ L) a w hm he
  exact ⟨weave z v tail,⟨hw.congr hj hz1 EventuallyEq.rfl,ht⟩,rfl,
    b,⟨ha.congr hj hz2 EventuallyEq.rfl,hstep⟩,hb⟩

lemma descend {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n)
    (he : ∀ i, p (i+1) → p i) : p 0 := by
  obtain ⟨k,hk⟩ := hp.exists
  induction k with
  | zero => exact hk
  | succ k ih => exact ih (he k hk)

lemma downward [Finite Q] (hj : Reverses J)
    {s : Q} {d : Q → (A × Prop) → Q} {x : Pos → A}
    {U : ℕ → Set Q} (hU : Path J {s} (imageStep d) x U)
    {z : Pos → Prop} {b : ℕ → Q} (hb : Path J s d (zip x z) b) :
    b 0 ∈ U 0 := by
  have hm := (hb.1.pair hj hU.1).map (fun p => p.1 ∈ p.2)
  have he := (pass hj hm).mp (Eventually.of_forall fun n =>
    (reach s d (x ∘ L) n _).mpr ⟨z ∘ L,rfl⟩)
  have hstep (i : ℕ) (h : b (i+1) ∈ U (i+1)) : b i ∈ U i := by
    rw [hU.2 i]
    exact ⟨_,h,z (R i),(hb.2 i).symm⟩
  exact descend (p := fun i => b i ∈ U i) (he.mono hstep) hstep

lemma existsRegular [Finite A] (hj : Reverses J) (ho : Onto J)
    {f : Sentence (A × Prop)} (hf : Regular J f) : Regular J (.ex f) := by
  obtain ⟨Q,hQ,s,d,t,ha,hb⟩ := hf
  let _ := hQ
  refine ⟨Set Q,inferInstance,{s},imageStep d,
    fun S y => ∃ q ∈ S, ∃ v : W, BoundedBits v ∧ t q (zip y v),?_,?_⟩
  · intro x n
    rw [Holds]
    refine Iff.trans ?_ (tailReach s d x n t)
    exact exists_congr fun z => and_congr_right fun _ => ha (zip x z) n
  · intro x hx U hU
    rw [Holds]
    constructor
    · rintro ⟨z,hz,hf⟩
      have hw : Fit J (zip x z) := Match.pair hj hx hz.1
      obtain ⟨b,hpath⟩ := pathExists hj s d hw
      exact ⟨b 0,downward hj hU hpath,z ∘ T,hz.2,
        (hb _ hw b hpath).mp hf⟩
    · rintro ⟨u,hu,v,hv,ht⟩
      obtain ⟨z,hz,hzt,b,hpath,h0⟩ := nonstandardReach hj ho hx hU u hu v hv
      have hw : Fit J (zip x z) := Match.pair hj hx hz.1
      refine ⟨z,hz,(hb _ hw b hpath).mpr ?_⟩
      rw [h0,show zip x z ∘ T = zip (x ∘ T) v by rw [← hzt]; rfl]
      exact ht

def localStep (p : A → A → Prop) (q : Option A × Prop) (a : A) : Option A × Prop :=
  (some a, q.2 ∧ ∀ u, q.1 = some u → p u a)

def localTail (p : A → A → Prop) (q : Option A × Prop) (x : ℕ → A) : Prop :=
  q.2 ∧ (∀ u, q.1 = some u → p u (x 0)) ∧ ∀ i, p (x i) (x (i+1))

lemma localRun (p : A → A → Prop) (x : ℕ → A) (n : ℕ) :
    run (none,True) (localStep p) x (n+1) =
      (some (x n), ∀ i < n, p (x i) (x (i+1))) := by
  induction n with
  | zero => simp [run,localStep]
  | succ n ih =>
    rw [run,ih]
    simp only [localStep,Option.some.injEq,Prod.mk.injEq,true_and,forall_eq']
    exact propext (Nat.forall_lt_succ_right.symm)

lemma localNat (p : A → A → Prop) (x : ℕ → A) (n : ℕ) :
    (∀ i, p (x i) (x (i+1))) ↔
    localTail p (run (none,True) (localStep p) x n) (rest x n) := by
  cases n with
  | zero => simp [run,localTail,rest]
  | succ n =>
    rw [localRun]
    simp only [localTail,rest,Option.some.injEq,forall_eq',Nat.add_zero,← Nat.add_assoc]
    constructor
    · exact fun h => ⟨fun i _ => h i,h n,fun i => h _⟩
    · rintro ⟨ha,hb,hc⟩ i
      rcases lt_trichotomy i n with hi|rfl|hi
      · exact ha i hi
      · exact hb
      · simpa [Nat.add_sub_of_le (show n+1 ≤ i from hi)] using hc (i-(n+1))

lemma localCross (hj : Reverses J) (p : A → A → Prop)
    (x : Pos → A) (b : ℕ → Option A × Prop)
    (hb : Path J (none,True) (localStep p) x b) :
    (∀ i, p (x i) (x (step i))) ↔ localTail p (b 0) (x ∘ T) := by
  have ha (n : ℕ) : (b n).1 = some (x (R n)) := by rw [hb.2]; rfl
  have he (n : ℕ) : (b n).2 ↔ (b (n+1)).2 ∧ p (x (R (n+1))) (x (R n)) := by
    conv => lhs; rw [hb.2 n]
    simp [localStep,ha]
  have hm := pass hj ((hb.1.next hj).map Prod.snd)
  have heq : (∀ᶠ n in atTop, ∀ i < n, p (x (L i)) (x (L (i+1)))) ↔
      ∀ᶠ n in atTop, (b n).2 := by
    simpa only [Function.comp_def,shift,localRun] using hm
  simp only [localTail,ha,Function.comp_def,Option.some.injEq,forall_eq']
  constructor
  · intro h
    have hu := heq.mp (Eventually.of_forall fun _ i _ => h (L i))
    have h0 := descend (p := fun i => (b i).2) hu
      (fun i hi => (he i).mpr ⟨hi,h (R (i+1))⟩)
    exact ⟨h0,h (R 0),fun i => h (T i)⟩
  · rintro ⟨h0,hr,ht⟩
    have hu : ∀ i, (b i).2 := by
      intro i
      induction i with
      | zero => exact h0
      | succ i ih => exact ((he i).mp ih).1
    rintro (i|(_|i)|i)
    · obtain ⟨j,hj1,hj2⟩ := ((eventually_gt_atTop i).and
        (heq.mpr (Eventually.of_forall hu))).exists
      exact hj2 i hj1
    · exact hr
    · exact ((he i).mp (hu i)).2
    · exact ht i

def both (d : Q → A → Q) (e : C → A → C) (q : Q × C) (a : A) :=
  (d q.1 a,e q.2 a)

lemma runBoth (s : Q) (d : Q → A → Q) (i : C) (e : C → A → C) (x : ℕ → A) :
    run (s,i) (both d e) x = fun n => (run s d x n,run i e x n) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

lemma regular (hj : Reverses J) (ho : Onto J) (f : Sentence A) :
    Finite A → Regular J f := by
  induction f with
  | localTest p =>
    intro hA
    let _ := hA
    refine ⟨_,inferInstance,(none,True),localStep p,localTail p,?_,?_⟩
    · intro x n
      rw [Holds]
      exact localNat p x n
    · intro x _ b hb
      rw [Holds]
      exact localCross hj p x b hb
  | neg f ih =>
    intro hA
    obtain ⟨Q,hQ,s,d,t,ha,hb⟩ := ih hA
    refine ⟨Q,hQ,s,d,fun q x => ¬ t q x,?_,?_⟩
    · intro x n
      rw [Holds]
      exact not_congr (ha x n)
    · intro x hx b h
      rw [Holds]
      exact not_congr (hb x hx b h)
  | ex f ih =>
    intro hA
    let _ := hA
    exact existsRegular hj ho (ih inferInstance)
  | conj f g ih ig =>
    intro hA
    obtain ⟨Q,hQ,s,d,t,ha,hb⟩ := ih hA
    obtain ⟨C,hC,i,e,u,hc,hd⟩ := ig hA
    let _ := hQ
    let _ := hC
    refine ⟨Q × C,inferInstance,(s,i),both d e,fun q x => t q.1 x ∧ u q.2 x,?_,?_⟩
    · intro x n
      rw [Holds,runBoth]
      exact and_congr (ha x n) (hc x n)
    · intro x hx b hp
      have hm := hp.1
      rw [runBoth] at hm
      have h1 : Path J s d x (Prod.fst ∘ b) :=
        ⟨hm.map Prod.fst, fun n => congrArg Prod.fst (hp.2 n)⟩
      have h2 : Path J i e x (Prod.snd ∘ b) :=
        ⟨hm.map Prod.snd, fun n => congrArg Prod.snd (hp.2 n)⟩
      rw [Holds]
      exact and_congr (hb _ hx _ h1) (hd _ hx _ h2)

lemma agrees (hj : Reverses J) (ho : Onto J) (f : Sentence Unit) :
    Holds (family J) step f (fun _ => ()) ↔
      Holds {p | BoundedBits p} Nat.succ f (fun _ => ()) := by
  obtain ⟨Q,hQ,s,d,t,ha,hb⟩ := regular hj ho f inferInstance
  let _ := hQ
  let x : Pos → Unit := fun _ => ()
  have hx : Fit J x := Match.const hj ()
  obtain ⟨b,hpath⟩ := pathExists hj s d hx
  obtain ⟨k,hk⟩ : ∃ k, run s d (x ∘ L) k = b 0 := by
    have aux (i : ℕ) (j : ℕ) : run s d (x ∘ L) i = b j →
        ∃ k, run s d (x ∘ L) k = b 0 := by
      intro he
      induction j generalizing i with
      | zero => exact ⟨i,he⟩
      | succ j ih =>
        apply ih (i+1)
        rw [run,he,hpath.2 j]
    have hc : ∀ᶠ i in atTop, ∃ k, run s d (x ∘ L) k = b i := by
      exact (pass hj ((hpath.1.next hj).map (fun q => ∃ k, run s d (x ∘ L) k = q))).mp
        (Eventually.of_forall fun i => ⟨i+1,rfl⟩)
    obtain ⟨i,k,he⟩ := hc.exists
    exact aux k i he
  have ht : t (b 0) (x ∘ T) ↔ t (run s d (x ∘ L) k) (rest (x ∘ L) k) := by
    rw [hk]
    rfl
  exact (hb x hx b hpath).trans (ht.trans (ha _ k).symm)

lemma tails (hj : Reverses J) (p : Pos → Prop) (a : Prop)
    (h : ∀ᶠ n in atTop, (p (L n) ↔ a) ∧ (p (R n) ↔ a) ∧ ¬ p (T n)) :
    p ∈ family J :=
  ⟨(Match.const hj a).congr hj (h.mono fun _ e => propext e.1.symm)
    (h.mono fun _ e => propext e.2.1.symm),h.mono fun _ e => e.2.2⟩

lemma sufficient (hj : Reverses J) (ho : Onto J) : Realizable := by
  refine ⟨family J,⟨?_,?_,?_,?_,?_,hasEnds hj,agrees hj ho⟩,?_⟩
  · rintro (k|k|k) <;> apply tails hj _ False <;>
      filter_upwards [eventually_gt_atTop k] with n hn <;> simp [hn.ne']
  · rintro (k|k|k)
    · apply tails hj _ False
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [before,hn.not_ge]
    · apply tails hj _ True
      filter_upwards [eventually_ge_atTop k] with n hn
      simp [before,hn]
    · apply tails hj _ True
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [before,hn.not_ge]
  · intro p hp q hq
    exact ⟨(Match.pair hj hp.1 hq.1).map (fun r => r.1 ∧ r.2),
      hp.2.mono fun _ h e => h e.1⟩
  · intro p hp q hq
    exact ⟨(Match.pair hj hp.1 hq.1).map (fun r => r.1 ∧ ¬ r.2),
      hp.2.mono fun _ h e => h e.1⟩
  · intro p hp
    have hm : Match J (p ∘ L) (shift ((p ∘ step) ∘ R)) := hp.1
    refine ⟨hm.next hj,?_⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 hp.2
    exact eventually_atTop.2 ⟨k,fun i hi => hk (i+1) (by omega)⟩
  · intro a
    refine ⟨weave a (J a) (fun _ => False),?_,fun i => rfl⟩
    exact ⟨Match.prop hj EventuallyEq.rfl,Eventually.of_forall fun _ h => h⟩

end TraceModel

open TraceModel

theorem OMA.solution : type_of% @OMA.S_mo_451532.main := by
  exact ⟨fun ⟨_,hj,ho⟩ => sufficient hj ho,necessary⟩
