import OMAStatements.S_mo_359681

/-!
# Two jumps below Kleene's O
Source: https://mathoverflow.net/questions/359681/constructing-turing-degrees-near-mathcalo
Credit: @Cameron-Lyons

A forcing by finite lists of marks yields an exact pair A, B for HYP
with A'' ≡ B'' ≡ (A ⊕ B)'' ≡ O. Thus both reals are strictly below O,
and each third jump has degree O'. Here control of the jump means
that an O-computable construction decides the entire jump along its
chain. Individual third-level sentences can of course be decided.

Use the universal bar predicate W. Its complement says a c.e. open
set misses some real in Baire space. This is the usual complete Π¹₁
degree: the complement of the paths through a recursive tree is
effectively open, uniformly, and the bounded tests in alive below
give the reverse transformation. Thus a Boolean real has a Π¹₁ bit
graph exactly when both bit classes are Π¹₁, equivalently when it
is Δ¹₁. We use this as the definition of hyperarithmetic. The proof
derives both the closure properties of W and a single-valued Π¹₁
listing covering all these reals, by simulations of trees. A tie
can leave both outputs undefined.

A condition pins finitely many individual bits and can also require
entire row tails. On data rows those tails must follow an index in
the listing. On a coding row n a tail of zeros is authorized only
when W n. All requirements on any cell must have a common permitted
value. Checking this uses only positive occurrences of W. Even a
clash with a finite observation has positive evidence: two different
observations of the same cell, or a mark fixing the opposite bit.

The universal double jump test is failure of totality of a c.e.
open machine, whose computations are witnessed by finite oracle
transcripts. This is the standard Σ⁰₂ normal form since each halting
calculation has finite use and one can search through transcripts.
At a designated stage ask whether an extension seals some input
against every halting transcript. This whole question reduces to W.
If yes, take such an extension. Otherwise, for each input, halting
is dense below the present condition. Recurrent tasks then realize
it. Thus the answer is correct in every realization of the chain.
By coding W back through finiteness on each side we obtain the two
lower bounds. Searching a signed finite diagram of these finiteness
facts is a third-level question. Its diagonal version rules out even
a W-c.e. test of its complement.

Finally every data index representing a total real can be written
on a fresh row. At each pair of functionals try to produce two
disagreeing outputs on a common input. If this is impossible but
both later compute the same real, its graph is exactly the positive
test for a possible left output at that stage. This uses independent
amalgamation of the sides and supplies exactness.

For comparison with pointed-tree constructions see Jockusch and
Simpson, A degree theoretic definition of the ramified analytical
hierarchy, and Calvert, Franklin and Turetsky, Structural Highness
Notions, Proposition 2.13. Neither theorem is a hypothesis here.
-/

namespace OMA.S_mo_359681

open Function Set Encodable Primrec Nat.Partrec
open scoped Classical Computability

noncomputable section

/-! ## Positive tests and the two intermediate goals -/

inductive Positive : {α : Type} → [Primcodable α] → (α → Prop) → Prop
  | ground : Positive W
  | yes : Positive (fun x : ℕ × ℕ => stops x.1 x.2)
  | no : Positive (fun x : ℕ × ℕ => ¬ stops x.1 x.2)
  | basic {α : Type} [Primcodable α] {p : α → Prop} (h : PrimrecPred p) : Positive p
  | pull {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop}
      (hp : Positive p) {f : α → β} (hf : Primrec f) : Positive (fun a => p (f a))
  | both {α : Type} [Primcodable α] {p q : α → Prop}
      (hp : Positive p) (hq : Positive q) : Positive (fun a => p a ∧ q a)
  | either {α : Type} [Primcodable α] {p q : α → Prop}
      (hp : Positive p) (hq : Positive q) : Positive (fun a => p a ∨ q a)
  | all {α β : Type} [Primcodable α] [Primcodable β] {p : α → β → Prop}
      (h : Positive (fun x : α × β => p x.1 x.2)) : Positive (fun a => ∀ b, p a b)
  | ex {α β : Type} [Primcodable α] [Primcodable β] {p : α → β → Prop}
      (h : Positive (fun x : α × β => p x.1 x.2)) : Positive (fun a => ∃ b, p a b)

def normalForm : Prop :=
  ∀ {α : Type} [Primcodable α] (p : α → Prop), Positive p → ManyOneReducible p W

abbrev Family := ℕ → ℕ → Bool → Prop

structure Listing (H : Family) : Prop where
  graph : Positive (fun x : ℕ × ℕ × Bool => H x.1 x.2.1 x.2.2)
  unique : ∀ e n b c, H e n b → H e n c → b = c
  enumerates : ∀ X, hyp X → ∃ e, ∀ n, H e n (X n)

/-! ## Total functions recursive in W -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

def Machine (f : ℕ → ℕ) := Nat.RecursiveIn {numbers W} fun n => Part.some (f n)

def Effective (f : α → β) : Prop :=
  ∃ g : ℕ → ℕ, Machine g ∧ ∀ a, g (encode a) = encode (f a)

def unpack (α : Type) [Primcodable α] [Inhabited α] (n : ℕ) :=
  (decode (α := α) n).getD default

lemma unpack_code [Inhabited α] (x : α) : unpack α (encode x) = x := by
  simp [unpack]

lemma unpack_pr (A : Type) [Primcodable A] [Inhabited A] : Primrec (unpack A) :=
  Primrec.option_getD_default.comp Primrec.decode

lemma machine_of_comp {f : ℕ → ℕ} (h : Computable f) : Machine f :=
  Nat.Partrec.recursiveIn (Partrec.nat_iff.mp h.partrec)

lemma routine [Inhabited α] {f : α → β} (h : Computable f) : Effective f := by
  refine ⟨_, machine_of_comp (Computable.encode.comp (h.comp (unpack_pr α).to_comp)), ?_⟩
  intro x
  simp only [unpack_code]

lemma easy [Inhabited α] {f : α → β} (h : Primrec f) : Effective f := routine h.to_comp

lemma Effective.of_eq {f g : α → β} (hf : Effective f) (e : ∀ a, f a = g a) :
    Effective g := funext e ▸ hf

lemma Effective.comp {f : β → γ} {g : α → β} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f (g x)) := by
  obtain ⟨u,hu,huf⟩ := hf
  obtain ⟨v,hv,hvg⟩ := hg
  exact ⟨fun n => u (v n), (Nat.RecursiveIn.comp hu hv).of_eq (fun n => by simp),
    fun a => by simp only [hvg,huf]⟩

lemma Effective.pair {f : α → β} {g : α → γ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => (f x,g x)) := by
  obtain ⟨u,hu,huf⟩ := hf
  obtain ⟨v,hv,hvg⟩ := hg
  refine ⟨fun n => Nat.pair (u n) (v n), (Nat.RecursiveIn.pair hu hv).of_eq
    (fun n => by simp; exact Part.eq_some_iff.mpr ⟨⟨trivial,trivial⟩,rfl⟩), ?_⟩
  intro a
  simp only [huf,hvg]
  rfl

def indicator (p : α → Prop) (x : α) := if p x then (1:ℕ) else 0

lemma askW : Effective (indicator W) :=
  ⟨_, Nat.RecursiveIn.oracle (numbers W) (by simp), fun _ => rfl⟩

lemma ask [Inhabited α] (normal : normalForm) {p : α → Prop} (hp : Positive p) :
    Effective (indicator p) := by
  obtain ⟨f,hf,h⟩ := normal _ hp
  exact (askW.comp (routine hf)).of_eq fun x => by simp only [indicator,h]

lemma reduce {p : ℕ → Prop} (h : Effective (indicator p)) : numbers p ≤ᵀ numbers W := by
  obtain ⟨g,hg,he⟩ := h
  apply RecursiveIn.iff_nat.mpr
  exact Nat.RecursiveIn.of_eq hg (fun n => congrArg Part.some (he n))

end

/-! ## Iteration and terminating search -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

def orbit (a : α) (step : ℕ × α → α) : ℕ → α
  | 0 => a
  | n+1 => step (n, orbit a step n)

lemma iterate_ok (a : α) {step : ℕ × α → α} (h : Effective step) :
    Effective (orbit a step) := by
  obtain ⟨u,hu,eh⟩ := h
  have hu' : Machine (fun n => u (Nat.unpair n).2) := by
    have h0 := machine_of_comp (Primrec.snd.comp Primrec.unpair).to_comp
    exact (Nat.RecursiveIn.comp hu h0).of_eq (fun n => by simp)
  have hi := Nat.RecursiveIn.prec
    (machine_of_comp (Primrec.const (α := ℕ) (encode a)).to_comp) hu'
  have st : Machine (fun n => Nat.pair 0 n) :=
    machine_of_comp (Primrec.encode.comp ((Primrec.const (0:ℕ)).pair Primrec.id)).to_comp
  refine ⟨fun n => encode (orbit a step n), ?_, fun n => rfl⟩
  apply (Nat.RecursiveIn.comp hi st).of_eq
  intro n
  simp only [Part.bind_eq_bind,Part.bind_some,Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (fun t : Part ℕ => t.bind fun i => Part.some (u (Nat.pair n i))) ih).trans ?_
    simp only [Part.bind_some, orbit]
    exact congrArg Part.some (eh (n,orbit a step n))

lemma effective_search [Inhabited α] {p : α × ℕ → Prop}
    (h : Effective (indicator (fun x => ¬ p x))) (existsP : ∀ x, ∃ n, p (x,n)) :
    ∃ v : α → ℕ, Effective v ∧ ∀ x, p (x,v x) := by
  obtain ⟨u,hu,he⟩ := h
  let ok := fun (x n : ℕ) => Part.some (decide (u (Nat.pair x n) = 0))
  have spec (x : α) (n : ℕ) : true ∈ ok (encode x) n ↔ p (x,n) := by
    have hm : u (Nat.pair (encode x) n) = indicator (fun x => ¬p x) (x,n) := he (x,n)
    simp [ok,hm,indicator]
  have total (x : α) : (Nat.rfind (ok (encode x))).Dom := by
    obtain ⟨n,hn⟩ := existsP x
    exact Nat.rfind_dom.mpr ⟨n,(spec x n).mpr hn, fun _ => trivial⟩
  let v := fun x => (Nat.rfind (ok (encode x))).get (total x)
  have hv (x) : v x ∈ Nat.rfind (ok (encode x)) := Part.get_mem _
  refine ⟨v, ?_, fun x => (spec x _).mp (Nat.rfind_spec (hv x))⟩
  have d := machine_of_comp (Primrec.encode.comp (unpack_pr α)).to_comp
  refine ⟨fun n => v (unpack α n), ?_, fun x => by simp only [unpack_code]; rfl⟩
  apply (Nat.RecursiveIn.comp (Nat.RecursiveIn.rfind hu) d).of_eq
  intro n
  simp only [Part.bind_eq_bind,Part.bind_some,Part.map_eq_map,Part.map_some]
  exact Part.eq_some_iff.mpr (hv (unpack α n))

end

/-! ## Choosing a positive extension, with a fallback -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma switch_ok [Inhabited β] {t : α → Prop} {f g : α → β}
    (ht : Effective (indicator t)) (hf : Effective f) (hg : Effective g) :
    Effective (fun x => if t x then f x else g x) := by
  have w : Primrec (fun z : ℕ × β × β => bif z.1 == 1 then z.2.1 else z.2.2) :=
    Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine ((easy w).comp (ht.pair (hf.pair hg))).of_eq ?_
  intro x
  by_cases h : t x <;> simp [indicator,h]

lemma positive_search [Inhabited α] [Inhabited β] (normal : normalForm)
    (R : α → β → Prop) (h : Positive (fun z : α × β => R z.1 z.2))
    (fallback : α → β) (hf : Primrec fallback) :
    ∃ step : α → β, Effective step ∧
      (∀ x, (∃ y, R x y) → R x (step x)) ∧
      (∀ x, (¬ ∃ y, R x y) → step x = fallback x) := by
  let T := fun x => ∃ y, R x y
  let P := fun z : α × ℕ => R z.1 (unpack β z.2)
  let Good := fun z : α × ℕ => T z.1 → P z
  have test : Effective (indicator T) := ask normal (Positive.ex (p := R) h)
  have target : Effective (indicator P) :=
    ask normal (h.pull (Primrec.fst.pair ((unpack_pr β).comp Primrec.snd)))
  have ok : Effective (indicator (fun z => ¬ Good z)) := by
    have neg : Effective (fun z => if P z then 0 else 1 : α × ℕ → ℕ) :=
      switch_ok target (easy (Primrec.const 0)) (easy (Primrec.const 1))
    have ht : Effective (indicator (fun z : α × ℕ => T z.1)) := test.comp (easy Primrec.fst)
    refine (switch_ok ht neg (easy (Primrec.const 0))).of_eq ?_
    intro z
    by_cases hh : T z.1 <;> by_cases hh' : P z <;> simp [indicator,Good,hh,hh']
  have has (x : α) : ∃ n, Good (x,n) := by
    by_cases hx : T x
    · obtain ⟨y,hy⟩ := hx
      exact ⟨encode y,fun _ => by simpa [P,unpack_code] using hy⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  obtain ⟨v,hv,hgood⟩ := effective_search (p := Good) ok has
  refine ⟨_, switch_ok test ((easy (unpack_pr β)).comp hv) (easy hf), ?_, ?_⟩
  · intro x hx
    simp only [if_pos (show T x from hx)]
    exact hgood x hx
  · intro x hx
    exact if_neg hx

end

/-! ## Positive operations used by the construction -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma pred_member : PrimrecRel (fun x : α => fun l : List α => x ∈ l) := by
  apply (Primrec.eq.exists_mem_list.comp Primrec.snd Primrec.fst).of_eq
  intro z
  simp

lemma Positive.congr {p q : α → Prop} (hp : Positive p) (h : ∀ a, p a ↔ q a) :
    Positive q := (funext fun a => propext (h a)) ▸ hp

lemma pos_mem {f : α → β} {l : α → List β} (hf : Primrec f) (hl : Primrec l) :
    Positive (fun a => f a ∈ l a) := .basic (pred_member.comp hf hl)

lemma pos_nmem {f : α → β} {l : α → List β} (hf : Primrec f) (hl : Primrec l) :
    Positive (fun a => f a ∉ l a) := .basic (pred_member.comp hf hl).not

lemma pos_eq {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Positive (fun a => f a = g a) := .basic (Primrec.eq.comp hf hg)

lemma pos_halt {f : α → ℕ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Positive (fun a => stops (f a) (encode (g a))) :=
  .pull .yes (hf.pair (Primrec.encode.comp hg))

lemma pos_nhalt {f : α → ℕ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Positive (fun a => ¬ stops (f a) (encode (g a))) :=
  .pull .no (hf.pair (Primrec.encode.comp hg))

lemma pos_bounded {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : Positive (fun z : α × β => p z.1 z.2)) :
    Positive (fun a => ∀ x ∈ l a, p a x) := by
  apply Positive.all
  exact ((pos_nmem Primrec.snd (hl.comp Primrec.fst)).either hp).congr
    fun _ => or_iff_not_imp_left.trans (by simp)

lemma pos_some {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : Positive (fun z : α × β => p z.1 z.2)) :
    Positive (fun a => ∃ x ∈ l a, p a x) := by
  apply Positive.ex
  exact (pos_mem Primrec.snd (hl.comp Primrec.fst)).both hp

end

/-! ## Conditions on a pair of arrays -/

section

/- A mark specifies a bit, or the tail of a row. The tail is either
constantly zero in the W part of the array, or given by an H-index
in the data part. -/
abbrev Mark := Bool × Cell × ℕ × Bool
abbrev Box := List Mark
abbrev Row := Bool × Bool × ℕ

def row (x : Cell) : Row := (x.1,x.2.1,x.2.2.1)
def col (x : Cell) := x.2.2.2

def pin (x : Cell) (b : Bool) : Mark := (false,x,0,b)
def freeze (x : Cell) (e : ℕ) : Mark := (true,x,e,false)

def touches (a : Mark) (x : Cell) : Prop :=
  (a.1 = false ∧ a.2.1 = x) ∨
  (a.1 = true ∧ row a.2.1 = row x ∧ col a.2.1 ≤ col x)

def authorized (a : Mark) : Prop :=
  a.1 = false ∨ a.2.1.2.1 = false ∨ W a.2.1.2.2.1

def color (H : Family) (a : Mark) (x : Cell) (b : Bool) : Prop :=
  (a.1 = false ∧ b = a.2.2.2) ∨
  (a.1 = true ∧ ((a.2.1.2.1 = true ∧ b = false) ∨
    (a.2.1.2.1 = false ∧ H a.2.2.1 (col x) b)))

def permits (H : Family) (p : Box) (x : Cell) (b : Bool) :=
  ∀ a ∈ p, touches a x → color H a x b

def fixes (H : Family) (p : Box) (x : Cell) (b : Bool) :=
  ∃ a ∈ p, touches a x ∧ color H a x b

def valid (H : Family) (p : Box) :=
  (∀ a ∈ p, authorized a) ∧ ∀ x, ∃ b, permits H p x b

def models (H : Family) (G : Tape) (p : Box) :=
  ∀ x, permits H p x (G x)

def extendsBox (q p : Box) := ∀ a ∈ p, a ∈ q

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma pf {f : α → β × γ} (h : Primrec f) : Primrec (fun a => (f a).1) :=
  Primrec.fst.comp h

lemma ps {f : α → β × γ} (h : Primrec f) : Primrec (fun a => (f a).2) :=
  Primrec.snd.comp h

lemma row_pr : Primrec row :=
  Primrec.fst.pair ((pf Primrec.snd).pair (pf (ps Primrec.snd)))

lemma col_pr : Primrec col := ps (ps Primrec.snd)

lemma touches_pr : PrimrecRel touches := by
  have ha : Primrec (fun z : Mark × Cell => z.1.2.1) := pf (ps Primrec.fst)
  exact ((Primrec.eq.comp (pf Primrec.fst) (Primrec.const false)).and
    (Primrec.eq.comp ha Primrec.snd)).or
    ((Primrec.eq.comp (pf Primrec.fst) (Primrec.const true)).and
      ((Primrec.eq.comp (row_pr.comp ha) (row_pr.comp Primrec.snd)).and
        (Primrec.nat_le.comp (col_pr.comp ha) (col_pr.comp Primrec.snd))))

end

/-! ## An ordinary index reads a fixed row -/

lemma stop_code {α : Type} [Primcodable α] [Inhabited α] {p : α → Prop}
    (h : PrimrecPred p) : ∃ e : ℕ, ∀ x, stops e (encode x) ↔ p x := by
  have hn := (h.comp (unpack_pr α)).computablePred.to_re
  unfold REPred at hn
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (hn.map (Computable.const (0:ℕ)).to₂))
  refine ⟨encode c,fun x => ?_⟩
  unfold stops
  rw [Denumerable.ofNat_encode,hc]
  change (Part.assert (p (unpack α (encode x))) fun _ => Part.some ()).Dom ↔ p x
  rw [unpack_code]
  exact ⟨fun v => v.1,fun v => ⟨v,trivial⟩⟩

lemma read_column (Y : Addr → Bool) (k : ℕ) : reads (fun n => Y (false,k,n)) Y := by
  let P := fun z : ℕ × Bool × List (Addr × Bool) => z.2.2 = [((false,k,z.1),z.2.1)]
  have h : PrimrecPred P := Primrec.eq.comp (ps Primrec.snd)
    (Primrec.list_cons.comp (((Primrec.const false).pair
      ((Primrec.const k).pair Primrec.fst)).pair (pf Primrec.snd)) (Primrec.const []))
  obtain ⟨e,he⟩ := stop_code h
  refine ⟨e,fun n b => ⟨fun hb => ?_,?_⟩⟩
  · refine ⟨[((false,k,n),b)],(he (n,b,_)).mpr rfl,?_⟩
    simpa [agrees] using hb
  · rintro ⟨t,ht,ok⟩
    have eq : t = [((false,k,n),b)] := (he (n,b,t)).mp ht
    subst t
    exact ok _ List.mem_cons_self

/-! ## Uniform c.e. open sets via finite Baire diagrams -/

section

abbrev RealFn := ℕ → ℕ
abbrev Pattern := List (ℕ × ℕ)

def fits (f : RealFn) (l : Pattern) := ∀ z ∈ l, f z.1 = z.2

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A uniform enumeration of cylinders, allowing contradictory finite diagrams. -/
def Cyl (P : α → RealFn → Prop) : Prop :=
  ∃ (B : Type) (_ : Primcodable B) (_ : Inhabited B) (d : α × B → Pattern),
    Primrec d ∧ ∀ x f, P x f ↔ ∃ y, fits f (d (x,y))

variable {P Q : α → RealFn → Prop}

lemma Cyl.congr (hp : Cyl P) (e : ∀ a f, P a f ↔ Q a f) : Cyl Q :=
  (funext fun a => funext fun f => propext (e a f)) ▸ hp

lemma Cyl.base {R : α → Prop} (h : PrimrecPred R) : Cyl (fun a _ => R a) := by
  let d : α × ℕ → Pattern := fun z => bif decide (R z.1) then [] else [(0,0),(0,1)]
  refine ⟨ℕ,inferInstance,inferInstance,d,?_,?_⟩
  · exact (h.decide.comp Primrec.fst).cond (Primrec.const []) (Primrec.const _)
  intro a f
  by_cases r : R a
  · simp [d,r,fits]
  · simp [d,r,fits]
    omega

lemma Cyl.read {i v : α → ℕ} (hi : Primrec i) (hv : Primrec v) :
    Cyl (fun a f => f (i a) = v a) := by
  refine ⟨ℕ,inferInstance,inferInstance,fun z => [(i z.1,v z.1)],?_,?_⟩
  · exact Primrec.list_cons.comp ((hi.pair hv).comp Primrec.fst) (Primrec.const [])
  · simp [fits]

lemma Cyl.pull (hp : Cyl P) {g : β → α} (hg : Primrec g) :
    Cyl (fun x f => P (g x) f) := by
  obtain ⟨B,ib,db,d,hd,he⟩ := hp
  exact ⟨B,ib,db,fun z => d (g z.1,z.2),hd.comp ((hg.comp Primrec.fst).pair Primrec.snd),
    fun x => he (g x)⟩

end

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {P Q : α → RealFn → Prop}

lemma Cyl.both (hp : Cyl P) (hq : Cyl Q) :
    Cyl (fun a f => P a f ∧ Q a f) := by
  obtain ⟨B,ib,db,d,hd,he⟩ := hp
  obtain ⟨C,ic,dc,w,hw,hu⟩ := hq
  refine ⟨B × C,inferInstance,inferInstance,fun z => d (z.1,z.2.1) ++ w (z.1,z.2.2),?_,?_⟩
  · exact Primrec.list_append.comp (hd.comp (Primrec.fst.pair (pf Primrec.snd)))
      (hw.comp (Primrec.fst.pair (ps Primrec.snd)))
  intro a f
  simp only [he,hu]
  constructor
  · rintro ⟨⟨u,h⟩,⟨v,k⟩⟩
    refine ⟨(u,v),?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (h x) (k x)
  · rintro ⟨⟨u,v⟩,h⟩
    exact ⟨⟨u,fun x hx => h x (List.mem_append_left _ hx)⟩,
      ⟨v,fun x hx => h x (List.mem_append_right _ hx)⟩⟩

lemma Cyl.either (hp : Cyl P) (hq : Cyl Q) :
    Cyl (fun a f => P a f ∨ Q a f) := by
  obtain ⟨B,ib,db,d,hd,he⟩ := hp
  obtain ⟨C,ic,dc,w,hw,hu⟩ := hq
  refine ⟨Bool × B × C,inferInstance,inferInstance,
    fun z => bif z.2.1 then d (z.1,z.2.2.1) else w (z.1,z.2.2.2),?_,?_⟩
  · exact (pf Primrec.snd).cond (hd.comp (Primrec.fst.pair (pf (ps Primrec.snd))))
      (hw.comp (Primrec.fst.pair (ps (ps Primrec.snd))))
  intro a f
  simp only [he,hu]
  constructor
  · rintro (⟨u,h⟩ | ⟨v,k⟩)
    · exact ⟨(true,u,default),h⟩
    · exact ⟨(false,default,v),k⟩
  · rintro ⟨⟨b,u,v⟩,h⟩
    cases b
    · exact Or.inr ⟨v,h⟩
    · exact Or.inl ⟨u,h⟩

lemma Cyl.ex {R : α → β → RealFn → Prop} (h : Cyl (fun z : α × β => R z.1 z.2)) :
    Cyl (fun a f => ∃ b, R a b f) := by
  cases isEmpty_or_nonempty β with
  | inl hb =>
    exact (Cyl.base (α := α) (Primrec.eq.comp (Primrec.const true) (Primrec.const false))).congr (by simp)
  | inr hb =>
    let _ := Classical.inhabited_of_nonempty hb
    obtain ⟨B,ib,db,d,hd,he⟩ := h
    refine ⟨β × B,inferInstance,inferInstance,fun z => d ((z.1,z.2.1),z.2.2),
      hd.comp ((Primrec.fst.pair (pf Primrec.snd)).pair (ps Primrec.snd)),?_⟩
    intro a f
    simp only [Prod.exists]
    exact exists_congr fun b => he (a,b) f

end

/-! ## Relabelling Baire coordinates and taking covers -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {P Q : α → RealFn → Prop}

lemma Cyl.relabel (hp : Cyl P) {g : α → ℕ → ℕ} (hg : Primrec₂ g) :
    Cyl (fun a f => P a (fun n => f (g a n))) := by
  obtain ⟨B,ib,db,d,hd,he⟩ := hp
  refine ⟨B,ib,db,
    fun z => (d z).map (fun u => (g z.1 u.1,u.2)),?_,?_⟩
  · exact Primrec.list_map hd
      ((hg.comp (pf Primrec.fst) (pf Primrec.snd)).pair (ps Primrec.snd)).to₂
  intro a f
  simp only [he]
  apply exists_congr
  intro y
  constructor
  · intro w z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact w u hu
  · intro w u hu
    exact w _ (List.mem_map_of_mem hu)

def Covered (p : α → Prop) := ∃ P, Cyl P ∧ ∀ a, p a ↔ ∀ f, P a f

variable {p q : α → Prop}

lemma Covered.base (h : PrimrecPred p) : Covered p :=
  ⟨_,Cyl.base h,by simp⟩

lemma Covered.pull (h : Covered p) {g : β → α} (hg : Primrec g) :
    Covered (fun a => p (g a)) := by
  obtain ⟨P,hp,e⟩ := h
  exact ⟨_,hp.pull hg,fun a => e (g a)⟩

lemma Covered.both (h : Covered p) (k : Covered q) :
    Covered (fun a => p a ∧ q a) := by
  obtain ⟨P,hp,e⟩ := h
  obtain ⟨Q,hq,d⟩ := k
  exact ⟨_,hp.both hq,by simp [e,d,forall_and]⟩

lemma Covered.either (h : Covered p) (k : Covered q) :
    Covered (fun a => p a ∨ q a) := by
  obtain ⟨P,hp,e⟩ := h
  obtain ⟨Q,hq,d⟩ := k
  refine ⟨_,(hp.relabel (g := fun _ n => Nat.pair 0 n)
    (Primrec.encode.comp ((Primrec.const (0:ℕ)).pair Primrec.snd)).to₂).either
    (hq.relabel (g := fun _ n => Nat.pair 1 n)
      (Primrec.encode.comp ((Primrec.const (1:ℕ)).pair Primrec.snd)).to₂),?_⟩
  intro a
  simp only [e,d]
  constructor
  · rintro (u|v) f
    · exact Or.inl (u _)
    · exact Or.inr (v _)
  · intro ok
    by_contra bad
    push Not at bad
    obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := bad
    have h := ok (fun n => if n.unpair.1 = 0 then f n.unpair.2 else g n.unpair.2)
    simp [hf,hg] at h

end

/-! ## Number quantifiers and a real coding countably many counterexamples -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {R : α → β → Prop}

lemma Covered.ex (h : Covered (fun z : α × β => R z.1 z.2)) :
    Covered (fun a => ∃ b, R a b) := by
  obtain ⟨P,hp,e⟩ := h
  have hg : Primrec₂ (fun z : α × β => fun n : ℕ => Nat.pair (encode z.2) n) :=
    (Primrec.encode.comp ((ps Primrec.fst).pair Primrec.snd)).to₂
  refine ⟨fun a f => ∃ b, P (a,b) (fun n => f (Nat.pair (encode b) n)),
    Cyl.ex (hp.relabel hg),?_⟩
  intro a
  constructor
  · rintro ⟨b,hb⟩ f
    exact ⟨b,(e (a,b)).mp hb _⟩
  intro ok
  cases isEmpty_or_nonempty β with
  | inl t =>
    obtain ⟨b,_⟩ := ok default
    exact (t.false b).elim
  | inr t =>
    let _ := Classical.inhabited_of_nonempty t
    by_contra bad
    have fail (b : β) : ∃ f, ¬ P (a,b) f := by
      by_contra! hf
      exact bad ⟨b,(e (a,b)).mpr hf⟩
    choose g hg using fail
    obtain ⟨b,hb⟩ := ok (fun n => g (unpack β n.unpair.1) n.unpair.2)
    exact hg b (by simpa [unpack_code] using hb)

lemma Covered.all (h : Covered (fun z : α × β => R z.1 z.2)) :
    Covered (fun a => ∀ b, R a b) := by
  cases isEmpty_or_nonempty β with
  | inl t =>
    have w := Covered.base (α := α) (Primrec.eq.comp (Primrec.const true) (Primrec.const true))
    simpa using w
  | inr t =>
    let _ := Classical.inhabited_of_nonempty t
    obtain ⟨P,hp,e⟩ := h
    have ht : Primrec₂ (fun _ : α × ℕ => fun n : ℕ => n.succ) :=
      (Primrec.succ.comp Primrec.snd).to₂
    have hw := (hp.pull (Primrec.fst.pair ((unpack_pr β).comp Primrec.snd))
      (β := α × ℕ)).relabel ht
    refine ⟨fun a f => ∃ k, f 0 = k ∧ P (a,unpack β k) (fun n => f n.succ),
      Cyl.ex ((Cyl.read (Primrec.const 0) Primrec.snd).both hw),?_⟩
    intro a
    constructor
    · intro ok f
      exact ⟨f 0,rfl,(e _).mp (ok _) _⟩
    · intro ok b
      apply (e (a,b)).mpr
      intro f
      obtain ⟨k,hk,w⟩ := ok (fun n => Nat.casesOn n (encode b) f)
      change encode b = k at hk
      subst k
      simpa only [unpack_code] using w

end

/-! ## Bounded computations -/

section

def byTime (e n t : ℕ) := (Code.evaln t (Denumerable.ofNat Code e) n).isSome = true

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma time_pr {e n t : α → ℕ} (he : Primrec e) (hn : Primrec n) (ht : Primrec t) :
    PrimrecPred (fun a => byTime (e a) (n a) (t a)) :=
  Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((ht.pair ((Primrec.ofNat Code).comp he)).pair hn))) (Primrec.const true)

lemma stop_time (e n : ℕ) : stops e n ↔ ∃ t, byTime e n t := by
  simp only [stops,Part.dom_iff_mem,Code.evaln_complete,byTime,
    Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

lemma time_more {e n t u : ℕ} (h : byTime e n t) (htu : t ≤ u) :
    byTime e n u := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨x,Code.evaln_mono htu hx⟩

lemma Covered.congr {p q : α → Prop} (hp : Covered p) (h : ∀ a, p a ↔ q a) : Covered q :=
  (funext fun a => propext (h a)) ▸ hp

lemma cover_halt : Covered (fun z : ℕ × ℕ => stops z.1 z.2) := by
  simp only [stop_time]
  apply Covered.ex
  exact Covered.base (time_pr (pf Primrec.fst) (ps Primrec.fst) Primrec.snd)

lemma cover_no : Covered (fun z : ℕ × ℕ => ¬ stops z.1 z.2) := by
  simp only [stop_time,not_exists]
  apply Covered.all
  exact Covered.base (time_pr (pf Primrec.fst) (ps Primrec.fst) Primrec.snd).not

lemma cyl_halt {e n : α → ℕ} (he : Primrec e) (hn : Primrec n) :
    Cyl (fun a _ => stops (e a) (n a)) := by
  simp only [stop_time]
  apply Cyl.ex
  exact Cyl.base (time_pr (he.comp Primrec.fst) (hn.comp Primrec.fst) Primrec.snd)

end

/-! ## Every positive test is a cover test -/

def initial (f : RealFn) (k : ℕ) : List ℕ := (List.range k).map f

lemma initial_length (f : RealFn) (k : ℕ) : (initial f k).length = k := by simp [initial]

lemma get_initial (f : RealFn) {k i : ℕ} (h : i < k) : (initial f k)[i]? = some (f i) := by
  simp [initial,List.getElem?_range h]

def describe (u : List ℕ) : Pattern :=
  (List.range u.length).map (fun n => (n,u[n]?.getD 0))

lemma describe_pr : Primrec describe := by
  refine Primrec.list_map (Primrec.list_range.comp Primrec.list_length) ?_
  exact (Primrec.snd.pair (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0))).to₂

lemma describes (u : List ℕ) (f : RealFn) : fits f (describe u) ↔ u = initial f u.length := by
  constructor
  · intro h
    apply List.ext_getElem (initial_length f u.length).symm
    intro i hi hi'
    have e : f i = u[i]?.getD 0 :=
      h _ (List.mem_map_of_mem (List.mem_range.mpr hi))
    have t := get_initial f hi
    rw [List.getElem?_eq_getElem hi] at e
    rw [List.getElem?_eq_getElem hi'] at t
    exact e.symm.trans (Option.some.inj t).symm
  · intro h z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have t : u[i]? = some (f i) := (congrArg (fun l : List ℕ => l[i]?) h).trans
      (get_initial f (List.mem_range.mp hi))
    simp [t]

lemma cover_W : Covered W := by
  have bits : Cyl (fun u : List ℕ => fun f => fits f (describe u)) :=
    ⟨ℕ,inferInstance,inferInstance,fun z => describe z.1,describe_pr.comp Primrec.fst,by simp⟩
  refine ⟨fun e f => ∃ u : List ℕ, stops e (encode u) ∧ fits f (describe u),
    Cyl.ex ((cyl_halt Primrec.fst (Primrec.encode.comp Primrec.snd)).both
      (bits.pull Primrec.snd)),?_⟩
  intro e
  constructor
  · intro h f
    obtain ⟨k,hk⟩ := h f
    exact ⟨initial f k,hk,(describes _ _).mpr (by rw [initial_length])⟩
  · intro h f
    obtain ⟨u,hu,ht⟩ := h f
    exact ⟨u.length,by simpa only [← show u = (List.range u.length).map f from
      (describes _ _).mp ht] using hu⟩

lemma Positive.cover {α : Type} [Primcodable α] {p : α → Prop} (hp : Positive p) :
    Covered p := by
  induction hp with
  | ground => exact cover_W
  | yes => exact cover_halt
  | no => exact cover_no
  | basic h => exact Covered.base h
  | pull _ hf ih => exact ih.pull hf
  | both _ _ ih jh => exact ih.both jh
  | either _ _ ih jh => exact ih.either jh
  | all _ ih => exact Covered.all ih
  | ex _ ih => exact Covered.ex ih

/-! ## Compiling finite diagrams into initial segment tests -/

section

def visible (d : Pattern) (u : List ℕ) := ∀ z ∈ d, u[z.1]? = some z.2

lemma visible_pr : PrimrecRel visible := by
  have h : PrimrecRel (fun z : ℕ × ℕ => fun u : List ℕ => u[z.1]? = some z.2) :=
    Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd (pf Primrec.fst))
      (Primrec.option_some.comp (ps Primrec.fst))
  exact h.forall_mem_list

lemma visible_fit {d : Pattern} {f : RealFn} {k : ℕ} (h : visible d (initial f k)) :
    fits f d := by
  intro z hz
  have hz' := h z hz
  obtain ⟨i,_⟩ := List.getElem?_eq_some_iff.mp hz'
  rw [initial_length] at i
  exact Option.some.inj ((get_initial f i).symm.trans hz')

lemma fit_visible {d : Pattern} {f : RealFn} (h : fits f d) :
    ∃ N, ∀ k ≥ N, visible d (initial f k) := by
  induction d with
  | nil => exact ⟨0,by simp [visible]⟩
  | cons z d ih =>
    obtain ⟨N,hN⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max N (z.1+1),fun k hk x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · rw [get_initial f (by omega),h x List.mem_cons_self]
    · exact hN k (by omega) x hm

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable [Inhabited β]

def noticed (d : α × β → Pattern) (x : α × List ℕ) :=
  ∃ i ∈ List.range x.2.length, visible (d (x.1,unpack β i)) x.2

lemma noticed_pr {d : α × β → Pattern} (h : Primrec d) : PrimrecPred (noticed d) := by
  have hp : PrimrecRel (fun n : ℕ => fun x : α × List ℕ =>
      visible (d (x.1,unpack β n)) x.2) :=
    visible_pr.comp (h.comp ((pf Primrec.snd).pair ((unpack_pr β).comp Primrec.fst)))
      (ps Primrec.snd)
  exact hp.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id

omit [Primcodable α] in
lemma noticed_iff (d : α × β → Pattern) (x : α) (f : RealFn) :
    (∃ k, noticed d (x,initial f k)) ↔ ∃ y, fits f (d (x,y)) := by
  constructor
  · rintro ⟨k,i,_,hi⟩
    exact ⟨_,visible_fit hi⟩
  · rintro ⟨y,hy⟩
    obtain ⟨N,hN⟩ := fit_visible hy
    refine ⟨max N (encode y + 1),encode y,?_,?_⟩
    · simp only [List.mem_range,initial_length]
      omega
    · simpa only [unpack_code] using hN (max N (encode y + 1)) (le_max_left _ _)

end

/-! ## Uniform reduction to W by specializing a single code -/

section

lemma special_pr : Primrec₂ special := (Primrec.encode.comp
  (Code.primrec₂_curry.comp ((Primrec.ofNat Code).comp Primrec.fst) Primrec.snd)).to₂

lemma special_stop (e i n : ℕ) : stops (special e i) n ↔ stops e (Nat.pair i n) := by
  simp [stops,special,Code.eval_curry]

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {p : α → Prop}

lemma Covered.code (hp : Covered p) : ∃ e, ∀ x, p x ↔ W (special e (encode x)) := by
  cases isEmpty_or_nonempty α with
  | inl t => exact ⟨0,fun a => (t.false a).elim⟩
  | inr t =>
    let _ := Classical.inhabited_of_nonempty t
    obtain ⟨P,⟨B,ib,db,d,hd,h⟩,e⟩ := hp
    obtain ⟨c,hc⟩ := stop_code (noticed_pr hd)
    refine ⟨c,?_⟩
    intro x
    rw [e]
    apply forall_congr'
    intro f
    refine (h x f).trans ((noticed_iff d x f).symm.trans ?_)
    apply exists_congr
    intro k
    rw [special_stop]
    exact (hc (x,initial f k)).symm

lemma Covered.positive (hp : Covered p) : Positive p := by
  obtain ⟨c,hc⟩ := hp.code
  exact (Positive.ground.pull (special_pr.comp (Primrec.const c) Primrec.encode)).congr
    fun a => (hc a).symm

theorem standard_form : normalForm := by
  intro A inst r hr
  obtain ⟨c,hc⟩ := hr.cover.code
  exact ⟨_,(special_pr.comp (Primrec.const c) Primrec.encode).to_comp,hc⟩

end

/-! ## Trees for the complements of the bars -/

abbrev Node := List ℕ

def alive (e : ℕ) (u : Node) :=
  ∀ k ∈ List.range u.length, ¬ byTime e (encode (u.take k)) u.length

lemma alive_pr : PrimrecRel alive := by
  have h : PrimrecRel (fun k : ℕ => fun z : ℕ × Node =>
      ¬ byTime z.1 (encode (z.2.take k)) z.2.length) :=
    (time_pr (pf Primrec.snd)
      (Primrec.encode.comp (Primrec.list_take.comp Primrec.fst (ps Primrec.snd)))
      (Primrec.list_length.comp (ps Primrec.snd))).not
  exact h.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id

lemma initial_next (f : RealFn) (n : ℕ) :
    initial f (n+1) = initial f n ++ [f n] := by
  simp [initial,List.range_succ]

lemma initial_take (f : RealFn) {i n : ℕ} (h : i ≤ n) :
    (initial f n).take i = initial f i := by
  simp [initial,← List.map_take,List.take_range,min_eq_left h]

lemma path_iff (e : ℕ) : ¬ W e ↔ ∃ f : RealFn, ∀ n, alive e (initial f n) := by
  unfold W
  push Not
  apply exists_congr
  intro f
  constructor
  · intro h n k hk v
    rw [List.mem_range,initial_length] at hk
    rw [initial_take f hk.le] at v
    exact h k ((stop_time _ _).mpr ⟨_,v⟩)
  · intro h k hk
    obtain ⟨t,ht⟩ := (stop_time _ _).mp hk
    let n := max (k+1) t
    have kn : k < n := Nat.lt_of_succ_le (le_max_left (k+1) t)
    have v := h n k (by simpa [initial_length] using kn)
    rw [initial_take f kn.le,initial_length] at v
    exact v (time_more ht (le_max_right _ _))

/-! ## A direct comparison without ordinal ranks -/

section

abbrev Coupling := Node → Node → Prop
abbrev Reply := Node → Node → ℕ → ℕ

def follows (e d : ℕ) (S : Coupling) :=
  ∀ u v, S u v → alive e u → ∀ i : ℕ, ∃ j : ℕ, alive d v ∧ S (u ++ [i]) (v ++ [j])

def Sim (e d : ℕ) (x y : Node) := ∃ S, follows e d S ∧ S x y

variable {e d : ℕ} {S : Coupling} {x y : Node}

lemma responds (h : follows e d S) :
    ∃ r : Reply, ∀ u v i, S u v → alive e u →
      alive d v ∧ S (u ++ [i]) (v ++ [r u v i]) := by
  have step (u v : Node) (i : ℕ) : ∃ j : ℕ, S u v → alive e u →
      alive d v ∧ S (u ++ [i]) (v ++ [j]) := by
    by_cases w : S u v ∧ alive e u
    · obtain ⟨j,hj⟩ := h u v w.1 w.2 i
      exact ⟨j,fun _ _ => hj⟩
    · exact ⟨0,fun a b => (w ⟨a,b⟩).elim⟩
  choose r hr using step
  exact ⟨r,hr⟩

lemma sim_step (u v : Node) :
    Sim e d u v ↔ (alive e u → ∀ i : ℕ, ∃ j : ℕ,
      alive d v ∧ Sim e d (u ++ [i]) (v ++ [j])) := by
  have h : follows e d (Sim e d) := by
    rintro a b ⟨R,hR,h⟩ ha i
    obtain ⟨j,k,t⟩ := hR _ _ h ha i
    exact ⟨j,k,R,hR,t⟩
  refine ⟨h _ _,fun ok => ?_⟩
  refine ⟨fun x y => (x = u ∧ y = v) ∨ Sim e d x y,?_,Or.inl ⟨rfl,rfl⟩⟩
  rintro a b (⟨rfl,rfl⟩ | s) t i
  · obtain ⟨j,k,r⟩ := ok t i
    exact ⟨j,k,Or.inr r⟩
  · obtain ⟨j,k,r⟩ := h _ _ s t i
    exact ⟨j,k,Or.inr r⟩

lemma sim_reverse (m : ¬ Sim e d x y) : Sim d e y x := by
  refine ⟨fun v u => ¬ Sim e d u v,?_,m⟩
  intro v u h hv j
  rw [sim_step] at h
  push Not at h
  obtain ⟨hu,i,hi⟩ := h
  exact ⟨i,hu,hi j hv⟩

end

/-! ## Simulations send infinite paths to infinite paths -/

lemma sim_path {e d : ℕ} (h : Sim e d [] []) (hbad : ¬ W e) : ¬ W d := by
  obtain ⟨f,hf⟩ := (path_iff e).mp hbad
  obtain ⟨S,hS,root⟩ := h
  obtain ⟨r,hr⟩ := responds hS
  let v : ℕ → Node := Nat.rec [] (fun n w => w ++ [r (initial f n) w (f n)])
  let g := fun n => r (initial f n) (v n) (f n)
  have step (n) : v (n+1) = v n ++ [g n] := rfl
  have couple (n) : S (initial f n) (v n) := by
    induction n with
    | zero => exact root
    | succ n ih =>
      rw [step,initial_next]
      exact (hr _ _ (f n) ih (hf n)).2
  have prefix_eq (n) : initial g n = v n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [initial_next,ih,step]
  refine (path_iff d).mpr ⟨g,?_⟩
  intro n
  rw [prefix_eq]
  exact (hr _ _ 0 (couple n) (hf n)).1

/-! ## Coding a simulation by a single real -/

def loc (u v : Node) (k : ℕ) := encode (u,v,k)

def relates (f : RealFn) (u v : Node) := f (loc u v 0) = 0

def violation (e d : ℕ) (f : RealFn) (u v : Node) (i : ℕ) :=
  relates f u v ∧ alive e u ∧
    (¬ alive d v ∨ ¬ relates f (u ++ [i]) (v ++ [f (loc u v (i+1))]))

lemma no_sim {e d : ℕ} : ¬ Sim e d [] [] ↔
    ∀ f : RealFn, ¬ relates f [] [] ∨ ∃ u v i, violation e d f u v i := by
  constructor
  · intro h f
    by_contra! z
    refine h ⟨relates f,?_,z.1⟩
    intro u v a b i
    refine ⟨f (loc u v (i+1)),?_⟩
    by_contra hn
    exact z.2 u v i ⟨a,b,not_and_or.mp hn⟩
  · rintro h ⟨S,hS,root⟩
    obtain ⟨r,hr⟩ := responds hS
    let f : RealFn := fun n =>
      let z := unpack (Node × Node × ℕ) n
      if z.2.2 = 0 then (if S z.1 z.2.1 then 0 else 1) else r z.1 z.2.1 z.2.2.pred
    have rel (u v) : relates f u v ↔ S u v := by
      simp only [relates,f,loc,unpack_code]
      simp
    have play (u v i) : f (loc u v (i+1)) = r u v i := by
      simp only [f,loc,unpack_code]
      simp
    obtain t | ⟨u,v,i,a,b,z⟩ := h f
    · exact t ((rel _ _).mpr root)
    obtain ⟨h₁,h₂⟩ := hr u v i ((rel _ _).mp a) b
    rw [play,rel] at z
    exact z.elim (fun w => w h₁) (fun w => w h₂)

/-! ## Failure of simulation is a positive test -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma Cyl.query {t : α → ℕ} {R : α → ℕ → RealFn → Prop} (ht : Primrec t)
    (h : Cyl (fun z : α × ℕ => R z.1 z.2)) : Cyl (fun a f => R a (f (t a)) f) := by
  have u : Cyl (fun a f => ∃ n, f (t a) = n ∧ R a n f) :=
    Cyl.ex ((Cyl.read (ht.comp Primrec.fst) Primrec.snd).both h)
  exact u.congr (by simp)

lemma loc_pr {u v : α → Node} {k : α → ℕ} (hu : Primrec u) (hv : Primrec v)
    (hk : Primrec k) : Primrec (fun a => loc (u a) (v a) (k a)) :=
  Primrec.encode.comp (hu.pair (hv.pair hk))

lemma absent {u v : α → Node} (hu : Primrec u) (hv : Primrec v) :
    Cyl (fun a f => ¬ relates f (u a) (v a)) :=
  Cyl.query (R := fun _ n _ => ¬ n = 0) (loc_pr hu hv (Primrec.const 0))
    (Cyl.base (Primrec.eq.comp Primrec.snd (Primrec.const 0)).not)

lemma violation_open {e d i : α → ℕ} {u v : α → Node} (he : Primrec e)
    (hd : Primrec d) (hu : Primrec u) (hv : Primrec v) (hi : Primrec i) :
    Cyl (fun a f => violation (e a) (d a) f (u a) (v a) (i a)) := by
  have child : Cyl (fun a f => ¬ relates f (u a ++ [i a])
      (v a ++ [f (loc (u a) (v a) (i a+1))])) :=
    Cyl.query (R := fun a n f => ¬ relates f (u a ++ [i a]) (v a ++ [n]))
      (loc_pr hu hv (Primrec.succ.comp hi))
      (absent ((Primrec.list_concat.comp hu hi).comp Primrec.fst)
        (Primrec.list_concat.comp (hv.comp Primrec.fst) Primrec.snd))
  exact (Cyl.read (loc_pr hu hv (Primrec.const 0)) (Primrec.const 0)).both
    ((Cyl.base (alive_pr.comp he hu)).both
      ((Cyl.base (alive_pr.comp hd hv).not).either child))

theorem positive_break : Positive (fun z : ℕ × ℕ => ¬ Sim z.1 z.2 [] []) := by
  apply Covered.positive
  refine ⟨fun z f => ¬ relates f [] [] ∨ ∃ u v i, violation z.1 z.2 f u v i,?_,
    fun _ => no_sim⟩
  apply (absent (Primrec.const []) (Primrec.const [])).either
  apply Cyl.ex
  apply Cyl.ex
  apply Cyl.ex
  exact violation_open (pf (pf (pf Primrec.fst))) (ps (pf (pf Primrec.fst)))
    (ps (pf Primrec.fst)) (ps Primrec.fst) Primrec.snd

end

/-! ## A single-valued listing of all hyperarithmetic reals -/

def indexOf (e n : ℕ) (b : Bool) := special e (encode (n,b))

def Select (e n : ℕ) (b : Bool) :=
  W (indexOf e n b) ∧ ¬ Sim (indexOf e n (!b)) (indexOf e n b) [] []

lemma select_graph : Positive (fun x : ℕ × ℕ × Bool => Select x.1 x.2.1 x.2.2) := by
  have i : Primrec (fun x : ℕ × ℕ × Bool => indexOf x.1 x.2.1 x.2.2) :=
    special_pr.comp Primrec.fst (Primrec.encode.comp Primrec.snd)
  have j : Primrec (fun x : ℕ × ℕ × Bool => indexOf x.1 x.2.1 (!x.2.2)) :=
    i.comp (Primrec.fst.pair
      ((pf Primrec.snd).pair (Primrec.not.comp (ps Primrec.snd))))
  exact (Positive.ground.pull i).both (positive_break.pull (j.pair i))

theorem select_listing : Listing Select := by
  refine ⟨select_graph,?_,?_⟩
  · intro e n b c hb hc
    by_contra ne
    have eq : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact hc.2 (by simpa using sim_reverse hb.2)
  · intro X hx
    obtain ⟨c,hc⟩ := hx
    refine ⟨c,?_⟩
    intro n
    have w : W (indexOf c n (X n)) := (hc (n,X n)).mp rfl
    have z : ¬ W (indexOf c n (!X n)) := by
      intro r
      have e : X n = !X n := (hc (n,!X n)).mpr r
      exact (show ∀ v : Bool, v ≠ !v by decide) _ e
    exact ⟨w,fun h => sim_path h z w⟩

/-! ## Positivity of checking a condition -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {H : Family} {p q : Box} {G : Tape}

lemma auth_pos : Positive authorized :=
  (pos_eq Primrec.fst (Primrec.const false)).either
    ((pos_eq (pf (ps (pf Primrec.snd))) (Primrec.const false)).either
      (Positive.ground.pull (pf (ps (ps (pf Primrec.snd))))))

lemma color_pos (h : Listing H) {a : α → Mark} {x : α → Cell} {b : α → Bool}
    (ha : Primrec a) (hx : Primrec x) (hb : Primrec b) :
    Positive (fun u => color H (a u) (x u) (b u)) := by
  have field := pf (ps (pf (ps ha)))
  exact ((pos_eq (pf ha) (Primrec.const false)).both (pos_eq hb (ps (ps (ps ha))))).either
    ((pos_eq (pf ha) (Primrec.const true)).both
      (((pos_eq field (Primrec.const true)).both (pos_eq hb (Primrec.const false))).either
        ((pos_eq field (Primrec.const false)).both
          (h.graph.pull ((pf (ps (ps ha))).pair ((col_pr.comp hx).pair hb))))))

lemma allow_pos (h : Listing H) {f : α → Box} {x : α → Cell} {b : α → Bool}
    (hf : Primrec f) (hx : Primrec x) (hb : Primrec b) :
    Positive (fun u => permits H (f u) (x u) (b u)) := by
  unfold permits
  apply pos_bounded hf
  have h1 : Positive (fun z : α × Mark => ¬ touches z.2 (x z.1)) :=
    .basic (touches_pr.comp Primrec.snd (hx.comp Primrec.fst)).not
  exact (h1.either (color_pos h Primrec.snd (hx.comp Primrec.fst) (hb.comp Primrec.fst))).congr
    fun _ => ⟨fun ht hx' => ht.resolve_left (not_not.mpr hx'), not_or_of_imp⟩

lemma fixed_pos (h : Listing H) {f : α → Box} {x : α → Cell} {b : α → Bool}
    (hf : Primrec f) (hx : Primrec x) (hb : Primrec b) :
    Positive (fun u => fixes H (f u) (x u) (b u)) := by
  unfold fixes
  apply pos_some hf
  exact (Positive.basic (touches_pr.comp Primrec.snd (hx.comp Primrec.fst))).both
    (color_pos h Primrec.snd (hx.comp Primrec.fst) (hb.comp Primrec.fst))

lemma valid_pos (h : Listing H) : Positive (valid H) := by
  unfold valid
  apply Positive.both
  · exact pos_bounded Primrec.id (auth_pos.pull Primrec.snd)
  · apply Positive.all
    apply Positive.ex
    exact allow_pos h (pf Primrec.fst) (ps Primrec.fst) Primrec.snd

lemma extends_pos {f g : α → Box} (hf : Primrec f) (hg : Primrec g) :
    Positive (fun u => extendsBox (f u) (g u)) := by
  unfold extendsBox
  apply pos_bounded hg
  exact pos_mem Primrec.snd (hf.comp Primrec.fst)

end

/-! ## Finite incompatibility and completions -/

section

variable {H : Family} {p q : Box} {G : Tape}

lemma stronger_refl (p : Box) : extendsBox p p := fun _ h => h

lemma stronger_trans {r : Box} (a : extendsBox q p) (b : extendsBox r q) :
    extendsBox r p := fun x hx => b x (a x hx)

lemma color_unique (h : Listing H) {a : Mark} {x : Cell} {b c : Bool}
    (hb : color H a x b) (hc : color H a x c) : b = c := by
  rcases hb with ⟨h₁,rfl⟩ | ⟨h₁,⟨h₂,rfl⟩ | ⟨h₂,hb⟩⟩ <;>
    rcases hc with ⟨k₁,rfl⟩ | ⟨k₁,⟨k₂,rfl⟩ | ⟨k₂,hc⟩⟩ <;>
    first | rfl | exact h.unique _ _ _ _ hb hc | simp_all

lemma forced_value (h : Listing H) {x : Cell} {b c : Bool}
    (ht : fixes H p x b) (hc : permits H p x c) : c = b := by
  obtain ⟨a,ha,hx,hb⟩ := ht
  exact color_unique h (hc a ha hx) hb

lemma may_use (hp : valid H p) {x : Cell} {b : Bool}
    (ok : ¬ fixes H p x (!b)) : permits H p x b := by
  obtain ⟨c,hc⟩ := hp.2 x
  by_cases he : c = b
  · rwa [← he]
  have he' : c = !b := by cases b <;> cases c <;> simp_all
  intro a ha hx
  exact (ok ⟨a,ha,hx, he' ▸ hc a ha hx⟩).elim

lemma has_model (hp : valid H p) : ∃ G, models H G p := by
  choose G hG using hp.2
  exact ⟨G,hG⟩

lemma models_valid (ha : ∀ a ∈ p, authorized a) (hg : models H G p) : valid H p :=
  ⟨ha,fun x => ⟨G x,hg x⟩⟩

lemma models_weaker (hg : models H G q) (e : extendsBox q p) : models H G p :=
  fun x a ha => hg x a (e a ha)

lemma fix_stronger {x : Cell} {b : Bool} (ht : fixes H p x b) (e : extendsBox q p) :
    fixes H q x b := by
  obtain ⟨a,ha,hx,hb⟩ := ht
  exact ⟨a,e a ha,hx,hb⟩

def clash (H : Family) (p : Box) (t : List (Cell × Bool)) : Prop :=
  ∃ a ∈ t, (a.1,!a.2) ∈ t ∨ fixes H p a.1 (!a.2)

lemma no_clash (h : Listing H) (hg : models H G p)
    {t : List (Cell × Bool)} (ht : agrees G t) : ¬ clash H p t := by
  rintro ⟨a,ha,hbad | hbad⟩
  · have hn : G a.1 = !a.2 := ht _ hbad
    rw [ht a ha] at hn
    exact (show ∀ b : Bool, b ≠ !b from by decide) a.2 hn
  · have hn := forced_value h hbad (hg _)
    rw [ht a ha] at hn
    exact (show ∀ b : Bool, b ≠ !b from by decide) a.2 hn

lemma extendible (hp : valid H p) {t : List (Cell × Bool)} (ok : ¬ clash H p t) :
    ∃ A, models H A p ∧ agrees A t := by
  have possible (x : Cell) : ∃ b, permits H p x b ∧ ∀ c, (x,c) ∈ t → b = c := by
    by_cases e : ∃ b, (x,b) ∈ t
    · obtain ⟨b,hb⟩ := e
      refine ⟨b, may_use hp (fun h => ok ⟨_,hb,Or.inr h⟩), ?_⟩
      intro c hc
      by_contra h
      have k : c = !b := by cases b <;> cases c <;> simp_all
      exact ok ⟨_,hb,Or.inl (k ▸ hc)⟩
    · obtain ⟨b,hb⟩ := hp.2 x
      exact ⟨b,hb,fun c hc => (e ⟨c,hc⟩).elim⟩
  choose A ha he using possible
  exact ⟨A,ha,fun a h => he a.1 a.2 h⟩

end

/-! ## Recording a true finite diagram by pinning its cells -/

section

variable {H : Family} {p q : Box} {G : Tape}
variable {α : Type} {t : List (α × Bool)} {addr : α → Cell}

def shownAt (H : Family) (p : Box) (addr : α → Cell) (t : List (α × Bool)) : Prop :=
  ∀ a ∈ t, fixes H p (addr a.1) a.2

lemma read_shown (h : Listing H) (hg : models H G p) (hs : shownAt H p addr t) :
    agrees (G ∘ addr) t := fun a ha => forced_value h (hs a ha) (hg _)

lemma show_more (hs : shownAt H p addr t) (e : extendsBox q p) : shownAt H q addr t :=
  fun a ha => fix_stronger (hs a ha) e

lemma append_valid (hp : valid H p) (hg : models H G p) (a : Mark) (ha : authorized a)
    (fits : ∀ x, touches a x → color H a x (G x)) :
    valid H (a::p) ∧ models H G (a::p) ∧ extendsBox (a::p) p := by
  have m : models H G (a::p) := by
    intro x m hm hx
    rcases List.mem_cons.mp hm with rfl | hm
    · exact fits x hx
    · exact hg x m hm hx
  refine ⟨models_valid ?_ m,m,fun _ h => List.mem_cons_of_mem _ h⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | ht
  · exact ha
  · exact hp.1 y ht

lemma record (hp : valid H p) (hg : models H G p) (ht : agrees (G ∘ addr) t) :
    ∃ q, valid H q ∧ extendsBox q p ∧ models H G q ∧ shownAt H q addr t := by
  induction t with
  | nil => exact ⟨p,hp,stronger_refl _,hg,by simp [shownAt]⟩
  | cons a t ih =>
    obtain ⟨q,hq,eq,gq,sq⟩ := ih fun z hz => ht z (List.mem_cons_of_mem _ hz)
    let x := addr a.1
    have hx : G x = a.2 := ht a List.mem_cons_self
    obtain ⟨hr,gr,er⟩ := append_valid hq gq (pin x a.2) (Or.inl rfl) (by
      intro y hy
      have : x = y := by simpa [touches,pin] using hy
      exact Or.inl ⟨rfl, this ▸ hx⟩)
    refine ⟨_,hr,stronger_trans eq er, gr, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ⟨_,List.mem_cons_self,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact fix_stronger (sq z hm) er

end

/-! ## The six kinds of tasks -/

def sealedAt (H : Family) (p : Box) (e m : ℕ) : Prop :=
  ∀ t : List (Cell × Bool), ¬ stops e (encode (m,t)) ∨ clash H p t

def settledYes (H : Family) (p : Box) (e : ℕ) := ∃ m, sealedAt H p e m

def seen (H : Family) (p : Box) (e m : ℕ) : Prop :=
  ∃ t : List (Cell × Bool), stops e (encode (m,t)) ∧ shownAt H p id t

def output (H : Family) (p : Box) (s : Bool) (e n : ℕ) (b : Bool) : Prop :=
  ∃ t : List (Addr × Bool), stops e (encode (n,b,t)) ∧ shownAt H p (fun a => (s,a)) t

def separate (H : Family) (p : Box) (e f : ℕ) :=
  ∃ n b, output H p false e n b ∧ output H p true f n (!b)

def stoppedRow (p : Box) (s : Bool) (n : ℕ) : Prop :=
  ∃ k, freeze (s,true,n,k) 0 ∈ p

def oneAfter (H : Family) (p : Box) (s : Bool) (n k : ℕ) : Prop :=
  ∃ m, k ≤ m ∧ fixes H p (s,true,n,m) true

def writes (p : Box) (s : Bool) (e : ℕ) : Prop :=
  ∃ n, freeze (s,false,n,0) e ∈ p

abbrev Task := ℕ × Bool × ℕ × ℕ

def asked (H : Family) (a : Task) (p : Box) : Prop :=
  (a.1 = 0 ∧ settledYes H p a.2.2.1) ∨
  (a.1 = 1 ∧ seen H p a.2.2.1 a.2.2.2) ∨
  (a.1 = 2 ∧ separate H p a.2.2.1 a.2.2.2) ∨
  (a.1 = 3 ∧ stoppedRow p a.2.1 a.2.2.1) ∨
  (a.1 = 4 ∧ oneAfter H p a.2.1 a.2.2.1 a.2.2.2) ∨
  (a.1 = 5 ∧ writes p a.2.1 a.2.2.1)

def solutionAt (H : Family) (a : Task) (p q : Box) : Prop :=
  valid H q ∧ extendsBox q p ∧ asked H a q

def job (n : ℕ) := unpack Task (Nat.unpair n).1

def eligible (H : Family) (x : ℕ × Box) (q : Box) := solutionAt H (job x.1) x.2 q

def slot (a : Task) (k : ℕ) := Nat.pair (encode a) k

lemma which_job (a : Task) (k : ℕ) : job (slot a k) = a := by
  simp [job,slot,unpack_code]

lemma late_slot (a : Task) (k : ℕ) : k ≤ slot a k := Nat.right_le_pair _ _

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {H : Family} {p q : Box} {G : Tape}

lemma pos_shown (h : Listing H) {b : α → Box} {t : α → List (β × Bool)}
    {addr : β → Cell} (hb : Primrec b) (ht : Primrec t) (ha : Primrec addr) :
    Positive (fun a => shownAt H (b a) addr (t a)) := by
  unfold shownAt
  apply pos_bounded ht
  exact fixed_pos h (hb.comp Primrec.fst) (ha.comp (pf Primrec.snd)) (ps Primrec.snd)

lemma pos_clash (h : Listing H) {b : α → Box} {t : α → List (Cell × Bool)}
    (hb : Primrec b) (ht : Primrec t) : Positive (fun a => clash H (b a) (t a)) := by
  unfold clash
  apply pos_some ht
  apply Positive.either
  · exact pos_mem ((pf Primrec.snd).pair (Primrec.not.comp (ps Primrec.snd))) (ht.comp Primrec.fst)
  · exact fixed_pos h (hb.comp Primrec.fst) (pf Primrec.snd) (Primrec.not.comp (ps Primrec.snd))

lemma pos_yes (h : Listing H) {b : α → Box} {e : α → ℕ} (hb : Primrec b) (he : Primrec e) :
    Positive (fun a => settledYes H (b a) (e a)) := by
  unfold settledYes sealedAt
  apply Positive.ex
  apply Positive.all
  exact (pos_nhalt (he.comp (pf Primrec.fst)) ((ps Primrec.fst).pair Primrec.snd)).either
    (pos_clash h (hb.comp (pf Primrec.fst)) Primrec.snd)

lemma pos_seen (h : Listing H) {b : α → Box} {e m : α → ℕ}
    (hb : Primrec b) (he : Primrec e) (hm : Primrec m) :
    Positive (fun a => seen H (b a) (e a) (m a)) := by
  unfold seen
  apply Positive.ex
  exact (pos_halt (he.comp Primrec.fst) ((hm.comp Primrec.fst).pair Primrec.snd)).both
    (pos_shown h (hb.comp Primrec.fst) Primrec.snd Primrec.id)

lemma pos_output (h : Listing H) {b : α → Box} {e n : α → ℕ} {v : α → Bool} (s : Bool)
    (hb : Primrec b) (he : Primrec e) (hn : Primrec n) (hv : Primrec v) :
    Positive (fun a => output H (b a) s (e a) (n a) (v a)) := by
  unfold output
  apply Positive.ex
  exact (pos_halt (he.comp Primrec.fst)
    ((hn.comp Primrec.fst).pair ((hv.comp Primrec.fst).pair Primrec.snd))).both
    (pos_shown h (hb.comp Primrec.fst) Primrec.snd ((Primrec.const s).pair Primrec.id))

lemma pos_apart (h : Listing H) {b : α → Box} {e f : α → ℕ}
    (hb : Primrec b) (he : Primrec e) (hf : Primrec f) :
    Positive (fun a => separate H (b a) (e a) (f a)) := by
  unfold separate
  apply Positive.ex
  apply Positive.ex
  exact (pos_output h false (hb.comp (pf Primrec.fst)) (he.comp (pf Primrec.fst))
      (ps Primrec.fst) Primrec.snd).both
    (pos_output h true (hb.comp (pf Primrec.fst)) (hf.comp (pf Primrec.fst))
      (ps Primrec.fst) (Primrec.not.comp Primrec.snd))

end

/-! ## Uniform positive test for a solution -/

section

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {H : Family} {p q : Box} {G : Tape}

lemma prior_pos (h : Listing H) {f : α → Task} {g : α → Box}
    (hf : Primrec f) (hg : Primrec g) : Positive (fun t => asked H (f t) (g t)) := by
  have a := pf hf
  have s := pf (ps hf)
  have e := pf (ps (ps hf))
  have n := ps (ps (ps hf))
  unfold asked
  apply Positive.either ((pos_eq a (Primrec.const _)).both (pos_yes h hg e))
  apply Positive.either ((pos_eq a (Primrec.const _)).both (pos_seen h hg e n))
  apply Positive.either ((pos_eq a (Primrec.const _)).both (pos_apart h hg e n))
  apply Positive.either
  · apply Positive.both (pos_eq a (Primrec.const 3))
    unfold stoppedRow freeze
    apply Positive.ex
    exact pos_mem ((Primrec.const true).pair
      (((s.comp Primrec.fst).pair ((Primrec.const true).pair
        ((e.comp Primrec.fst).pair Primrec.snd))).pair (Primrec.const (0,false))))
      (hg.comp Primrec.fst)
  apply Positive.either
  · apply Positive.both (pos_eq a (Primrec.const 4))
    unfold oneAfter
    apply Positive.ex
    exact (Positive.basic (Primrec.nat_le.comp (n.comp Primrec.fst) Primrec.snd)).both
      (fixed_pos h (hg.comp Primrec.fst) ((s.comp Primrec.fst).pair ((Primrec.const true).pair
        ((e.comp Primrec.fst).pair Primrec.snd))) (Primrec.const true))
  · apply Positive.both (pos_eq a (Primrec.const 5))
    unfold writes freeze
    apply Positive.ex
    exact pos_mem ((Primrec.const true).pair
      (((s.comp Primrec.fst).pair ((Primrec.const false).pair
        (Primrec.snd.pair (Primrec.const 0)))).pair
          ((e.comp Primrec.fst).pair (Primrec.const false)))) (hg.comp Primrec.fst)

lemma eligible_pos (h : Listing H) :
    Positive (fun z : (ℕ × Box) × Box => eligible H z.1 z.2) := by
  have j : Primrec job := (unpack_pr Task).comp (pf Primrec.unpair)
  exact ((valid_pos h).pull Primrec.snd).both
    ((extends_pos Primrec.snd (ps Primrec.fst)).both
      (prior_pos h (j.comp (pf Primrec.fst)) Primrec.snd))

end

/-! ## The W-recursive chain and its realizations -/

section

variable {H : Family} {p q : Box} {G : Tape}

structure Chain (H : Family) (F : ℕ → Box) : Prop where
  works : Effective F
  legal : ∀ n, valid H (F n)
  grows : ∀ n m, n ≤ m → extendsBox (F m) (F n)
  meets : ∀ n, (∃ q, eligible H (n,F n) q) → asked H (job n) (F (n+1))

lemma construct_chain (normal : normalForm) (h : Listing H) : ∃ F, Chain H F := by
  obtain ⟨step,hstep,yes,no⟩ := positive_search normal (eligible H) (eligible_pos h)
    Prod.snd Primrec.snd
  let F := orbit [] step
  have next (n) : F (n+1) = step (n,F n) := rfl
  have legal (n) : valid H (F n) := by
    induction n with
    | zero => simp [F,orbit,valid,permits]
    | succ n ih =>
      rw [next]
      by_cases ok : ∃ q, eligible H (n,F n) q
      · exact (yes _ ok).1
      · rw [no _ ok]; exact ih
  have grows (n) : extendsBox (F (n+1)) (F n) := by
    rw [next]
    by_cases ok : ∃ q, eligible H (n,F n) q
    · exact (yes _ ok).2.1
    · rw [no _ ok]; exact stronger_refl _
  refine ⟨F,iterate_ok [] hstep,legal,?_,fun n hn => (yes _ hn).2.2⟩
  intro n m nm
  induction m, nm using Nat.le_induction with
  | base => exact stronger_refl _
  | succ m _ ih => exact stronger_trans ih (grows m)

variable {F : ℕ → Box}

lemma Chain.realized (c : Chain H F) : ∃ G, ∀ n, models H G (F n) := by
  have all (x : Cell) : ∃ b, ∀ n, permits H (F n) x b := by
    by_cases t : ∀ n, permits H (F n) x true
    · exact ⟨true,t⟩
    push Not at t
    obtain ⟨k,hk⟩ := t
    refine ⟨false,fun n => ?_⟩
    obtain ⟨b,hb⟩ := (c.legal (max k n)).2 x
    cases b with
    | false => exact fun a ha => hb a (c.grows n _ (le_max_right _ _) a ha)
    | true => exact (hk (fun a ha => hb a (c.grows k _ (le_max_left _ _) a ha))).elim
  choose G hG using all
  exact ⟨G,fun n x => hG x n⟩

lemma Chain.respond (c : Chain H F) (a : Task) (k : ℕ)
    (ok : ∃ q, solutionAt H a (F (slot a k)) q) :
    asked H a (F (slot a k + 1)) := by
  have he : ∃ q, eligible H (slot a k, F (slot a k)) q := by
    simpa only [eligible, which_job] using ok
  simpa only [which_job] using c.meets _ he

end

/-! ## Forcing the second jump of the join -/

section

variable {H : Family} {p q : Box} {G : Tape}
variable {F : ℕ → Box}

def startJob (e : ℕ) := slot (0,false,e,0) 0

lemma start_pr : Primrec startJob :=
  Primrec.encode.comp (((Primrec.const (0:ℕ)).pair ((Primrec.const false).pair
    (Primrec.id.pair (Primrec.const (0:ℕ))))).pair (Primrec.const (0:ℕ)))

def canSeal (H : Family) (x : ℕ × Box) :=
  ∃ q, valid H q ∧ extendsBox q x.2 ∧ settledYes H q x.1

lemma positive_seal (h : Listing H) : Positive (canSeal H) := by
  unfold canSeal
  apply Positive.ex
  exact ((valid_pos h).pull Primrec.snd).both
    ((extends_pos Primrec.snd (ps Primrec.fst)).both
      (pos_yes h Primrec.snd (pf Primrec.fst)))

lemma jump_read (h : Listing H) (c : Chain H F) (g : ∀ i, models H G (F i)) (e : ℕ) :
    jumpTwo G e ↔ canSeal H (e,F (startJob e)) := by
  constructor
  · rintro ⟨m,hm⟩
    by_contra bad
    let a : Task := (1,false,e,m)
    let j := slot a (startJob e)
    have unsealed : ¬ sealedAt H (F j) e m := by
      intro stop
      exact bad ⟨F j,c.legal _,c.grows _ j (late_slot _ _), m,stop⟩
    unfold sealedAt at unsealed
    push Not at unsealed
    obtain ⟨t,ht,ok⟩ := unsealed
    obtain ⟨A,hA,fit⟩ := extendible (c.legal j) ok
    obtain ⟨q,hq,hmore,_,showq⟩ := record (addr := id) (c.legal j) hA fit
    have possible : asked H a q := by
      simpa [asked,a] using (show seen H q e m from ⟨t,ht,showq⟩)
    have took : seen H (F (j+1)) e m := by
      simpa [asked,a,j] using c.respond a (startJob e) ⟨q,hq,hmore,possible⟩
    obtain ⟨v,hv,sv⟩ := took
    exact hm ⟨v,hv,read_shown h (g _) sv⟩
  · rintro ⟨q,hq,hmore,hseal⟩
    have took : settledYes H (F (startJob e + 1)) e := by
      have ha : asked H (0,false,e,0) q := by simpa [asked] using hseal
      simpa [asked,startJob] using c.respond (0,false,e,0) 0 ⟨q,hq,hmore,ha⟩
    obtain ⟨m,hm⟩ := took
    refine ⟨m,?_⟩
    rintro ⟨t,ht,fit⟩
    exact no_clash h (g _) fit ((hm t).resolve_left (not_not.mpr ht))

theorem jump_bound (normal : normalForm) (h : Listing H)
    (c : Chain H F) (g : ∀ i, models H G (F i)) : numbers (jumpTwo G) ≤ᵀ numbers W := by
  apply reduce
  have f := (easy (Primrec.id (α := ℕ))).pair (c.works.comp (easy start_pr))
  refine ((ask normal (positive_seal h)).comp f).of_eq ?_
  intro e
  simp only [id_eq,indicator,jump_read h c g]

end

/-! ## Amalgamating observations on opposite sides -/

section

variable {H : Family} {p q : Box} {G : Tape}

def evalBit (A : Addr → Bool) (e n : ℕ) (b : Bool) :=
  ∃ t : List (Addr × Bool), stops e (encode (n,b,t)) ∧ agrees A t

lemma bit_sound (h : Listing H) (g : models H G p) {s : Bool} {e n : ℕ} {b : Bool}
    (ho : output H p s e n b) : evalBit (side G s) e n b := by
  obtain ⟨t,ht,hshow⟩ := ho
  exact ⟨t,ht,read_shown h g hshow⟩

lemma pin_eval (hp : valid H p) (g : models H G p) {s : Bool} {e n : ℕ} {b : Bool}
    (ho : evalBit (side G s) e n b) :
    ∃ q, valid H q ∧ extendsBox q p ∧ models H G q ∧ output H q s e n b := by
  obtain ⟨t,ht,hfit⟩ := ho
  obtain ⟨q,hq,e',m',v'⟩ := record (addr := fun a => (s,a)) hp g hfit
  exact ⟨q,hq,e',m',t,ht,v'⟩

lemma split_witness (hp : valid H p) {U V : Tape} (l : models H U p) (r : models H V p)
    {e f n : ℕ} {b : Bool} (hl : evalBit (side U false) e n b)
    (hr : evalBit (side V true) f n (!b)) :
    ∃ q, valid H q ∧ extendsBox q p ∧ separate H q e f := by
  let Z := fun x : Cell => bif x.1 then V x else U x
  have hz : models H Z p := by
    intro x
    unfold Z
    cases x.1
    · exact l x
    · exact r x
  obtain ⟨p',hp',he,hz',t,ht,showt⟩ :=
    pin_eval hp hz (show evalBit (side Z false) e n b from hl)
  obtain ⟨q,hq,hq',_,showr⟩ :=
    pin_eval hp' hz' (show evalBit (side Z true) f n (!b) from hr)
  exact ⟨q,hq,stronger_trans he hq',n,b,⟨t,ht,show_more showt hq'⟩,showr⟩

def available (H : Family) (p : Box) (e : ℕ) (x : ℕ × Bool) :=
  ∃ q, valid H q ∧ extendsBox q p ∧ output H q false e x.1 x.2

lemma positive_available (h : Listing H) (p : Box) (e : ℕ) :
    Positive (available H p e) := by
  unfold available
  apply Positive.ex
  exact ((valid_pos h).pull Primrec.snd).both
    ((extends_pos Primrec.snd (Primrec.const p)).both
      (pos_output h false Primrec.snd (Primrec.const e) (pf Primrec.fst) (ps Primrec.fst)))

end

/-! ## A real computed on both sides is hyperarithmetic -/

section

variable {H : Family} {p q : Box} {G : Tape}
variable {F : ℕ → Box}

lemma nothing_extra (h : Listing H) (c : Chain H F) (g : ∀ i, models H G (F i))
    (X : ℕ → Bool) (u : reads X (side G false)) (v : reads X (side G true)) : hyp X := by
  obtain ⟨e,he⟩ := u
  obtain ⟨f,hf⟩ := v
  let a : Task := (2,false,e,f)
  let j := slot a 0
  let p := F j
  have refused : ¬ ∃ q, valid H q ∧ extendsBox q p ∧ separate H q e f := by
    rintro ⟨q,hq,hmore,hs⟩
    have ha : asked H a q := by simpa [asked,a] using hs
    have next : separate H (F (j+1)) e f := by
      simpa [j,asked,a] using c.respond a 0 ⟨q,hq,hmore,ha⟩
    obtain ⟨n,b,ut,vt⟩ := next
    have h₁ := (he n b).mpr (bit_sound h (g _) ut)
    have h₂ := (hf n (!b)).mpr (bit_sound h (g _) vt)
    exact (show ∀ b : Bool, b ≠ !b from by decide) b (h₁.symm.trans h₂)
  apply Covered.code
  apply Positive.cover
  refine (positive_available h p e).congr ?_
  rintro ⟨n,b⟩
  change available H p e (n,b) ↔ X n = b
  constructor
  · rintro ⟨q,hq,extq,ho⟩
    obtain ⟨Y,hy⟩ := has_model hq
    by_contra hne
    have hx : X n = !b := by cases hx : X n <;> cases b <;> simp_all
    exact refused (split_witness (c.legal j) (models_weaker hy extq) (g j)
      (bit_sound h hy ho) ((hf n (!b)).mp hx))
  · intro hx
    obtain ⟨q,hq,eq,_,oq⟩ := pin_eval (c.legal j) (g j)
      (show evalBit (side G false) e n b from (he n b).mp hx)
    exact ⟨q,hq,eq,oq⟩

end

/-! ## Extensions past the old marks -/

section

variable {H : Family} {p q : Box} {G : Tape}

lemma fresh (p : Box) :
    ∃ N : ℕ, ∀ a ∈ p, a.2.1.2.2.1 < N ∧ col a.2.1 < N := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons a p ih =>
    obtain ⟨N,h⟩ := ih
    refine ⟨max N (max a.2.1.2.2.1 (col a.2.1) + 1),?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hm
    · omega
    · have := h u hm
      omega

lemma add_new (hp : valid H p) (a : Mark) (ha : authorized a)
    (ok : ∀ x, touches a x → ∃ b, color H a x b ∧ permits H p x b) :
    valid H (a::p) ∧ extendsBox (a::p) p := by
  refine ⟨⟨?_,?_⟩,fun _ h => List.mem_cons_of_mem _ h⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hm
    · exact ha
    · exact hp.1 u hm
  intro x
  by_cases hx : touches a x
  · obtain ⟨b,hb,hp'⟩ := ok x hx
    refine ⟨b,?_⟩
    intro u hu ht
    rcases List.mem_cons.mp hu with rfl | hm
    · exact hb
    · exact hp' u hm ht
  · obtain ⟨b,hb⟩ := hp.2 x
    refine ⟨b,?_⟩
    intro u hu ht
    rcases List.mem_cons.mp hu with rfl | hm
    · exact (hx ht).elim
    · exact hb u hm ht

lemma touch_row {a : Mark} {x : Cell} (h : touches a x) : row a.2.1 = row x := by
  rcases h with ⟨_,rfl⟩ | ⟨_,e,_⟩
  · rfl
  · exact e

end

/-! ## Each hyperarithmetic real can be read on either side -/

section

variable {H : Family} {p q : Box} {G : Tape}
variable {F : ℕ → Box}

lemma put_data (hp : valid H p) (s : Bool) (X : ℕ → Bool) (e : ℕ)
    (he : ∀ n, H e n (X n)) : ∃ q, valid H q ∧ extendsBox q p ∧ writes q s e := by
  obtain ⟨N,hN⟩ := fresh p
  let a := freeze (s,false,N,0) e
  have ok : ∀ x, touches a x → ∃ b, color H a x b ∧ permits H p x b := by
    intro x hx
    refine ⟨X (col x),Or.inr ⟨rfl,Or.inr ⟨rfl,he _⟩⟩,?_⟩
    intro u hu ht
    have eq : u.2.1.2.2.1 = N := congrArg (fun r : Row => r.2.2)
      ((touch_row ht).trans (touch_row hx).symm)
    exact ((ne_of_lt (hN u hu).1) eq).elim
  obtain ⟨hq,eq⟩ := add_new hp a (Or.inr (Or.inl rfl)) ok
  exact ⟨_,hq,eq,N,List.mem_cons_self⟩

lemma all_data (h : Listing H) (c : Chain H F) (g : ∀ i, models H G (F i))
    (X : ℕ → Bool) (hx : hyp X) (s : Bool) : reads X (side G s) := by
  obtain ⟨e,he⟩ := h.enumerates X hx
  let a : Task := (5,s,e,0)
  let j := slot a 0
  obtain ⟨q,hq,extq,w⟩ := put_data (c.legal j) s X e he
  have ha : asked H a q := by simpa [asked,a] using w
  have hw : writes (F (j+1)) s e := by
    simpa [j,asked,a] using c.respond a 0 ⟨q,hq,extq,ha⟩
  obtain ⟨k,hk⟩ := hw
  have eq : (fun n => side G s (false,k,n)) = X := by
    funext n
    have ht : touches (freeze (s,false,k,0) e) (s,false,k,n) :=
      Or.inr ⟨rfl,rfl,Nat.zero_le _⟩
    exact forced_value h ⟨_,hk,ht,Or.inr ⟨rfl,Or.inr ⟨rfl,he n⟩⟩⟩ (g (j+1) _)
  exact eq ▸ read_column (side G s) k

end

/-! ## Coding by eventually zero rows -/

section

variable {H : Family} {p q : Box} {G : Tape}

lemma free_above (hp : valid H p) (s : Bool) (n : ℕ) (b : Bool)
    (hb : b = true → ¬ W n) : ∃ N, ∀ m ≥ N, permits H p (s,true,n,m) b := by
  obtain ⟨N,hN⟩ := fresh p
  refine ⟨N,?_⟩
  intro m hm u hu ht
  rcases ht with ⟨_,he⟩ | ⟨wide,r,_⟩
  · have hlt := (hN u hu).2
    rw [he] at hlt
    exact (not_lt.mpr hm hlt).elim
  · have k : u.2.1.2.1 = true := congrArg (fun r : Row => r.2.1) r
    have i : u.2.1.2.2.1 = n := congrArg (fun r : Row => r.2.2) r
    have w : W n := by simpa [authorized,wide,k,i] using hp.1 u hu
    refine Or.inr ⟨wide,Or.inl ⟨k,?_⟩⟩
    cases b
    · rfl
    · exact (hb rfl w).elim

lemma put_stop (hp : valid H p) (s : Bool) (n : ℕ) (hn : W n) :
    ∃ q, valid H q ∧ extendsBox q p ∧ stoppedRow q s n := by
  obtain ⟨N,hN⟩ := free_above hp s n false (by simp)
  let a := freeze (s,true,n,N) 0
  have ok : ∀ x, touches a x → ∃ b, color H a x b ∧ permits H p x b := by
    rintro ⟨v,r,j,m⟩ ht
    refine ⟨false,Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    simp [touches,a,freeze,row,col] at ht
    rcases ht with ⟨⟨rfl,rfl,rfl⟩,hm⟩
    exact hN m hm
  obtain ⟨hq,eq⟩ := add_new hp a (Or.inr (Or.inr hn)) ok
  exact ⟨_,hq,eq,N,List.mem_cons_self⟩

lemma put_one (hp : valid H p) (s : Bool) (n k : ℕ) (hn : ¬ W n) :
    ∃ q, valid H q ∧ extendsBox q p ∧ oneAfter H q s n k := by
  obtain ⟨N,hN⟩ := free_above hp s n true (fun _ => hn)
  let m := max k N
  let a := pin (s,true,n,m) true
  have ok : ∀ x, touches a x → ∃ b, color H a x b ∧ permits H p x b := by
    intro x ht
    have hx : (s,true,n,m) = x := by simpa [touches,a,pin] using ht
    subst x
    exact ⟨true,Or.inl ⟨rfl,rfl⟩,hN m (le_max_right _ _)⟩
  obtain ⟨hq,eq⟩ := add_new hp a (Or.inl rfl) ok
  exact ⟨_,hq,eq,m,le_max_left _ _,_,List.mem_cons_self,
    Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

end

/-! ## Both codes are exact and the third question escapes W -/

section

variable {H : Family} {p q : Box} {G : Tape}
variable {F : ℕ → Box}

lemma coding (h : Listing H) (c : Chain H F) (g : ∀ i, models H G (F i))
    (s : Bool) (n : ℕ) : finiteRow G s n ↔ W n := by
  constructor
  · rintro ⟨k,hk⟩
    by_contra hn
    let a : Task := (4,s,n,k)
    let j := slot a 0
    obtain ⟨q,hq,extq,w⟩ := put_one (c.legal j) s n k hn
    have ha : asked H a q := by simpa [asked,a] using w
    have hw : oneAfter H (F (j+1)) s n k := by
      simpa [j,asked,a] using c.respond a 0 ⟨q,hq,extq,ha⟩
    obtain ⟨m,hm,fix⟩ := hw
    have bit := forced_value h fix (g (j+1) _)
    exact Bool.noConfusion (bit.symm.trans (hk m hm))
  · intro hn
    let a : Task := (3,s,n,0)
    let j := slot a 0
    obtain ⟨q,hq,extq,w⟩ := put_stop (c.legal j) s n hn
    have ha : asked H a q := by simpa [asked,a] using w
    have hw : stoppedRow (F (j+1)) s n := by
      simpa [j,asked,a] using c.respond a 0 ⟨q,hq,extq,ha⟩
    obtain ⟨k,hk⟩ := hw
    refine ⟨k,fun m hm => ?_⟩
    exact forced_value (x := (s,true,n,m)) h ⟨_,hk,Or.inr ⟨rfl,rfl,hm⟩,Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩ (g (j+1) _)

lemma third (s : Bool) (h : ∀ n, finiteRow G s n ↔ W n) :
    ¬ ∃ e : ℕ, ∀ n, ¬ thirdQuestion G s n ↔ positiveDiagram W e n := by
  have eq : finiteRow G s = W := funext fun n => propext (h n)
  rintro ⟨i,hi⟩
  have d := hi i
  unfold thirdQuestion at d
  rw [eq] at d
  tauto

end

/-! ## Reducing row finiteness to the double jump -/

lemma via_index {p q : ℕ → Prop} (h : ManyOneReducible p q) :
    numbers p ≤ᵀ numbers q := by
  obtain ⟨f,hf,he⟩ := h
  apply RecursiveIn.iff_nat.mpr
  have u : Nat.RecursiveIn {numbers q} (fun a => Part.some (f a)) :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.mp hf.partrec)
  refine ((Nat.RecursiveIn.oracle (numbers q) (by simp)).comp u).of_eq ?_
  intro a
  exact Part.eq_some_iff.mpr ⟨⟨trivial,trivial⟩,by simp only [he]; rfl⟩

abbrev SideRecord := List (Addr × Bool)

def has_one (z : ℕ × ℕ × SideRecord) :=
  ∃ a ∈ z.2.2, a.1.1 = true ∧ a.1.2.1 = z.1 ∧ z.2.1 ≤ a.1.2.2 ∧ a.2 = true

lemma has_one_pr : PrimrecPred has_one := by
  have h : PrimrecRel (fun a : Addr × Bool => fun z : ℕ × ℕ × SideRecord =>
      a.1.1 = true ∧ a.1.2.1 = z.1 ∧ z.2.1 ≤ a.1.2.2 ∧ a.2 = true) :=
    (Primrec.eq.comp (pf (pf Primrec.fst)) (Primrec.const true)).and
      ((Primrec.eq.comp (pf (ps (pf Primrec.fst))) (pf Primrec.snd)).and
        ((Primrec.nat_le.comp (pf (ps Primrec.snd)) (ps (ps (pf Primrec.fst)))).and
          (Primrec.eq.comp (ps Primrec.fst) (Primrec.const true))))
  exact h.exists_mem_list.comp (ps Primrec.snd) Primrec.id

lemma lower_side (G : Tape) (s : Bool) :
    numbers (finiteRow G s) ≤ᵀ numbers (jumpTwo (side G s)) := by
  obtain ⟨c,hc⟩ := stop_code has_one_pr
  apply via_index
  refine ⟨special c,(special_pr.comp (Primrec.const c) Primrec.id).to_comp,?_⟩
  intro n
  apply exists_congr
  intro k
  constructor
  · rintro hk ⟨t,ht,ha⟩
    rw [special_stop] at ht
    obtain ⟨⟨⟨b,i,m⟩,v⟩,hm,hb,hi,km,hv⟩ := (hc (n,k,t)).mp ht
    change b = true at hb
    change i = n at hi
    change v = true at hv
    subst b i v
    have h : G (s,true,n,m) = true := ha _ hm
    exact Bool.noConfusion (h.symm.trans (hk m km))
  · intro h m hm
    by_contra hn
    have eq : G (s,true,n,m) = true := by simpa using hn
    refine h ⟨[((true,n,m),true)],?_,?_⟩
    · rw [special_stop]
      exact (hc (n,k,[((true,n,m),true)])).mpr ⟨_,List.mem_cons_self,rfl,rfl,hm,rfl⟩
    · simpa [agrees,side] using eq

/-! ## Compiling a test on one side into a joint test -/

lemma filtered_code {α : Type} [Primcodable α] [Inhabited α]
    {p : α → Prop} {e n : α → ℕ} (hp : PrimrecPred p) (he : Primrec e) (hn : Primrec n) :
    ∃ c, ∀ x, stops c (encode x) ↔ p x ∧ stops (e x) (n x) := by
  have h := Partrec.cond hp.decide.to_comp
    (Code.eval_part.comp ((Primrec.ofNat Code).comp he).to_comp hn.to_comp)
    Partrec.none
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (h.comp (unpack_pr α).to_comp))
  refine ⟨encode c,?_⟩
  intro x
  unfold stops
  rw [Denumerable.ofNat_encode,hc]
  simp only [unpack_code]
  by_cases hx : p x <;> simp [hx]

abbrev JointRecord := List (Cell × Bool)

def projectBit (a : Cell × Bool) : Addr × Bool := (a.1.2,a.2)
def liftBit (s : Bool) (a : Addr × Bool) : Cell × Bool := ((s,a.1),a.2)
def onSide (s : Bool) (z : ℕ × ℕ × JointRecord) := ∀ a ∈ z.2.2, a.1.1 = s

lemma on_side_pr (s : Bool) : PrimrecPred (onSide s) := by
  have h : PrimrecPred (fun a : Cell × Bool => a.1.1 = s) :=
    Primrec.eq.comp (pf Primrec.fst) (Primrec.const s)
  exact h.forall_mem_list.comp (ps Primrec.snd)

lemma project_pr : Primrec (fun z : ℕ × ℕ × JointRecord =>
    encode (z.2.1,z.2.2.map projectBit)) :=
  Primrec.encode.comp ((pf Primrec.snd).pair (Primrec.list_map (ps Primrec.snd)
    ((ps (pf Primrec.snd)).pair (ps Primrec.snd)).to₂))

lemma upper_side (G : Tape) (s : Bool) :
    numbers (jumpTwo (side G s)) ≤ᵀ numbers (jumpTwo G) := by
  obtain ⟨c,hc⟩ := filtered_code (on_side_pr s) Primrec.fst project_pr
  apply via_index
  refine ⟨special c,(special_pr.comp (Primrec.const c) Primrec.id).to_comp,?_⟩
  intro e
  apply exists_congr
  intro n
  apply not_congr
  constructor
  · rintro ⟨u,hu,ha⟩
    let t := u.map (liftBit s)
    refine ⟨t,?_,?_⟩
    · rw [special_stop]
      apply (hc (e,n,t)).mpr
      constructor
      · intro a h
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
        rfl
      · have k : t.map projectBit = u := by
          simp [t,List.map_map,Function.comp_def,liftBit,projectBit]
        simpa only [k] using hu
    · intro a h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact ha b hb
  · rintro ⟨t,ht,ha⟩
    rw [special_stop] at ht
    obtain ⟨h,k⟩ := (hc (e,n,t)).mp ht
    refine ⟨t.map projectBit,k,?_⟩
    intro a hmem
    obtain ⟨⟨⟨r,b⟩,v⟩,hb,rfl⟩ := List.mem_map.mp hmem
    have eq : r = s := h _ hb
    subst r
    exact ha _ hb

end

end OMA.S_mo_359681

open OMA.S_mo_359681
open scoped Computability

theorem OMA.solution : type_of% @OMA.S_mo_359681.main := by
  have h := select_listing
  obtain ⟨F,c⟩ := construct_chain standard_form h
  obtain ⟨G,g⟩ := c.realized
  have code := coding h c g
  have upper := jump_bound standard_form h c g
  have lower (s : Bool) : numbers W ≤ᵀ numbers (jumpTwo (side G s)) := by
    have eq : finiteRow G s = W := funext fun n => propext (code s n)
    rw [← eq]
    exact lower_side G s
  exact ⟨G,code,⟨upper,(lower false).trans (upper_side G false)⟩,
    fun s => ⟨(upper_side G s).trans upper,lower s⟩,fun s => third s (code s),
    fun X => ⟨fun z => nothing_extra h c g X z.1 z.2,
      fun hx => ⟨all_data h c g X hx false,all_data h c g X hx true⟩⟩⟩
