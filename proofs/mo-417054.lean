import OMAStatements.S_mo_417054
/- Proof outline.
At stage i, truth(j,f) holds precisely for j < i and a true sentence
of stage j. All stages have the same carrier and the same syntax codes.
Cutting down truth by below(-,b) therefore recovers the structure at b.

We pass to a small hull of terms in integer-indexed indiscernibles.
ER supplies compatible colours for every finite window. The colours
record equality and, crucially, the exact shape and parameter mask of
each code. Thus the hull has no extra formulas (theorem codes).
Skolem operations give transfer for all first-order formulas.
Shifting the indices identifies the two consecutive models, so the
inverse shift transports the cut and its truth structure into one model.
-/

namespace ER

/-- Terms for taking the least point above a family with a specified colour table. -/
inductive Tree (I C : Type) [LinearOrder I] where
  | node (i : I) (p : List {a : I // a < i} → C)
      (s : {a : I // a < i} → Tree I C) : Tree I C

variable {I C J : Type} [LinearOrder I] [LinearOrder J] [WellFoundedLT J]

def request (c : List J → C) {D : Type} (s : D → J) (p : List D → C) : Set J :=
  {z | (∀ a, s a < z) ∧ ∀ l, c (z :: l.map s) = p l}

noncomputable def choosePoint (d : J) (S : Set J) : J := by
  classical
  exact if h : S.Nonempty then wellFounded_lt.min S h else d

theorem choosePoint_spec (d : J) (S : Set J) (b : J) (hb : b ∈ S) :
    choosePoint d S ∈ S ∧ choosePoint d S ≤ b := by
  classical
  unfold choosePoint
  rw [dif_pos (show S.Nonempty from ⟨b, hb⟩)]
  exact ⟨wellFounded_lt.min_mem S _, le_of_not_gt (wellFounded_lt.not_lt_min S hb)⟩

noncomputable def eval (c : List J → C) (d : J) : Tree I C → J :=
  Tree.rec (motive := fun _ => J) (fun _ p _ r => choosePoint d (request c r p))

omit [LinearOrder J] [WellFoundedLT J] in
theorem lift_list (f : I → J) (i : I) (l : List I) (h : ∀ a ∈ l, a < i) :
    ∃ u : List {a : I // a < i}, u.map (fun a => f a.val) = l.map f := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨u, hu⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨⟨a, h a (by simp)⟩ :: u, congrArg (List.cons (f a)) hu⟩

theorem build [WellFoundedLT I] (c : List J → C) (d b : J)
    (miss : ∀ t : Tree I C, eval c d t ≠ b) :
    ∃ f : I → J, StrictMono f ∧ ∀ (l : List I) (x y : I),
      (∀ a ∈ l, a < x) → (∀ a ∈ l, a < y) →
      c (f x :: l.map f) = c (f y :: l.map f) := by
  let F (i : I) (r : ∀ a : I, a < i → Tree I C) : Tree I C :=
    let s := fun a : {a : I // a < i} => r a.val a.property
    Tree.node i (fun l => c (b :: l.map (fun a => eval c d (s a)))) s
  let t : I → Tree I C := wellFounded_lt.fix (C := fun _ => Tree I C) F
  let f (i : I) := eval c d (t i)
  let s (i : I) := fun a : {a : I // a < i} => f a.val
  let S (i : I) := request c (s i) (fun l => c (b :: l.map (s i)))
  have he (i : I) : f i = choosePoint d (S i) := by
    have ht : t i = F i (fun a _ => t a) := WellFounded.fix_eq _ _ _
    change eval c d (t i) = _
    rw [ht]
    rfl
  have hp (i : I) : f i < b ∧ f i ∈ S i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hb : b ∈ S i := ⟨fun a => (ih a.val a.property).1, fun _ => rfl⟩
      have hd := choosePoint_spec d (S i) b hb
      rw [← he i] at hd
      exact ⟨lt_of_le_of_ne hd.2 (miss (t i)), hd.1⟩
  have eq (l : List I) (i : I) (h : ∀ a ∈ l, a < i) :
      c (f i :: l.map f) = c (b :: l.map f) := by
    obtain ⟨u, hu⟩ := lift_list f i l h
    rw [← hu]
    exact (hp i).2.2 u
  exact ⟨f, fun {a i} h => (hp i).2.1 ⟨a, h⟩,
    fun l x y hx hy => (eq l x hx).trans (eq l y hy).symm⟩

theorem step (I C : Type) [LinearOrder I] [WellFoundedLT I] :
    ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J),
      ∀ (c : List J → C), ∃ f : I → J, StrictMono f ∧ ∀ (l : List I) (x y : I),
      (∀ a ∈ l, a < x) → (∀ a ∈ l, a < y) →
      c (f x :: l.map f) = c (f y :: l.map f) := by
  classical
  obtain ⟨o, w⟩ := exists_wellFoundedLT (Set (Tree I C))
  refine ⟨Set (Tree I C), o, w, ?_⟩
  intro c
  have hn := Function.cantor_surjective (eval (I := I) c ∅)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  exact build c ∅ b hb

end ER
namespace ER
open Ordinal Order

theorem desc_map {A B : Type*} [LinearOrder A] [LinearOrder B] {f : A → B}
    (hf : StrictMono f) {l : List A} (hl : l.Pairwise (· > ·)) :
    (l.map f).Pairwise (· > ·) :=
  hl.map f (fun _ _ h => hf h)

theorem embedBound (A : Type) [LinearOrder A] [WellFoundedLT A]
    (o : Ordinal.{0}) (h : typeLT A ≤ o) :
    ∃ f : A → o.ToType, StrictMono f := by
  refine ⟨fun a => Ordinal.ToType.mk ⟨typein LT.lt a,
    lt_of_lt_of_le (typein_lt_type LT.lt a) h⟩, ?_⟩
  intro x y hxy
  apply Ordinal.ToType.mk.strictMono
  exact (typein_lt_typein (α := A) LT.lt (a := x) (b := y)).mpr hxy

theorem fixedArity (I C : Type) [LinearOrder I] [WellFoundedLT I] (n : ℕ) :
    ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J),
      ∀ c : List J → C, ∃ (f : I → J) (d : C), StrictMono f ∧
        ∀ l : List I, l.Pairwise (· > ·) → l.length = n → c (l.map f) = d := by
  induction n with
  | zero =>
    refine ⟨I, inferInstance, inferInstance, fun c => ⟨id, c [], strictMono_id, ?_⟩⟩
    intro l _ hl
    rw [List.length_eq_zero_iff.mp hl]
    rfl
  | succ n ih =>
    obtain ⟨K, lo, wf, hyp⟩ := ih
    let o := Order.succ (typeLT K)
    let b : o.ToType := Ordinal.ToType.mk ⟨typeLT K, lt_succ (typeLT K)⟩
    let e : K → o.ToType := fun x => Ordinal.ToType.mk
      ⟨typein LT.lt x, (typein_lt_type LT.lt x).trans (lt_succ (typeLT K))⟩
    have em : StrictMono e := by
      intro x y h
      unfold e
      apply Ordinal.ToType.mk.strictMono
      exact (typein_lt_typein (α := K) LT.lt (a := x) (b := y)).mpr h
    have eb (x : K) : e x < b := by
      unfold e b
      apply Ordinal.ToType.mk.strictMono
      exact typein_lt_type LT.lt x
    obtain ⟨J, jo, jw, st⟩ := step o.ToType C
    refine ⟨J, jo, jw, ?_⟩
    intro c
    obtain ⟨g, gm, hg⟩ := st c
    obtain ⟨f, d, fm, hf⟩ := hyp (fun l => c (g b :: (l.map e).map g))
    refine ⟨g ∘ e ∘ f, d, gm.comp (em.comp fm), ?_⟩
    rintro (_ | ⟨x, l⟩) hl hn
    · simp at hn
    obtain ⟨hx, hl'⟩ := List.pairwise_cons.mp hl
    have h := hg ((l.map f).map e) (e (f x)) b
    have he := h (by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact em (fm (hx v hv))) (by
      intro a ha
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      exact eb u)
    simpa only [List.map_cons, List.map_map, Function.comp_apply, Function.comp_assoc]
      using he.trans (hf l hl' (by simpa using hn))

variable {C : Type} (c : List Ordinal.{0} → C)

def realizes (A : Type) [LinearOrder A] (n : ℕ) (p : ℕ → C) : Prop :=
  ∃ f : A → Ordinal.{0}, StrictMono f ∧
    ∀ l : List A, l.Pairwise (· > ·) → l.length ≤ n → c (l.map f) = p l.length

def good (n : ℕ) (p : ℕ → C) : Prop :=
  ∀ o : Ordinal.{0}, realizes c o.ToType n p

theorem arbitrary {n : ℕ} {p : ℕ → C} (hp : good c n p)
    (A : Type) [LinearOrder A] [WellFoundedLT A] : realizes c A n p := by
  obtain ⟨e, em⟩ := embedBound A (typeLT A) le_rfl
  obtain ⟨g, gm, hg⟩ := hp (typeLT A)
  refine ⟨g ∘ e, gm.comp em, fun l hl hn => ?_⟩
  simpa only [List.length_map, List.map_map] using
    hg (l.map e) (desc_map em hl) (by simpa using hn)

theorem extendGood {n : ℕ} {p : ℕ → C} (hp : good c n p) :
    ∃ d : C, good c (n+1) (Function.update p (n+1) d) := by
  classical
  by_contra h
  unfold good at h
  push Not at h
  choose b hb using h
  let o := ⨆ d, b d
  obtain ⟨J, jo, jw, hyp⟩ := fixedArity o.ToType C (n+1)
  obtain ⟨g, gm, hg⟩ := arbitrary c hp J
  obtain ⟨f, d, fm, hf⟩ := hyp (fun l => c (l.map g))
  obtain ⟨e, em⟩ := embedBound (b d).ToType o (by
    rw [type_toType]
    exact Ordinal.le_iSup b d)
  apply hb d
  refine ⟨g ∘ f ∘ e, gm.comp (fm.comp em), fun l hl hn => ?_⟩
  by_cases he : l.length = n+1
  · rw [he, Function.update_self]
    simpa only [List.map_map, Function.comp_assoc] using
      hf (l.map e) (desc_map em hl) (by simpa using he)
  · rw [Function.update_of_ne he]
    simpa only [List.length_map, List.map_map] using
      hg (l.map (f ∘ e)) (desc_map (fm.comp em) hl) (by simp only [List.length_map]; omega)

theorem homogeneous :
    ∃ p : ℕ → C, ∀ n : ℕ, ∃ f : ℕ → Ordinal.{0}, StrictMono f ∧
      ∀ l : List ℕ, l.Pairwise (· > ·) → l.length ≤ n → c (l.map f) = p l.length := by
  classical
  let P (n : ℕ) := {p : ℕ → C // good c n p}
  have init : good c 0 (fun _ => c []) := by
    intro o
    refine ⟨fun x => typein LT.lt x, fun {_ _} h => (typein_lt_typein LT.lt).mpr h, ?_⟩
    intro l _ hn
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)]
    rfl
  let d (n : ℕ) (p : P n) := (extendGood c p.property).choose
  let q : ∀ n, P n := Nat.rec (motive := P) ⟨_, init⟩ (fun n p =>
    ⟨Function.update p.val (n+1) (d n p), (extendGood c p.property).choose_spec⟩)
  have eq (k n : ℕ) (h : k ≤ n) : (q n).val k = (q k).val k := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      change Function.update (q n).val (n+1) (d n (q n)) k = _
      rw [Function.update_of_ne (by omega : k ≠ n+1)]
      exact ih
  refine ⟨fun k => (q k).val k, fun n => ?_⟩
  obtain ⟨f, fm, hf⟩ := arbitrary c (q n).property ℕ
  exact ⟨f, fm, fun l hl hn => (hf l hl hn).trans (eq _ _ hn)⟩

end ER
namespace EM
open Filter

abbrev Ω := ℤ → Ordinal.{0}

def shift (w : Ω) : Ω := fun i => w (i + 1)

def LocalFn {D : Type 1} (f : Ω → D) : Prop :=
  ∃ n : ℕ, ∀ w v : Ω, (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → w i = v i) → f w = f v

/-- Sample a descending list in reverse order about its midpoint. -/
private def readWindow (r : ℕ) (l : List Ordinal.{0}) : Ω :=
  fun i => (l[((r : ℤ) - i).toNat]?).getD 0

theorem getFilter {T C : Type} (g : T → Ω → C)
    (hg : ∀ t, ∃ n : ℕ, ∀ w v : Ω,
      (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → w i = v i) → g t w = g t v) :
    ∃ F : Filter Ω, F.NeBot ∧ (∀ᶠ w in F, w 0 < w 1) ∧
      ∀ t, ∃ c, (∀ᶠ w in F, g t w = c) ∧ (∀ᶠ w in F, g t (shift w) = c) := by
  choose r hr using hg
  let color := fun (l : List Ordinal.{0}) (t : T) => g t (readWindow (r t) l)
  obtain ⟨p, hp⟩ := ER.homogeneous color
  choose f hf hcol using hp
  let sample : ℕ → Ω := fun n i => f (2*n+1) ((n : ℤ) + i).toNat
  refine ⟨Filter.map sample atTop, inferInstance, ?_, ?_⟩
  · apply eventually_map.mpr
    exact Eventually.of_forall fun n => hf (2*n+1)
      (show ((n : ℤ) + 0).toNat < ((n : ℤ) + 1).toNat by omega)
  intro t
  have stable (k : ℕ) :
      ∀ᶠ w in Filter.map sample atTop, g t (fun i => w (i + k)) = p (2*r t+1) t := by
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop (r t)] with n hn
    let l := List.ofFn (fun j : Fin (2*r t+1) => n + k + r t - j.val)
    have hlen : l.length = 2*r t+1 := List.length_ofFn
    have hd : l.Pairwise (· > ·) := by
      apply List.pairwise_ofFn.mpr
      intro i j hij
      change i.val < j.val at hij
      change n + k + r t - j.val < n + k + r t - i.val
      omega
    have he := congrFun (hcol (2*n+1) l hd (by omega)) t
    rw [hlen] at he
    refine Eq.trans (hr t _ (readWindow (r t) (l.map (f (2*n+1)))) ?_) he
    intro i hi hi'
    have hj : ((r t : ℤ) - i).toNat < (l.map (f (2*n+1))).length := by
      rw [List.length_map, hlen]
      omega
    unfold readWindow
    rw [List.getElem?_eq_getElem hj, List.getElem_map]
    simp only [l, List.getElem_ofFn, Option.getD_some, sample]
    congr 1
    omega
  exact ⟨p (2*r t+1) t, by simpa using stable 0, by have h := stable 1; simp only [Nat.cast_one] at h; exact h⟩

end EM
namespace EM
open Filter

structure Hull (B : Type 1) (O C : Type) (ar : O → Type)
    (op : (o : O) → (ar o → B) → B) (gen : Ordinal.{0} → B) (test : B → C) where
  A : Type
  F : Filter Ω
  ne : F.NeBot
  lt : ∀ᶠ w in F, w 0 < w 1
  ev : A → Ω → B
  eq : ∀ a b, (∀ᶠ w in F, ev a w = ev b w) ↔ a = b
  dec : ∀ a b, ∀ᶠ w in F, (ev a w = ev b w ↔ a = b)
  const : ∀ a, ∃ c, (∀ᶠ w in F, test (ev a w) = c) ∧ (∀ᶠ w in F, test (ev a (shift w)) = c)
  idx : ∀ i : ℤ, ∃ a, ∀ᶠ w in F, ev a w = gen (w i)
  closed : ∀ o (v : ar o → A), ∃ a, ∀ᶠ w in F, ev a w = op o (fun i => ev (v i) w)
  s : A ≃ A
  se : ∀ a, ∀ᶠ w in F, ev (s a) w = ev a (shift w)
  stable : ∀ o (v : ar o → A) a, (∀ᶠ w in F, ev a w = op o (fun i => ev (v i) w)) →
    ∀ᶠ w in F, ev a (shift w) = op o (fun i => ev (v i) (shift w))
  si : ∀ i : ℤ, ∀ a, (∀ᶠ w in F, ev a w = gen (w i)) →
    ∀ᶠ w in F, ev a (shift w) = gen (shift w i)

inductive Expr {O : Type} (ar : O → Type) : Type where
  | index (i : ℤ)
  | app (o : O) (v : ar o → Expr ar)
  | slide (k : ℤ) (t : Expr ar)

section
variable {B : Type 1} {O C : Type} {ar : O → Type}
    (op : (o : O) → (ar o → B) → B) (gen : Ordinal.{0} → B)

noncomputable def evaluate : Expr ar → Ω → B :=
  Expr.rec (motive := fun _ => Ω → B)
    (fun i w => gen (w i))
    (fun o _ r w => op o (fun i => r i w))
    (fun k _ r w => r (fun i => w (i+k)))

theorem evalLocal [∀ o, Finite (ar o)] (t : Expr ar) : LocalFn (evaluate op gen t) := by
  induction t with
  | index i =>
    refine ⟨i.natAbs, fun w v h => congrArg gen (h i (by omega) (by omega))⟩
  | app o v ih =>
    unfold LocalFn at ih
    choose n hn using ih
    obtain ⟨N, hN⟩ := Finite.bddAbove_range n
    refine ⟨N, ?_⟩
    intro w u hw
    change op o (fun i => evaluate op gen (v i) w) = op o (fun i => evaluate op gen (v i) u)
    apply congrArg (op o)
    funext i
    have hi : n i ≤ N := hN (Set.mem_range_self i)
    exact hn i w u fun j hj hj' => hw j (by omega) (by omega)
  | slide k t ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + k.natAbs, ?_⟩
    intro w u hw
    exact hn (fun i => w (i+k)) (fun i => u (i+k)) fun j hj hj' =>
      hw (j+k) (by omega) (by omega)

end

theorem build {B : Type 1} {O C : Type} (ar : O → Type) [∀ o, Finite (ar o)]
    (op : (o : O) → (ar o → B) → B) (gen : Ordinal.{0} → B) (test : B → C) :
    Nonempty (Hull B O C ar op gen test) := by
  classical
  let E := evaluate op gen
  let g := fun (t : Expr ar × Expr ar) (w : Ω) =>
    (test (E t.1 w), E t.1 w = E t.2 w)
  have hg (t : Expr ar × Expr ar) : ∃ n : ℕ, ∀ w v : Ω,
      (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → w i = v i) → g t w = g t v := by
    obtain ⟨n, hn⟩ := evalLocal op gen t.1
    obtain ⟨m, hm⟩ := evalLocal op gen t.2
    refine ⟨n + m, ?_⟩
    intro w v h
    have h1 : E t.1 w = E t.1 v := hn w v fun i hi hi' => h i (by omega) (by omega)
    have h2 : E t.2 w = E t.2 v := hm w v fun i hi hi' => h i (by omega) (by omega)
    unfold g
    rw [h1, h2]
  obtain ⟨F, hn, lt, hF⟩ := getFilter g hg
  let _ : F.NeBot := hn
  let R : Setoid (Expr ar) :=
    { r := fun a b => ∀ᶠ w in F, E a w = E b w
      iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
        fun {_ _} h => h.mono fun _ e => e.symm,
        fun {_ _ _} h k => (h.and k).mono fun _ e => e.1.trans e.2⟩ }
  have both (x y : Expr ar) :
      (∀ᶠ w in F, (E x w = E y w ↔ R.r x y)) ∧
      (∀ᶠ w in F, (E x (shift w) = E y (shift w) ↔ R.r x y)) := by
    obtain ⟨⟨c, p⟩, hx, hy⟩ := hF (x,y)
    have hp : p ↔ R.r x y := by
      constructor
      · intro h
        exact hx.mono fun _ e => (Iff.of_eq (congrArg Prod.snd e)).mpr h
      · intro h
        change ∀ᶠ w in F, E x w = E y w at h
        obtain ⟨w, hw, he⟩ := (hx.and h).exists
        exact (Iff.of_eq (congrArg Prod.snd hw)).mp he
    exact ⟨hx.mono fun _ e => (Iff.of_eq (congrArg Prod.snd e)).trans hp,
      hy.mono fun _ e => (Iff.of_eq (congrArg Prod.snd e)).trans hp⟩
  have stab (x y : Expr ar) : (∀ᶠ w in F, E x (shift w) = E y (shift w)) ↔ R.r x y := by
    constructor
    · intro h
      obtain ⟨w, he, hw⟩ := (h.and (both x y).2).exists
      exact hw.mp he
    · exact fun h => (both x y).2.mono fun _ hw => hw.mpr h
  let A := Quotient R
  let ev : A → Ω → B := fun a => E a.out
  let mk : Expr ar → A := Quotient.mk R
  have rep (x : Expr ar) : ∀ᶠ w in F, ev (mk x) w = E x w := Quotient.mk_out (s := R) x
  have eq (a b : A) : R.r a.out b.out ↔ a = b := by
    constructor
    · intro h
      exact (Quotient.out_eq a).symm.trans ((Quotient.sound h).trans (Quotient.out_eq b))
    · rintro rfl
      exact R.refl _
  let s : A → A := fun a => mk (.slide 1 a.out)
  have se (a : A) : ∀ᶠ w in F, ev (s a) w = ev a (shift w) := rep (.slide 1 a.out)
  have inj : Function.Injective s := by
    intro a b h
    apply (eq a b).mp
    apply (stab a.out b.out).mp
    filter_upwards [se a, se b] with w ha hb
    exact ha.symm.trans ((congrArg (fun u => ev u w) h).trans hb)
  have surj : Function.Surjective s := by
    intro a
    let x := Expr.slide (-1) a.out
    refine ⟨mk x, (eq _ _).mp ?_⟩
    have hx := (stab (mk x).out x).mpr (rep x)
    change ∀ᶠ w in F, ev (s (mk x)) w = ev a w
    filter_upwards [se (mk x), hx] with w hw he
    refine hw.trans (he.trans ?_)
    change E a.out (fun i => w (i + (-1) + 1)) = E a.out w
    simp
  refine ⟨{ A := A, F := F, ne := hn, lt := lt, ev := ev, eq := eq,
            dec := ?_, const := ?_, idx := ?_, closed := ?_,
            s := Equiv.ofBijective s ⟨inj, surj⟩, se := se, stable := ?_, si := ?_ }⟩
  · intro a b
    exact (both a.out b.out).1.mono fun _ he => he.trans (eq a b)
  · intro a
    obtain ⟨c, h, h'⟩ := hF (a.out, a.out)
    exact ⟨c.1, h.mono fun _ e => congrArg Prod.fst e, h'.mono fun _ e => congrArg Prod.fst e⟩
  · exact fun i => ⟨mk (.index i), rep (.index i)⟩
  · intro o v
    let x := Expr.app o (fun i => (v i).out)
    exact ⟨mk x, rep x⟩
  · intro o v a h
    exact (stab a.out (.app o (fun i => (v i).out))).mpr h
  · intro i a h
    exact (stab a.out (.index i)).mpr h

end EM
namespace OMA.S_mo_417054
namespace Tower
def mapF {A : Type} {D : Type 1} (e : A → D) (f : Formula A) : Formula D :=
  ⟨f.1, fun i => (f.2 i).map e⟩

instance finiteSlot {n} (p : Shape n) : Finite (Slot p) := by
  induction p <;> simp only [Slot] <;> infer_instance

inductive D where
  | idx (a : Ordinal.{0})
  | code (p : Shape 0) (v : Slot p → Option D)

def enc (f : Formula D) := D.code f.1 f.2

theorem injEnc : Function.Injective enc := by
  rintro ⟨p,v⟩ ⟨q,u⟩ h
  simp only [enc, D.code.injEq] at h
  exact Sigma.ext h.1 h.2

end Tower

namespace Tower
open Filter EM
noncomputable section
open scoped Classical
instance : Inhabited D := ⟨.idx 0⟩

def lower (x y : D) := ∃ i j, x = D.idx i ∧ y = D.idx j ∧ i < j

def layer (i : Ordinal.{0}) (prev : ∀ j : Ordinal.{0}, j < i → Str D) :
    Str D
  | .below, v => lower (v 0) (v 1)
  | .form, v => ∃ f, v 0 = enc f
  | .sub, v => ∃ f, v 0 = enc f ∧ v 2 = enc (substX f (v 1))
  | .truth, v => ∃ j, ∃ h : j < i, v 0 = D.idx j ∧
      ∃ f, v 1 = enc f ∧ TrueSentence (prev j h) f

def model : Ordinal.{0} → Str D := wellFounded_lt.fix layer

theorem unfoldM (i : Ordinal.{0}) : model i = layer i (fun j _ => model j) :=
  WellFounded.fix_eq _ _ _

def test : D → Prop × Option (Σ p : Shape 0, Slot p → Bool)
  | .idx i => (i = 0, none)
  | .code p v => (False, some ⟨p, fun i => (v i).isSome⟩)

def proj (p : Shape 0) (i : Slot p) (d : D) : D :=
  if h : ∃ v, d = D.code p v then (h.choose i).getD (.idx 0) else .idx 0

theorem proj_code (p : Shape 0) (i : Slot p) (v : Slot p → Option D) :
    proj p i (.code p v) = (v i).getD (.idx 0) := by
  have h : ∃ u, D.code p v = D.code p u := ⟨_, rfl⟩
  rw [proj, dif_pos h, ← eq_of_heq (D.code.inj h.choose_spec).2]

inductive Op where
 | checkR (r : Rel)
 | wit (n : ℕ) (p : Shape (n+1))
 | make (p : Shape 0) (m : Slot p → Bool)
 | get (p : Shape 0) (i : Slot p)

abbrev inputs : Op → Type
 | .checkR r => Option (Fin (ar r))
 | .wit n p => Option (Slot p ⊕ Fin n)
 | .make p _ => Slot p
 | .get _ _ => Unit

instance : ∀ o, Finite (inputs o) := by intro o; cases o <;> simp only [inputs] <;> infer_instance

def rankD : D → Ordinal.{0}
 | .idx i => i
 | .code _ _ => 0

def op : (o : Op) → (inputs o → D) → D
 | .checkR r, v => if model (rankD (v none)) r (fun i => v (some i)) then .idx 0 else .idx 1
 | .wit _n p, v => Classical.epsilon fun a =>
    Sat (model (rankD (v none))) p (fun i => v (some (.inl i)))
      (Fin.cons a (fun i => v (some (.inr i))))
 | .make p m, v => .code p (fun i => if m i then some (v i) else none)
 | .get p i, v => proj p i (v ())

abbrev H := Hull D Op _ inputs op D.idx test

end
end Tower
namespace Tower
open Filter

variable {A : Type} {D W : Type 1}

private theorem fill_map (e : A → D) {n : ℕ} {r : Option Rel}
    (t : Fin (args r) → Option (Fin n)) (v : {i // t i = none} → A) (b : Fin n → A) :
    fill t (e ∘ v) (e ∘ b) = e ∘ fill t v b := by
  funext i
  simp only [Function.comp_apply, fill]
  split <;> rfl

private theorem true_fixed {B : Type*} (R : Str B) (p : Shape 0)
    (u : Slot p → Option B) (v : Slot p → B) (h : ∀ i, u i = some (v i)) :
    TrueSentence R ⟨p, u⟩ ↔ Sat R p v Fin.elim0 := by
  constructor
  · rintro ⟨v', h', hs⟩
    have hv : v' = v := funext fun i => Option.some.inj ((h' i).symm.trans (h i))
    subst v'
    exact hs
  · exact fun hs => ⟨v, h, hs⟩

theorem transfer (F : Filter W) [F.NeBot] (ev : W → A → D) (R : Str A) (S : W → Str D)
    (he : ∀ a b, ∀ᶠ w in F, ev w a = ev w b ↔ a = b)
    (hr : ∀ r (v : Fin (ar r) → A), ∀ᶠ w in F, S w r (ev w ∘ v) ↔ R r v)
    (hw : ∀ (n : ℕ) (p : Shape (n+1)) (v : Slot p → A) (b : Fin n → A),
      ∃ a, ∀ᶠ w in F, (∃ d, Sat (S w) p (ev w ∘ v) (Fin.cons d (ev w ∘ b))) →
        Sat (S w) p (ev w ∘ v) (Fin.cons (ev w a) (ev w ∘ b)))
    (f : Formula A) :
    ∀ᶠ w in F, TrueSentence (S w) (mapF (ev w) f) ↔ TrueSentence R f := by
  have atom (r : Option Rel) (v : Fin (args r) → A) :
      ∀ᶠ w in F, atomVal (S w) r (ev w ∘ v) ↔ atomVal R r v := by
    cases r with
    | none => exact he (v (0 : Fin 2)) (v (1 : Fin 2))
    | some r => exact hr r v
  have sat {n : ℕ} (p : Shape n) (v : Slot p → A) (b : Fin n → A) :
      ∀ᶠ w in F, Sat (S w) p (ev w ∘ v) (ev w ∘ b) ↔ Sat R p v b := by
    induction p with
    | atom r t =>
      filter_upwards [atom r (fill t v b)] with w h
      exact (Iff.of_eq (congrArg (atomVal (S w) r) (fill_map (ev w) t v b))).trans h
    | neg p ih =>
      filter_upwards [ih v b] with w h
      exact not_congr h
    | conj p q ih jh =>
      filter_upwards [ih (fun i => v (.inl i)) b, jh (fun i => v (.inr i)) b] with w h k
      exact and_congr h k
    | @ex n p ih =>
      by_cases h : ∃ a, Sat R p v (Fin.cons a b)
      · obtain ⟨a, ha⟩ := h
        filter_upwards [ih v (Fin.cons a b)] with w hs
        rw [Fin.comp_cons] at hs
        exact ⟨fun _ => ⟨a, ha⟩, fun _ => ⟨ev w a, hs.mpr ha⟩⟩
      · obtain ⟨a, ha⟩ := hw n p v b
        filter_upwards [ha, ih v (Fin.cons a b)] with w hw' hs
        rw [Fin.comp_cons] at hs
        exact ⟨fun hx => ⟨a, hs.mp (hw' hx)⟩, fun hx => (h hx).elim⟩
  obtain ⟨p, u⟩ := f
  by_cases h : ∀ i, ∃ a, u i = some a
  · choose v hv using h
    filter_upwards [sat p v Fin.elim0] with w hs
    have hv' (i : Slot p) : (u i).map (ev w) = some ((ev w ∘ v) i) := by rw [hv]; rfl
    have hz : ev w ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hz] at hs
    exact (true_fixed (S w) p _ _ hv').trans (hs.trans (true_fixed R p u v hv).symm)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hu : u i = none := by
      cases e : u i with
      | none => rfl
      | some a => exact (hi a e).elim
    apply Eventually.of_forall
    intro w
    constructor
    · rintro ⟨v, hv, _⟩
      have hv' : (u i).map (ev w) = some (v i) := hv i
      rw [hu] at hv'
      contradiction
    · rintro ⟨v, hv, _⟩
      exact (hi (v i) (hv i)).elim

end Tower
namespace Tower
open EM Filter

theorem reflectMap (M : H) (f g : Formula M.A)
    (h : ∀ᶠ w in M.F, mapF (fun a => M.ev a w) f = mapF (fun a => M.ev a w) g) :
    f = g := by
  let _ := M.ne
  obtain ⟨p, u⟩ := f
  obtain ⟨q, v⟩ := g
  obtain ⟨w, hw⟩ := h.exists
  have hp : p = q := congrArg Sigma.fst hw
  subst q
  suffices u = v by rw [this]
  funext i
  have hi : ∀ᶠ z in M.F, (u i).map (fun a => M.ev a z) = (v i).map (fun a => M.ev a z) :=
    h.mono fun _ hz => congrFun (eq_of_heq (Sigma.mk.inj hz).2) i
  cases hu : u i <;> cases hv : v i
  · rfl
  · obtain ⟨z, hz⟩ := hi.exists
    simp [hu, hv] at hz
  · obtain ⟨z, hz⟩ := hi.exists
    simp [hu, hv] at hz
  · apply congrArg some
    apply (M.eq _ _).mp
    filter_upwards [hi] with z hz
    simpa [hu, hv] using hz

theorem codes (M : H) (a0 : M.A) :
    ∃ e : Formula M.A → M.A, Function.Injective e ∧
      (∀ f, ∀ᶠ w in M.F, M.ev (e f) w = enc (mapF (fun a => M.ev a w) f)) ∧
      (∀ y, (∀ᶠ w in M.F, ∃ f, M.ev y w = enc f) → ∃ f, e f = y) := by
  let _ := M.ne
  have make (f : Formula M.A) :
      ∃ a, ∀ᶠ w in M.F, M.ev a w = enc (mapF (fun b => M.ev b w) f) := by
    obtain ⟨p, v⟩ := f
    obtain ⟨a, ha⟩ := M.closed (.make p (fun i => (v i).isSome)) (fun i => (v i).getD a0)
    refine ⟨a, ?_⟩
    filter_upwards [ha] with w hw
    rw [hw]
    simp only [op, enc, mapF]
    apply congrArg (D.code p)
    funext i
    cases v i <;> rfl
  choose e he using make
  refine ⟨e, ?_, he, ?_⟩
  · intro f g h
    apply reflectMap M
    filter_upwards [he f, he g] with w hf hg
    exact injEnc (hf.symm.trans ((congrArg (fun a => M.ev a w) h).trans hg))
  intro y hy
  obtain ⟨c, hc, _⟩ := M.const y
  obtain ⟨w, ⟨⟨p,v⟩, hw⟩, ht⟩ := (hy.and hc).exists
  rw [hw] at ht
  have get (i : Slot p) : ∃ a, ∀ᶠ z in M.F, M.ev a z = proj p i (M.ev y z) :=
    M.closed (.get p i) (fun _ => y)
  choose a ha using get
  let f : Formula M.A := ⟨p, fun i => if (v i).isSome then some (a i) else none⟩
  refine ⟨f, (M.eq _ _).mp ?_⟩
  filter_upwards [he f, hy, hc, eventually_all.mpr ha] with z hz hform htest hproj
  obtain ⟨⟨q,u⟩, hu⟩ := hform
  rw [hu] at htest
  have heq := congrArg Prod.snd (htest.trans ht.symm)
  simp only [enc, test, Option.some.injEq, Sigma.mk.injEq] at heq
  obtain ⟨hp, hm⟩ := heq
  subst q
  rw [hz, hu]
  apply congrArg (D.code _)
  funext i
  have hi : M.ev (a i) z = (u i).getD (.idx 0) :=
    (hproj i).trans ((congrArg (proj p i) hu).trans (proj_code p i u))
  have mask : (u i).isSome = (v i).isSome := congrFun (eq_of_heq hm) i
  change (if (v i).isSome then some (a i) else none).map (fun b => M.ev b z) = u i
  rw [← mask]
  cases h : u i <;> simp [h] at hi ⊢
  exact hi

end Tower
namespace Tower
open EM Filter
noncomputable section
open scoped Classical

variable (M : H)
abbrev E (w : Ω) (a : M.A) := M.ev a w

def smallR : Str M.A := fun r v => ∀ᶠ w in M.F, model (w 0) r (E M w ∘ v)

theorem readR (i : Ordinal.{0}) (r : Rel) (v : Fin (ar r) → D) :
    (test (op (.checkR r) (fun j => Option.elim j (D.idx i) v))).1 ↔ model i r v := by
  simp only [op, rankD, Option.elim]
  by_cases h : model i r v <;> simp [h, test]

theorem bothR (r : Rel) (v : Fin (ar r) → M.A) :
    (∀ᶠ w in M.F, model (w 0) r (E M w ∘ v) ↔ smallR M r v) ∧
    (∀ᶠ w in M.F, model (w 1) r (E M w ∘ M.s ∘ v) ↔ smallR M r v) := by
  have := M.ne
  obtain ⟨b,hb⟩ := M.idx 0
  let u : inputs (.checkR r) → M.A := fun j => Option.elim j b v
  obtain ⟨a,ha⟩ := M.closed (.checkR r) u
  obtain ⟨c,hc,hd⟩ := M.const a
  have aux (w : Ω) (h : M.ev a w = op (.checkR r) (fun i => M.ev (u i) w))
      (k : M.ev b w = D.idx (w 0)) (l : test (M.ev a w) = c) :
      model (w 0) r (E M w ∘ v) ↔ c.1 := by
    have he : (fun i => M.ev (u i) w) =
        (fun j => Option.elim j (D.idx (w 0)) (E M w ∘ v)) := by
      funext i; cases i
      · exact k
      · rfl
    rw [h,he] at l
    exact (readR _ _ _).symm.trans (Iff.of_eq (congrArg Prod.fst l))
  have h0 : ∀ᶠ w in M.F, model (w 0) r (E M w ∘ v) ↔ c.1 := by
    filter_upwards [ha,hb,hc] with w h k l using aux w h k l
  have eqc : smallR M r v ↔ c.1 := by
    constructor
    · intro h
      obtain ⟨_,e,t⟩ := (h0.and h).exists
      exact e.mp t
    · exact fun h => h0.mono fun _ e => e.mpr h
  refine ⟨h0.mono fun _ e => e.trans eqc.symm, ?_⟩
  have hs : ∀ᶠ w in M.F, ∀ i, M.ev (M.s (v i)) w = M.ev (v i) (shift w) :=
    eventually_all.mpr fun i => M.se _
  filter_upwards [M.stable _ _ _ ha,M.si _ _ hb,hd,hs] with w h k l s
  have he : E M w ∘ M.s ∘ v = E M (shift w) ∘ v := funext s
  rw [he]
  exact (aux (shift w) h k l).trans eqc.symm

theorem upper (r : Rel) (v : Fin (ar r) → M.A) :
    ∀ᶠ w in M.F, model (w 1) r (E M w ∘ v) ↔ smallR M r (M.s.symm ∘ v) := by
  have h := (bothR M r (M.s.symm ∘ v)).2
  have e : M.s ∘ M.s.symm ∘ v = v := by funext i; simp
  rwa [e] at h

theorem truthTransfer (f : Formula M.A) :
    ∀ᶠ w in M.F, TrueSentence (model (w 0)) (mapF (E M w) f) ↔ TrueSentence (smallR M) f := by
  have := M.ne
  refine transfer M.F (E M) (smallR M) (fun w => model (w 0)) M.dec
    (fun r v => (bothR M r v).1) ?_ f
  intro n p v b
  obtain ⟨z,hz⟩ := M.idx 0
  let u : inputs (.wit n p) → M.A := fun j => Option.elim j z (Sum.elim v b)
  obtain ⟨a,ha⟩ := M.closed (.wit n p) u
  refine ⟨a, ?_⟩
  filter_upwards [ha,hz] with w h k
  change M.ev a w = Classical.epsilon (fun d =>
    Sat (model (rankD (M.ev z w))) p (E M w ∘ v) (Fin.cons d (E M w ∘ b))) at h
  rw [k,rankD] at h
  intro t
  change Sat _ _ _ (Fin.cons (M.ev a w) _)
  rw [h]
  exact Classical.epsilon_spec t

theorem cut (i j : Ordinal.{0}) (h : i < j) (r : Rel) (v : Fin (ar r) → D) :
    model i r v ↔ model j r v ∧ guardX (model j) (.idx i) r v := by
  rw [unfoldM i, unfoldM j]
  cases r
  · exact ⟨fun t => ⟨t,trivial⟩, fun t => t.1⟩
  · exact ⟨fun t => ⟨t,trivial⟩, fun t => t.1⟩
  · exact ⟨fun t => ⟨t,trivial⟩, fun t => t.1⟩
  simp only [guardX,layer,lower,Matrix.cons_val_zero,Matrix.cons_val_one,D.idx.injEq]
  constructor
  · rintro ⟨k,hk,e,t⟩
    exact ⟨⟨k,hk.trans h,e,t⟩,k,i,e,rfl,hk⟩
  · rintro ⟨⟨k,_,e,t⟩,l,_,u,rfl,hl⟩
    have kl := D.idx.inj (e.symm.trans u)
    exact ⟨k,kl.symm ▸ hl,e,t⟩

theorem mapSub (a : M.A) (f : Formula M.A) (w : Ω) :
    mapF (E M w) (substX f a) = substX (mapF (E M w) f) (E M w a) := by
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  funext i
  simp only [mapF,substX]
  cases f.2 i <;> rfl

theorem vec1 {A B : Type*} (g : A → B) (x : A) : g ∘ ![x] = ![g x] := by
  funext i; fin_cases i; rfl
theorem vec2 {A B : Type*} (g : A → B) (x y : A) : g ∘ ![x,y] = ![g x,g y] := by
  funext i; fin_cases i <;> rfl
theorem vec3 {A B : Type*} (g : A → B) (x y z : A) : g ∘ ![x,y,z] = ![g x,g y,g z] := by
  funext i; fin_cases i <;> rfl

theorem guardEv (b : M.A) (hb : ∀ᶠ w in M.F, M.ev b w = D.idx (w 0))
    (r : Rel) (v : Fin (ar r) → M.A) :
    ∀ᶠ w in M.F, guardX (model (w 1)) (.idx (w 0)) r (E M w ∘ v) ↔
      guardX (smallR M) (M.s.symm b) r (M.s.symm ∘ v) := by
  cases r
  · exact Eventually.of_forall fun _ => Iff.rfl
  · exact Eventually.of_forall fun _ => Iff.rfl
  · exact Eventually.of_forall fun _ => Iff.rfl
  filter_upwards [upper M .below ![v 0,b],hb] with w h k
  rw [vec2,vec2,show E M w b = _ from k] at h
  exact h

theorem solves (b : M.A) (hb : ∀ᶠ w in M.F, M.ev b w = D.idx (w 0)) :
    Interprets (smallR M) := by
  have := M.ne
  obtain ⟨e,inj,he,onto⟩ := codes M b
  refine ⟨M.s.symm b, M.s.symm, M.s.symm ∘ e, M.s.symm.injective.comp inj, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := M.s.symm.surjective y
    have hf : ∀ᶠ w in M.F, (∃ f, M.ev z w = enc f) ↔ smallR M .form ![M.s.symm z] := by
      filter_upwards [upper M .form ![z]] with w h
      rw [unfoldM,vec1,vec1] at h
      exact h
    constructor
    · intro h
      obtain ⟨f,hf'⟩ := onto z (hf.mono fun _ t => t.mpr h)
      exact ⟨f,congrArg M.s.symm hf'⟩
    · rintro ⟨f,hf'⟩
      have eqz : e f = z := M.s.symm.injective hf'
      obtain ⟨w,t,u⟩ := (hf.and (he f)).exists
      exact t.mp ⟨_,eqz ▸ u⟩
  · intro r v
    obtain ⟨w,lt,h0,h1,hg⟩ := (M.lt.and (((bothR M r v).1).and
      ((upper M r v).and (guardEv M b hb r v)))).exists
    exact h0.symm.trans ((cut _ _ lt r _).trans (and_congr h1 hg))
  · intro f a g
    have hs := upper M .sub ![e f,a,e g]
    have aux : ∀ᶠ w in M.F,
        (mapF (E M w) (substX f a) = mapF (E M w) g ↔
          smallR M .sub ![M.s.symm (e f),M.s.symm a,M.s.symm (e g)]) := by
      filter_upwards [hs,he f,he g] with w h u t
      rw [mapSub]
      rw [unfoldM,vec3,vec3] at h
      refine Iff.trans ?_ h
      change _ ↔ ∃ q, M.ev (e f) w = enc q ∧ M.ev (e g) w = enc (substX q (E M w a))
      rw [u,t]
      constructor
      · intro h'
        exact ⟨_,rfl,congrArg enc h'.symm⟩
      · rintro ⟨q,hq,ht⟩
        have eq := injEnc hq
        subst q
        exact (injEnc ht).symm
    constructor
    · exact fun h => reflectMap M _ _ (aux.mono fun _ t => t.mpr h)
    · intro h
      obtain ⟨w,t⟩ := aux.exists
      exact t.mp (congrArg (mapF (E M w)) h)
  · intro f
    obtain ⟨w,h,k,u,lt,t⟩ := ((upper M .truth ![b,e f]).and
      (hb.and ((he f).and (M.lt.and (truthTransfer M f))))).exists
    rw [unfoldM,vec2,vec2] at h
    refine h.symm.trans (Iff.trans ?_ t)
    change (∃ j, ∃ _ : j < w 1, M.ev b w = D.idx j ∧
      ∃ q, M.ev (e f) w = enc q ∧ TrueSentence (model j) q) ↔ _
    rw [k,u]
    constructor
    · rintro ⟨j,_,hj,q,hq,ht⟩
      have ej := D.idx.inj hj
      have eq := injEnc hq
      subst j; subst q
      exact ht
    · exact fun ht => ⟨_,lt,rfl,_,rfl,ht⟩
end
end Tower

end OMA.S_mo_417054

open OMA.S_mo_417054 OMA.S_mo_417054.Tower Filter

theorem OMA.solution : type_of% @OMA.S_mo_417054.main := by
  obtain ⟨M⟩ := EM.build inputs op D.idx test
  have := M.ne
  obtain ⟨b,hb⟩ := M.idx 0
  obtain ⟨a,ha⟩ := M.idx 1
  have h : b ≠ a := by
    intro e
    obtain ⟨w,lt,k,t⟩ := (M.lt.and (hb.and ha)).exists
    subst a
    exact lt.ne (D.idx.inj (k.symm.trans t))
  exact ⟨M.A, ⟨⟨b,a,h⟩⟩, smallR M, solves M b hb⟩
