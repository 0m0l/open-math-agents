import OMAStatements.S_mo_200595
import Mathlib

/-!
# The equational theory of definable forcing iteration
Source: https://mathoverflow.net/questions/200595/what-algebraic-identities-does-the-iteration-of-forcing-operation-satisfy
Credit: @Cameron-Lyons

The reassociation comparison is proved for arbitrary truth-valued
presentations. To refute all further equations, every collapse factor
is selected by an index which the preceding forcing must decide. The
size bound on the prefix rules out any larger collapsed ground aleph.
In the completed order the disjoint cones from the last coordinate
recover the index, which determines the whole word.
-/

namespace OMA.S_mo_200595

open Set Function Cardinal
open scoped Cardinal Classical

noncomputable section

/-! ## A comparison of quotient presentations -/

theorem range_congr {X Y Z : Type} [PartialOrder Y] [PartialOrder Z]
    (f : X → Y) (g : X → Z) (h : ∀ x y, f x ≤ f y ↔ g x ≤ g y) :
    Nonempty (range f ≃o range g) := by
  have s (y : range f) : ∃ x, f x = y.val := y.property
  choose a e using s
  let k : range f → range g := fun y => ⟨g (a y),a y,rfl⟩
  have ky (y z : range f) : k y ≤ k z ↔ y ≤ z := by
    change g (a y) ≤ g (a z) ↔ y.val ≤ z.val
    rw [← h,e,e]
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff k ky) ?_⟩
  rintro ⟨_,x,rfl⟩
  let y : range f := ⟨f x,x,rfl⟩
  refine ⟨y,Subtype.ext ?_⟩
  change g (a y) = g x
  exact le_antisymm ((h _ _).mp (e y).le) ((h _ _).mp (e y).ge)

/-! ## Reassociating full lists of names -/

section

variable {B C D : Type} [CompleteBooleanAlgebra B] {r : C → C → B}
  {one : C} {v : D → D → C}

lemma top_iff (h : preTruth r) (t : ∀ x, r x one = ⊤) (c : C) :
    down r c = Set.univ ↔ r one c = ⊤ := by
  constructor
  · intro e
    change one ∈ down r c
    rw [e]
    exact mem_univ _
  · intro e
    apply eq_univ_of_forall
    intro x
    have l := h.2 x one c
    rw [t,e,inf_top_eq] at l
    exact top_unique l

lemma read_inside (h : preTruth (fun x y => r one (v x y))) (d e : D) :
    inside r one v d ≤ inside r one v e ↔ r one (v d e) = ⊤ := by
  constructor
  · intro g
    apply top_unique
    exact (h.1 d).symm.trans_le (g d)
  · intro g x
    have k := h.2 x d e
    simpa only [inside,g,inf_top_eq] using k

lemma read_outside (h : preTruth r) (t : ∀ x, r x one = ⊤)
    (k : preTruth (fun x y => r one (v x y))) (d e : D) :
    outside r v d ≤ outside r v e ↔ r one (v d e) = ⊤ := by
  constructor
  · intro l
    exact (top_iff h t _).mp (l (show d ∈ outside r v d from (top_iff h t _).mpr (k.1 d)))
  · intro l x hx
    exact (top_iff h t _).mpr (top_unique
      (((top_iff h t _).mp hx).symm.trans_le (((read_inside k d e).mpr l) x)))

theorem associate : reassociation := by
  intro B C D inst r one v h t k
  exact range_congr _ _ fun d e => (read_outside h t k d e).trans (read_inside k d e).symm

end

/-! ## The ground posets of finite sequences -/

lemma card_K (n : ℕ) : #(K n) = sizeAt n := by
  rw [K,mk_toType,card_ord]

lemma infinite_size (n : ℕ) : ℵ₀ ≤ sizeAt n := aleph0_le_aleph _

lemma compare_K {i j : ℕ} : sizeAt i ≤ sizeAt j ↔ i ≤ j := by
  simp only [sizeAt,aleph_le_aleph,Nat.cast_le]

lemma exists_K (n : ℕ) : Nonempty (K n) := by
  have h : #ℕ ≤ #(K n) := by rw [card_K,mk_nat]; exact infinite_size n
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h
  exact ⟨f 0⟩

def stem (h : List ℕ) : Cond h :=
  match h with
  | [] => ()
  | _ :: t => ([],stem t)

def fstWord {n : ℕ} {h : List ℕ} (p : Cond (n :: h)) :=
  (show List (K n) × Cond h from p).1
def restPos {n : ℕ} {h : List ℕ} (p : Cond (n :: h)) :=
  (show List (K n) × Cond h from p).2

def pairPos {n : ℕ} {h : List ℕ} (s : List (K n)) (q : Cond h) : Cond (n :: h) := (s,q)

lemma after_cons {n : ℕ} {h : List ℕ} (p q : Cond (n :: h)) :
    after (n :: h) p q ↔ fstWord p <+: fstWord q ∧ after h (restPos p) (restPos q) := by
  rw [after]; rfl

lemma refl_after (h : List ℕ) (p : Cond h) : after h p p := by
  induction h with
  | nil => exact trivial
  | cons i h ih => exact (after_cons _ _).mpr ⟨List.prefix_refl _,ih _⟩

lemma chain_after (h : List ℕ) (p q r : Cond h)
    (e : after h p q) (f : after h q r) : after h p r := by
  induction h with
  | nil => exact trivial
  | cons i h ih =>
    rw [after_cons] at e f ⊢
    exact ⟨e.1.trans f.1,ih _ _ _ e.2 f.2⟩

lemma card_cons {n : ℕ} {h : List ℕ} (b : #(Cond h) ≤ sizeAt n) :
    #(Cond (n :: h)) ≤ sizeAt n := by
  rw [Cond,mk_prod,lift_id,lift_id]
  apply mul_le_of_le (infinite_size n) _ b
  exact (mk_list_le_max _).trans (max_le (infinite_size n) (card_K n).le)

/-! ## The forcing-size obstruction to collapsing a larger set -/

section

variable {h : List ℕ} {m n : ℕ}

lemma upper_count (b : #(Cond h) ≤ sizeAt n) {p : Cond h} (c : collapsed h p m) :
    m ≤ n := by
  obtain ⟨u,_,g⟩ := c
  choose q l i hq using (g p (refl_after h p)).2.2
  have inj : Injective (fun x : K m => (q x,i x)) := by
    intro x y e
    have he := Prod.mk.inj e
    have hy := hq y
    rw [← he.1,← he.2] at hy
    exact (g _ (l x)).1 _ _ _ (hq x) hy
  have card := mk_le_of_injective inj
  rw [card_K,mk_prod,lift_id,lift_id,mk_nat] at card
  exact compare_K.mp (card.trans (mul_le_of_le (infinite_size n) b (infinite_size n)))

lemma count_old (h : List ℕ) (p : Cond h) : collapsed h p 0 := by
  have card : #(K 0) = #ℕ := by simp [sizeAt]
  obtain ⟨e⟩ := Cardinal.eq.mp card
  refine ⟨fun _ i x => e.symm i = x,fun _ _ _ _ _ a => a,fun q _ => ?_⟩
  exact ⟨fun _ _ _ hx hy => hx.symm.trans hy,fun i => ⟨q,refl_after h q,_,rfl⟩,
    fun x => ⟨q,refl_after h q,e x,e.symm_apply_apply x⟩⟩

lemma count_smaller (le : m ≤ n) {p : Cond h} (c : collapsed h p n) :
    collapsed h p m := by
  have card : #(K m) ≤ #(K n) := by rw [card_K,card_K]; exact compare_K.mpr le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp card
  let := exists_K m
  let f := invFun e
  have sf : Surjective f := invFun_surjective e.injective
  obtain ⟨u,persist,g⟩ := c
  refine ⟨fun q i x => ∃ y, u q i y ∧ f y = x,?_,fun q l => ?_⟩
  · rintro q r k i x ⟨y,hy,rfl⟩
    exact ⟨y,persist _ _ k i _ hy,rfl⟩
  obtain ⟨uniq,total,onto⟩ := g q l
  refine ⟨?_,?_,?_⟩
  · rintro i _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact congrArg f (uniq i _ _ hx hy)
  · intro i
    obtain ⟨r,k,y,hy⟩ := total i
    exact ⟨r,k,_,y,hy,rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := sf x
    obtain ⟨r,k,i,hi⟩ := onto y
    exact ⟨r,k,i,y,hi,rfl⟩

end

/-! ## The generic enumeration and the forced index -/

section

variable {n : ℕ} {h : List ℕ}

lemma move {X : Type} {s t : List X} (l : s <+: t)
    {i : ℕ} {x : X} (e : s[i]? = some x) : t[i]? = some x := by
  obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact List.prefix_iff_getElem?.mp l i k

lemma extend_word (q : Cond (n :: h)) (s : List (K n)) :
    after (n :: h) q (pairPos (fstWord q ++ s) (restPos q)) :=
  (after_cons _ _).mpr ⟨List.prefix_append _ _,refl_after _ _⟩

lemma count_head (p : Cond (n :: h)) : collapsed (n :: h) p n := by
  refine ⟨fun q i x => (fstWord q)[i]? = some x,
    fun q r k _ _ e => move ((after_cons q r).mp k).1 e,fun q _ => ?_⟩
  refine ⟨fun _ _ _ e f => Option.some.inj (e.symm.trans f),?_,?_⟩
  · intro i
    obtain ⟨x⟩ := exists_K n
    refine ⟨_,extend_word q (List.replicate (i+1) x),?_⟩
    have k : i < (fstWord q ++ List.replicate (i+1) x).length := by
      rw [List.length_append,List.length_replicate]
      omega
    exact ⟨_,List.getElem?_eq_getElem k⟩
  · intro x
    refine ⟨_,extend_word q [x],(fstWord q).length,?_⟩
    change (fstWord q ++ [x])[(fstWord q).length]? = some x
    rw [List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl

lemma read_forced (m : marker h n) : readIndex h = n := by
  have e : ∃ k, marker h k := ⟨n,m⟩
  have a := e.choose_spec (stem h)
  have b := m (stem h)
  rw [readIndex,dif_pos e]
  exact le_antisymm ((b _).mp ((a _).mpr le_rfl)) ((a _).mp ((b _).mpr le_rfl))

lemma marker_base : marker [] 0 := by
  have b : #(Cond []) ≤ sizeAt 0 := by simp [Cond,sizeAt,one_lt_aleph0.le]
  intro p j
  exact ⟨upper_count b,fun le => count_smaller le (count_old _ _)⟩

lemma marker_cons (b : #(Cond h) ≤ sizeAt n) : marker (n :: h) n := by
  intro p j
  exact ⟨upper_count (card_cons b),fun le => count_smaller le (count_head p)⟩

end

/-! ## Recording and reversing the letters -/

def indexCode : List ℕ → ℕ
  | [] => 0
  | i :: w => Nat.pair (indexCode w) i + 1

def history : List ℕ → List ℕ
  | [] => []
  | i :: w => indexCode (i :: w) :: history w

lemma index_injective : Injective indexCode := by
  intro w
  induction w with
  | nil =>
    intro v e
    cases v <;> simp [indexCode] at e ⊢
  | cons i w ih =>
    intro v e
    cases v with
    | nil => simp [indexCode] at e
    | cons j v =>
      simp only [indexCode,Nat.succ.injEq,Nat.pair_eq_pair] at e
      rw [e.2,ih e.1]

lemma valid_history (w : List ℕ) :
    #(Cond (history w)) ≤ sizeAt (indexCode w) ∧ marker (history w) (indexCode w) := by
  induction w with
  | nil => exact ⟨by simp [history,indexCode,Cond,sizeAt,one_lt_aleph0.le],marker_base⟩
  | cons i w ih =>
    have e : indexCode w ≤ indexCode (i :: w) :=
      (Nat.left_le_pair _ i).trans (Nat.le_succ _)
    have b := ih.1.trans (compare_K.mpr e)
    exact ⟨card_cons b,marker_cons b⟩

lemma compute_history (w : List ℕ) : w.foldl addLetter [] = history w.reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    simp only [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,List.reverse_append,
      List.reverse_singleton,List.singleton_append,history,addLetter,indexCode,
      read_forced (valid_history _).2]

lemma always_decided (w : List ℕ) : ∃ n, marker (w.foldl addLetter []) n := by
  rw [compute_history]
  exact ⟨_,(valid_history _).2⟩

lemma eval_stages (t : Term) (h : List ℕ) :
    stages t h = (letters t).foldl addLetter h := by
  induction t generalizing h with
  | var => rfl
  | mul s t hs ht => simp only [stages,letters,List.foldl_append,hs,ht]

/-! ## Principal cones in the regular open completion -/

section

variable {h g : List ℕ}

def voidRO (h : List ℕ) : RO h :=
  ⟨∅,by
    intro p
    constructor
    · exact fun e => e.elim
    · intro l
      obtain ⟨_,_,e⟩ := l p (refl_after _ _)
      exact e.elim⟩

def cone (h : List ℕ) (p : Cond h) : RO h :=
  ⟨{q | ∀ r, after h q r → ∃ t, after h r t ∧ after h p t},by
    intro q
    constructor
    · intro m r l
      exact ⟨r,refl_after h r,fun t k => m t (chain_after h _ _ _ l k)⟩
    · intro m r l
      obtain ⟨t,b,u⟩ := m r l
      obtain ⟨s,d,e⟩ := u t (refl_after h _)
      exact ⟨s,chain_after _ _ _ _ b d,e⟩⟩

lemma cone_self (p : Cond h) : p ∈ (cone h p).val :=
  fun r l => ⟨r,refl_after h r,l⟩

lemma upward {s : RO h} {p q : Cond h} (e : p ∈ s.val) (l : after h p q) :
    q ∈ s.val := by
  apply (s.property q).mpr
  exact fun r b => (s.property p).mp e r (chain_after h _ _ _ l b)

lemma cone_min {s : RO h} {p : Cond h} (e : p ∈ s.val) : cone h p ≤ s := by
  intro q m
  apply (s.property q).mpr
  intro r l
  obtain ⟨t,b,d⟩ := m r l
  exact ⟨t,b,upward e d⟩

lemma void_le (s : RO h) : voidRO h ≤ s := empty_subset _

lemma nonempty_image (e : RO h ≃o RO g) (p : Cond h) :
    (e (cone h p)).val.Nonempty := by
  by_contra he
  have l : e (cone h p) ≤ e (voidRO h) :=
    fun q m => (he ⟨q,m⟩).elim
  exact ((show (cone h p).val ⊆ (voidRO h).val from e.le_iff_le.mp l) (cone_self p)).elim

end

/-! ## Recovering the last index from the completed order -/

section

variable {n : ℕ} {h g : List ℕ}

lemma share_image (e : RO h ≃o RO g) {p q : Cond h} {x : Cond g}
    (a : x ∈ (e (cone h p)).val) (b : x ∈ (e (cone h q)).val) :
    ∃ t, after h p t ∧ after h q t := by
  have l : e.symm (cone g x) ≤ cone h p := by
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact cone_min a
  have m : e.symm (cone g x) ≤ cone h q := by
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact cone_min b
  obtain ⟨s,hs⟩ := nonempty_image e.symm x
  have left : s ∈ (cone h p).val := l hs
  have right : s ∈ (cone h q).val := m hs
  obtain ⟨r,sr,pr⟩ := left s (refl_after _ _)
  obtain ⟨t,rt,qt⟩ := right r sr
  exact ⟨t,chain_after _ _ _ _ pr rt,qt⟩

lemma width_lower (e : RO (n :: h) ≃o RO g) : sizeAt n ≤ #(Cond g) := by
  let a (i : K n) := pairPos [i] (stem h)
  choose x hx using fun i => nonempty_image e (a i)
  rw [← card_K]
  apply mk_le_of_injective (f := x)
  intro i j eq
  have z := hx i
  rw [eq] at z
  obtain ⟨q,h1,h2⟩ := share_image e z (hx j)
  have m : (fstWord q)[0]? = some i := move ((after_cons _ _).mp h1).1 rfl
  have k : (fstWord q)[0]? = some j := move ((after_cons _ _).mp h2).1 rfl
  exact Option.some.inj (m.symm.trans k)

lemma index_mono {w v : List ℕ} (e : RO (history w) ≃o RO (history v)) :
    indexCode w ≤ indexCode v := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons i w =>
    rw [history] at e
    exact compare_K.mp ((width_lower e).trans (valid_history v).1)

theorem distinct (s t : Term) :
    Nonempty (RO (stages s []) ≃o RO (stages t [])) ↔ letters s = letters t := by
  rw [eval_stages,eval_stages,compute_history,compute_history]
  constructor
  · rintro ⟨e⟩
    have h := index_injective (le_antisymm (index_mono e) (index_mono e.symm))
    simpa using congrArg List.reverse h
  · intro h
    rw [h]
    exact ⟨OrderIso.refl _⟩

end

/-! ## One four-element generator -/

lemma toss_size (n : ℕ) : Fintype.card (Toss n) = 2 ^ (2 ^ n : ℕ) := by
  simp [Toss]

lemma toss_injective (m n : ℕ) : Nonempty (Toss m ≃o Toss n) ↔ m = n := by
  constructor
  · rintro ⟨e⟩
    have h := Fintype.card_congr e.toEquiv
    rw [toss_size,toss_size] at h
    exact Nat.pow_right_injective (a := 2) le_rfl (Nat.pow_right_injective (a := 2) le_rfl h)
  · rintro rfl
    exact ⟨OrderIso.refl _⟩

lemma four : #(Toss 1) = 4 ∧ #(Toss 1) ≤ 𝔠 := by
  rw [mk_fintype,toss_size]
  exact ⟨by change ((4:ℕ) : Cardinal.{0}) = 4; simp,(nat_lt_continuum _).le⟩

end

end OMA.S_mo_200595

open OMA.S_mo_200595

theorem OMA.solution : type_of% @OMA.S_mo_200595.main := by
  exact ⟨associate,always_decided,distinct,toss_injective,four⟩
