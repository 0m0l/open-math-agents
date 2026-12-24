import OMAReductions.R_mo_474585_R1
import Mathlib
/-
Unary preservation over finite structures, MathOverflow 474585.
Statement by @max-otc, reduction by @bigdegenenergy.
Proof by Astra 6.3 Medium. Minimal excluded pairs of colour counts
are finite by Dickson's lemma. The representative sentences exclude
each pair by an explicit cardinality test, with a primitive recursive
generator and padding that bounds the search for a generating index.
-/
open OMA.S_mo_474585
namespace UnaryPreservation
abbrev U := Fml 1 (fun _ => 1)
abbrev I (M : Type) := Interp (k := 1) (fun _ => 1) M

def neg (p : U) : U := .imp p .fls
def both (p q : U) : U := neg (.imp p (neg q))
def topF : U := neg .fls

def fresh (i : ℕ) : ℕ → U
  | 0 => topF
  | j+1 => both (fresh i j) (neg (.eq i j))

def atom (b : Bool) (i : ℕ) : U :=
  let p : U := .rel 0 (fun _ => i)
  if b then p else neg p

def body (b : Bool) : ℕ → U
  | 0 => topF
  | i+1 => both (body b i) (both (atom b i) (fresh i i))

def alls (p : U) : ℕ → U
  | 0 => p
  | n+1 => .all (alls p n)

def below (b : Bool) (n : ℕ) : U := alls (neg (body b n)) n
def clause (p : ℕ × ℕ) : U := .imp (neg (below true p.1)) (below false p.2)
def form (l : List (ℕ × ℕ)) : U := l.foldr (fun p q => both (clause p) q) topF

variable {M : Type} (J : I M)

def colour (b : Bool) (x : M) : Prop :=
  if b then J 0 (fun _ => x) else ¬ J 0 (fun _ => x)
noncomputable def count (b : Bool) := Nat.card {x // colour J b x}
noncomputable def size := (count J true, count J false)

@[simp] lemma sat_neg (p : U) (e : ℕ → M) :
    (neg p).Sat J e ↔ ¬ p.Sat J e := by simp [neg,Fml.Sat]
@[simp] lemma sat_both (p q : U) (e : ℕ → M) :
    (both p q).Sat J e ↔ p.Sat J e ∧ q.Sat J e := by
  simp [both,Fml.Sat]
@[simp] lemma sat_top (e : ℕ → M) : topF.Sat J e := by simp [topF,Fml.Sat]

lemma sat_fresh (e : ℕ → M) (i n : ℕ) :
    (fresh i n).Sat J e ↔ ∀ j < n, e i ≠ e j := by
  induction n with
  | zero => simp [fresh]
  | succ n ih =>
    simp only [fresh,sat_both,sat_neg,Fml.Sat,ih,Nat.forall_lt_succ_right]

lemma sat_body (e : ℕ → M) (b : Bool) (n : ℕ) :
    (body b n).Sat J e ↔ ∀ i < n, colour J b (e i) ∧ ∀ j < i, e i ≠ e j := by
  induction n with
  | zero => simp [body]
  | succ n ih =>
    have atn : (atom b n).Sat J e ↔ colour J b (e n) := by
      cases b <;> simp [atom,colour,Fml.Sat]
    simp only [body,sat_both,atn,sat_fresh,ih,Nat.forall_lt_succ_right]

lemma free_body (b : Bool) (n k : ℕ) (h : n ≤ k) : (body b n).FreeBelow k := by
  induction n with
  | zero => simp [body,topF,neg,Fml.FreeBelow]
  | succ n ih =>
    have hf : ∀ m ≤ n, (fresh n m).FreeBelow k := by
      intro m
      induction m with
      | zero => simp [fresh,topF,neg,Fml.FreeBelow]
      | succ m im =>
        intro hm
        simp [fresh,both,neg,Fml.FreeBelow,im (by omega),show n < k by omega,show m < k by omega]
    have ha : (atom b n).FreeBelow k := by
      cases b <;> simp [atom,neg,Fml.FreeBelow,show n < k by omega]
    simp [body,both,neg,Fml.FreeBelow,ih (by omega),ha,hf n le_rfl]

lemma free_alls (p : U) (n k : ℕ) (h : p.FreeBelow (k+n)) : (alls p n).FreeBelow k := by
  induction n generalizing k with
  | zero => simpa [alls] using h
  | succ n ih =>
    rw [alls,Fml.FreeBelow]
    exact ih _ (by rwa [show k+1+n = k+n.succ by omega])

lemma sat_alls (p : U) (n : ℕ) (e : ℕ → M) :
    (alls p n).Sat J e ↔ ∀ d : ℕ → M, (∀ i, d (n+i) = e i) → p.Sat J d := by
  induction n generalizing e with
  | zero =>
    simp only [alls,zero_add]
    exact ⟨fun h d hd => (funext hd).symm ▸ h,fun h => h e (fun _ => rfl)⟩
  | succ n ih =>
    rw [alls,Fml.Sat]
    constructor
    · intro h d hd
      refine (ih _).mp (h (d n)) d ?_
      intro i
      cases i with
      | zero => simp
      | succ i => simpa [Nat.succ_add,Nat.add_assoc] using hd i
    · intro h x
      apply (ih _).mpr
      intro d hd
      exact h d (fun i => by simpa [Nat.succ_add,Nat.add_assoc] using hd (i+1))

lemma emb {A B : Type} [Finite A] [Finite B] (h : Nat.card A ≤ Nat.card B) :
    Nonempty (A ↪ B) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)

lemma sat_below [Finite M] (e : ℕ → M) (b : Bool) (n : ℕ) :
    (below b n).Sat J e ↔ count J b < n := by
  rw [below,sat_alls]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨f⟩ := emb (A := Fin n) (B := {x // colour J b x}) (by rwa [Nat.card_fin])
    let d : ℕ → M := fun i => if hi : i < n then (f ⟨i,hi⟩).val else e (i-n)
    have hd : ∀ i, d (n+i) = e i := by intro i; simp [d]
    apply (sat_neg J _ _).mp (h d hd)
    rw [sat_body]
    intro i hi
    rw [show d i = (f ⟨i,hi⟩).val by simp [d,hi]]
    refine ⟨(f ⟨i,hi⟩).property,?_⟩
    intro j hj he
    have hjn : j < n := by omega
    rw [show d j = (f ⟨j,hjn⟩).val by simp [d,hjn]] at he
    exact (Nat.ne_of_gt hj) (congrArg Fin.val (f.injective (Subtype.ext he)))
  · intro h d _
    rw [sat_neg,sat_body]
    intro hd
    let f : Fin n → {x // colour J b x} := fun i => ⟨d i, (hd i i.isLt).1⟩
    have hf : Function.Injective f := by
      intro i j hij
      have he : d i = d j := congrArg Subtype.val hij
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact ((hd j j.isLt).2 i hlt he.symm).elim
      · exact Fin.ext heq
      · exact ((hd i i.isLt).2 j hgt he).elim
    have hl := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin] at hl
    exact h.not_ge hl

lemma sat_form [Finite M] (e : ℕ → M) (l : List (ℕ × ℕ)) :
    (form l).Sat J e ↔ ∀ p ∈ l, ¬ p ≤ size J := by
  induction l with
  | nil => simp [form]
  | cons p l ih =>
    have hc : (clause p).Sat J e ↔ ¬ p ≤ size J := by
      rw [clause,Fml.Sat,sat_neg,sat_below,sat_below]
      change (¬ count J true < p.1 → count J false < p.2) ↔
        ¬ (p.1 ≤ count J true ∧ p.2 ≤ count J false)
      omega
    change (both (clause p) (form l)).Sat J e ↔ _
    simp [hc,ih]

lemma free_form (l : List (ℕ × ℕ)) : (form l).IsSentence := by
  have hb : ∀ b n, (below b n).FreeBelow 0 := by
    intro b n
    apply free_alls
    simp [neg,Fml.FreeBelow,free_body b n n le_rfl]
  unfold Fml.IsSentence
  induction l with
  | nil => simp [form,topF,neg,Fml.FreeBelow]
  | cons p l ih =>
    change (both (clause p) (form l)).FreeBelow 0
    simp [both,clause,neg,Fml.FreeBelow,ih,hb]

def pack (n : ℕ) (l : List (ℕ × ℕ)) : U := .imp (alls topF n) (form l)

lemma sentence (n : ℕ) (l : List (ℕ × ℕ)) : (pack n l).IsSentence := by
  refine ⟨free_alls _ _ _ ?_,free_form l⟩
  simp [topF,neg,Fml.FreeBelow]

lemma models [Finite M] [Nonempty M] (n : ℕ) (l : List (ℕ × ℕ)) :
    (pack n l).Models J ↔ ∀ p ∈ l, ¬ p ≤ size J := by
  classical
  have ht (e : ℕ → M) : (alls topF n).Sat J e := (sat_alls J _ _ _).mpr fun d _ => sat_top J d
  exact ⟨fun h => (sat_form J _ l).mp (h (fun _ => Classical.arbitrary M) (ht _)),
    fun h e _ => (sat_form J e l).mpr h⟩

lemma preserved (n : ℕ) (l : List (ℕ × ℕ)) : (pack n l).PreservedFin := by
  intro A B _ _ _ _ K L f hf he hm
  have hc (b : Bool) : count L b ≤ count K b := by
    have ho (x : B) : colour L b x ↔ colour K b (f x) := by
      have h := he 0 (fun _ => x)
      cases b <;> simp [colour,h,Function.comp_def]
    exact Nat.card_le_card_of_injective
      (fun x : {x // colour L b x} => (⟨f x, (ho x).mp x.property⟩ : {x // colour K b x}))
      (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))
  have hle : size L ≤ size K := ⟨hc true,hc false⟩
  exact (models L n l).mpr fun p hp h => (models K n l).mp hm p hp (h.trans hle)

lemma inherit {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {p : U} (hp : p.PreservedFin) (K : I A) (L : I B) (hle : size L ≤ size K)
    (hm : p.Models K) : p.Models L := by
  classical
  obtain ⟨f⟩ := emb (A := {x // colour L true x}) (B := {x // colour K true x}) hle.1
  obtain ⟨g⟩ := emb (A := {x // colour L false x}) (B := {x // colour K false x}) hle.2
  let F : B → A := fun x => if h : colour L true x then (f ⟨x,h⟩).val
    else (g ⟨x,by simpa [colour] using h⟩).val
  have hc (x : B) : colour L true x ↔ colour K true (F x) := by
    dsimp [F]
    split
    · next h => exact iff_of_true h (f ⟨x,h⟩).property
    · next h =>
      apply iff_of_false h
      simpa [colour] using (g ⟨x,by simpa [colour] using h⟩).property
  refine hp A B K L F ?_ ?_ hm
  · intro x y h
    have he : colour L true x ↔ colour L true y := by rw [hc,h,hc]
    dsimp [F] at h
    split at h <;> split at h
    · exact congrArg Subtype.val (f.injective (Subtype.ext h))
    · tauto
    · tauto
    · exact congrArg Subtype.val (g.injective (Subtype.ext h))
  · intro r v
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
    rw [hv]
    exact hc (v 0)

def bad (p : U) : Set (ℕ × ℕ) :=
  {z | ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (K : I A), size K = z ∧ ¬ p.Models K}

lemma basis (p : U) (hp : p.PreservedFin) :
    ∃ l : List (ℕ × ℕ), ∀ n : ℕ, p.EquivFin (pack n l) := by
  classical
  let S := {z | Minimal (· ∈ bad p) z}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have hs : S.Finite := ha.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE S)
  refine ⟨hs.toFinset.toList, ?_⟩
  intro n A _ _ K
  rw [models]
  simp only [Finset.mem_toList,Set.Finite.mem_toFinset]
  constructor
  · intro hm z hz hle
    obtain ⟨B,hB,ne,L,rfl,hbad⟩ := hz.1
    exact hbad (inherit hp K L hle hm)
  · intro h
    by_contra hbad
    have hmem : size K ∈ bad p := ⟨A,inferInstance,inferInstance,K,rfl,hbad⟩
    obtain ⟨z,hle,hz⟩ := (Set.isPWO_of_wellQuasiOrderedLE (bad p)).exists_le_minimal hmem
    exact h z hz hle

section Codes
open Primrec Encodable

variable {α : Type} [Primcodable α]

lemma imp_code {p q : α → U} (hp : Primrec fun a => (p a).code)
    (hq : Primrec fun a => (q a).code) :
    Primrec fun a => (Fml.imp (p a) (q a)).code :=
  Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp hp hq)

lemma neg_code {p : α → U} (hp : Primrec fun a => (p a).code) :
    Primrec fun a => (neg (p a)).code := by
  unfold neg
  exact imp_code hp (.const _)

lemma both_code {p q : α → U} (hp : Primrec fun a => (p a).code)
    (hq : Primrec fun a => (q a).code) :
    Primrec fun a => (both (p a) (q a)).code := by
  unfold both
  exact neg_code (imp_code hp (neg_code hq))

def andCode (p q : ℕ) : ℕ :=
  let imp := fun x y => Nat.pair 3 (Nat.pair x y)
  imp (imp p (imp q 0)) 0

lemma and_pr : Primrec₂ andCode := by
  have h : Primrec₂ (fun x y => Nat.pair 3 (Nat.pair x y)) :=
    (Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp fst snd))
  exact h.comp (h.comp fst (h.comp snd (.const 0))) (.const 0)

lemma fresh_pr : Primrec (fun i => (fresh i i).code) := by
  let g : ℕ → ℕ × ℕ → ℕ := fun i p =>
    andCode p.2 (neg (.eq i p.1)).code
  have hg : Primrec₂ g := by
    change Primrec (fun p : ℕ × ℕ × ℕ => andCode p.2.2 (neg (.eq p.1 p.2.1)).code)
    refine and_pr.comp (snd.comp snd) (neg_code ?_)
    exact Primrec₂.natPair.comp (.const 1) (Primrec₂.natPair.comp fst (fst.comp snd))
  refine (nat_rec' Primrec.id (.const topF.code) hg).of_eq ?_
  intro i
  change Nat.rec topF.code (fun m x => g i (m,x)) i = (fresh i i).code
  suffices ∀ n, Nat.rec topF.code (fun m x => g i (m,x)) n = (fresh i n).code from this i
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih]
    rfl

lemma atom_pr (b : Bool) : Primrec (fun i => (atom b i).code) := by
  have h : Primrec fun i => (Fml.rel (k := 1) (ar := fun _ => 1) 0 (fun _ => i)).code := by
    simp only [Fml.code,List.ofFn_succ,List.ofFn_zero]
    exact Primrec₂.natPair.comp (.const 2) (Primrec₂.natPair.comp (.const 0)
      (Primrec.encode.comp (list_cons.comp Primrec.id (.const []))))
  cases b
  · exact neg_code h
  · exact h

lemma body_pr (b : Bool) : Primrec (fun n => (body b n).code) := by
  let f : ℕ → ℕ → ℕ := fun i v => andCode v (both (atom b i) (fresh i i)).code
  have hf : Primrec₂ f := and_pr.comp snd ((both_code (atom_pr b) fresh_pr).comp fst)
  refine (nat_rec₁ topF.code hf).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih]
    rfl

lemma alls_pr {p : ℕ → U} (hp : Primrec fun i => (p i).code) :
    Primrec fun i => (alls (p i) i).code := by
  let g : ℕ → ℕ × ℕ → ℕ := fun _ t => Nat.pair 4 t.2
  have hg : Primrec₂ g := Primrec₂.natPair.comp (.const 4) (snd.comp snd)
  refine (nat_rec' Primrec.id hp hg).of_eq ?_
  intro i
  suffices ∀ n, Nat.rec (p i).code (fun m x => g i (m,x)) n = (alls (p i) n).code from this i
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih]
    rfl

lemma clause_pr : Primrec fun t => (clause t).code := by
  have h (b : Bool) : Primrec fun n => (below b n).code := alls_pr (neg_code (body_pr b))
  unfold clause
  exact imp_code (neg_code ((h true).comp fst)) ((h false).comp snd)

abbrev L := List (ℕ × ℕ)
lemma form_pr : Primrec fun l => (form l).code := by
  let g : L → (ℕ × ℕ) × ℕ → ℕ := fun _ t => andCode (clause t.1).code t.2
  have hg : Primrec₂ g := and_pr.comp (clause_pr.comp (fst.comp snd)) (snd.comp snd)
  refine (list_foldr Primrec.id (.const topF.code) hg).of_eq ?_
  intro l
  change l.foldr (fun a n => andCode (clause a).code n) topF.code = (form l).code
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons,ih]
    rfl

def readList (n : ℕ) : L := (decode (α := L) n).getD []
def generate (n : ℕ) := pack n (readList n)

lemma generate_pr : Primrec fun n => (generate n).code := by
  have hr : Primrec readList := option_getD.comp Primrec.decode (.const [])
  unfold generate pack
  exact imp_code (alls_pr (.const topF.code)) (form_pr.comp hr)

lemma pad_bound (n : ℕ) : n ≤ (alls topF n).code := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [alls,Fml.code]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih.trans (Nat.right_le_pair 0 _))
      (Nat.pair_lt_pair_left _ (by decide : 0 < 4)))

lemma decidable_codes :
    ComputablePred (fun n => ∃ φ ∈ Set.range generate, φ.code = n) := by
  have h : PrimrecRel fun m n => (generate m).code = n :=
    Primrec.eq.comp (generate_pr.comp fst) snd
  apply PrimrecPred.computablePred
  refine (h.exists_mem_list.comp (list_range.comp Primrec.succ) Primrec.id).of_eq ?_
  intro n
  simp only [List.mem_range,id_eq]
  constructor
  · rintro ⟨m,_,hm⟩
    exact ⟨_,⟨m,rfl⟩,hm⟩
  · rintro ⟨_,⟨m,rfl⟩,rfl⟩
    refine ⟨m,Nat.lt_succ_of_le ?_,rfl⟩
    rw [generate,pack,Fml.code]
    exact (pad_bound m).trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
end Codes
end UnaryPreservation

open UnaryPreservation
theorem OMA.solution : OMA.R_mo_474585_R1.H1 := by
  refine ⟨Set.range generate,decidable_codes,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨sentence n _,preserved n _⟩
  · intro p _ hp
    obtain ⟨l,hl⟩ := basis p hp
    refine ⟨generate (Encodable.encode l),⟨_,rfl⟩,?_⟩
    simpa [generate,readList] using hl (Encodable.encode l)
