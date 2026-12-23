import OMAStatements.S_mo_456231
import Mathlib

/-!
# A complete search calculus for the theory of the union
Source: https://mathoverflow.net/questions/456231/a-system-with-distinct-infinite-cardinalities-but-no-best-version-of-mathbb
Credit: @Cameron-Lyons

Soundness uses only finitely many names at once, so a witness can
always be named without disturbing previous answers. Conversely an
infinite coherent sequence of replies gives an actual countable
countermodel. Asking questions in any fixed exhaustive order suffices.
-/

namespace OMA.S_mo_456231

open Set Function
open scoped Classical

noncomputable section

/-! ## A sheet realized in a structure passes every local test -/

section

variable {D : Type} {M : Structure D} {T : Set F} {C : ℕ → F} {d : D}
    {v w : ℕ → D} {q : Ask} {s : Sheet} {n : ℕ}

def agrees (s : Sheet) := ∀ q i j, (q,i) ∈ s → (q,j) ∈ s → i = j

def answers (M : Structure D) (C : ℕ → F) (v : ℕ → D) : Ask → ℕ → Prop
  | .truth f e, n => n ≠ 0 ↔ eval M f (v ∘ look e)
  | .witness i f e, x =>
    eval M (.ex i f) (v ∘ look e) → eval M f (update (v ∘ look e) i (v x))
  | .origin x, k => eval M (C k) (update (fun _ => v 0) 0 (v x))

def valid (M : Structure D) (C : ℕ → F) (d : D) (s : Sheet) :=
  agrees s ∧ ∃ v : ℕ → D, Injective v ∧ v 0 = d ∧ ∀ q i, (q,i) ∈ s → answers M C v q i

lemma assign (e : Env) (i x : ℕ) :
    v ∘ look ((i,x)::e) = update (v ∘ look e) i (v x) := by
  funext j
  simp only [Function.comp_apply,look,update_apply]
  split <;> rfl

lemma defaults : v ∘ look [] = fun _ => v 0 := by funext j; rfl

lemma correct_test (m : meets M d T C) (hv : Injective v) (hd : v 0 = d)
    {r t : Ask} {i j k : ℕ} {p : ℕ → ℕ → ℕ → Prop} (h : Test T C q r t p)
    (a : answers M C v q i) (b : answers M C v r j) (c : answers M C v t k) :
    p i j k := by
  cases h with
  | base f hf =>
    rw [answers,defaults,hd] at a
    exact a.mpr (m.1 _ hf)
  | atom r x y z e =>
    rw [answers] at a
    rw [relKey,answers] at b
    exact a.trans b.symm
  | eq x y e =>
    simp only [answers,eval,Function.comp_apply,hv.eq_iff] at a
    exact a
  | neg f e =>
    rw [answers,eval] at a
    rw [answers] at b
    exact a.trans (not_congr b.symm)
  | conj f g e =>
    rw [answers,eval] at a
    rw [answers] at b c
    exact a.trans (and_congr b.symm c.symm)
  | give x f e y =>
    rw [answers] at a
    rw [answers] at b
    rw [answers,assign] at c
    rintro ha rfl
    exact c.mpr (b (a.mp ha))
  | take x f e y =>
    rw [answers,eval] at a
    rw [answers,assign] at b
    exact fun hb => a.mpr ⟨v y,b.mp hb⟩
  | belongs y l =>
    rw [answers] at a
    rw [answers,assign,defaults] at b
    rintro rfl
    exact b.mpr a

end

/-! ## Changing a name outside a finite set -/

section

variable {D : Type} {M : Structure D} {T : Set F} {C : ℕ → F} {d : D}
    {v w : ℕ → D} {q : Ask} {s : Sheet} {n : ℕ}

def used : Ask × ℕ → List ℕ
  | (.truth _ e,_) => 0 :: e.map Prod.snd
  | (.witness _ _ e,n) => n :: 0 :: e.map Prod.snd
  | (.origin x,_) => [0,x]

lemma look_mem (e : Env) (i : ℕ) : look e i ∈ 0 :: e.map Prod.snd := by
  induction e with
  | nil => simp [look]
  | cons a e ih =>
    obtain ⟨j,x⟩ := a
    by_cases h : i = j
    · simp [look,h]
    · simp only [look,h,if_false,List.map_cons,List.mem_cons] at ih ⊢
      exact ih.imp_right Or.inr

lemma env_agree {e : Env} (h : ∀ i ∈ 0 :: e.map Prod.snd, w i = v i) :
    w ∘ look e = v ∘ look e := by
  funext i
  exact h _ (look_mem e i)

lemma kept (h : ∀ i ∈ used (q,n), w i = v i) (a : answers M C v q n) :
    answers M C w q n := by
  cases q with
  | truth f e =>
    rw [answers,env_agree (e := e) h]
    exact a
  | witness i f e =>
    have he := env_agree (v := v) (w := w) (e := e)
      (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [answers,he,h n (List.mem_cons_self ..)]
    exact a
  | origin x =>
    rw [answers,h 0 (by simp [used]),h x (by simp [used])]
    exact a

lemma fresh_value (hv : Injective v) (l : List ℕ) (x : D) :
    ∃ (w : ℕ → D) (n : ℕ), Injective w ∧ w n = x ∧ ∀ i ∈ l, w i = v i := by
  by_cases h : x ∈ range v
  · obtain ⟨i,rfl⟩ := h
    exact ⟨v,i,hv,rfl,fun _ _ => rfl⟩
  obtain ⟨n,hn⟩ := l.finite_toSet.exists_notMem
  let e := Equiv.swap (v n) x
  refine ⟨e ∘ v,n,e.injective.comp hv,Equiv.swap_apply_left _ _,fun i hi => ?_⟩
  have ne : i ≠ n := fun he => hn (he ▸ hi)
  exact Equiv.swap_apply_of_ne_of_ne (hv.ne ne) (fun hx => h ⟨i,hx⟩)

end

/-! ## Soundness in arbitrary infinite structures -/

section

variable {D : Type} {M : Structure D} {T : Set F} {C : ℕ → F} {d : D}
    {v w : ℕ → D} {q : Ask} {s : Sheet} {n : ℕ}

lemma can_reply (m : meets M d T C) (hv : Injective v) (hd : v 0 = d)
    (q : Ask) (l : List ℕ) :
    ∃ (w : ℕ → D) (n : ℕ), Injective w ∧ w 0 = d ∧
      (∀ j ∈ l, w j = v j) ∧ answers M C w q n := by
  cases q with
  | truth f e =>
    refine ⟨v,if eval M f (v ∘ look e) then 1 else 0,hv,hd,fun _ _ => rfl,?_⟩
    by_cases hp : eval M f (v ∘ look e) <;> simp [answers,hp]
  | witness i f e =>
    by_cases b : eval M (.ex i f) (v ∘ look e)
    · obtain ⟨x,hx⟩ := (show ∃ x, eval M f (update (v ∘ look e) i x) from b)
      obtain ⟨w,n,hw,wn,h⟩ := fresh_value hv ((0 :: e.map Prod.snd) ++ l) x
      have he := env_agree (v := v) (w := w) (e := e)
        (fun j hj => h j (List.mem_append_left _ hj))
      refine ⟨w,n,hw,(h 0 (by simp)).trans hd,fun j hj => h j (List.mem_append_right _ hj),?_⟩
      rw [answers,he,wn]
      exact fun _ => hx
    · exact ⟨v,0,hv,hd,fun _ _ => rfl,fun g => (b g).elim⟩
  | origin x =>
    obtain ⟨k,hk⟩ := m.2 (v x)
    exact ⟨v,k,hv,hd,fun _ _ => rfl,by rw [answers,hd]; exact hk⟩

lemma extend_sheet (m : meets M d T C) (g : valid M C d s) (q : Ask) :
    ∃ n, valid M C d ((q,n)::s) := by
  obtain ⟨ag,v,hv,hd,h⟩ := g
  have value : ∃ (w : ℕ → D) (n : ℕ), Injective w ∧ w 0 = d ∧
      (∀ i, (q,i) ∈ s → n = i) ∧ answers M C w q n ∧
      ∀ r j, (r,j) ∈ s → answers M C w r j := by
    by_cases b : ∃ i, (q,i) ∈ s
    · obtain ⟨i,hi⟩ := b
      exact ⟨v,i,hv,hd,fun j hj => ag _ _ _ hi hj,h _ _ hi,h⟩
    · obtain ⟨w,n,hw,wd,e,a⟩ := can_reply m hv hd q (s.flatMap used)
      exact ⟨w,n,hw,wd,fun i hi => (b ⟨i,hi⟩).elim,a,
        fun r j hj => kept (fun k hk => e k (List.mem_flatMap.mpr ⟨_,hj,hk⟩)) (h _ _ hj)⟩
  obtain ⟨w,n,hw,wd,e,a,ok⟩ := value
  refine ⟨n,?_,w,hw,wd,?_⟩
  · intro r i j hi hj
    rcases List.mem_cons.mp hi with eq|hi <;> rcases List.mem_cons.mp hj with eq'|hj
    · exact (Prod.mk.inj (eq.trans eq'.symm)).2
    · cases eq
      exact e j hj
    · cases eq'
      exact (e i hi).symm
    · exact ag _ _ _ hi hj
  · intro r j hj
    rcases List.mem_cons.mp hj with eq|hj
    · cases eq
      exact a
    · exact ok _ _ hj

lemma sound (m : meets M d T C) (r : Refuted T C s) : ¬valid M C d s := by
  induction r with
  | clash hi hj ne => exact fun v => ne (v.1 _ _ _ hi hj)
  | fail test hi hj hk failed =>
    rintro ⟨_,v,hv,hd,ans⟩
    exact failed (correct_test m hv hd test (ans _ _ hi) (ans _ _ hj) (ans _ _ hk))
  | ask q _ ih =>
    intro g
    obtain ⟨n,hn⟩ := extend_sheet m g q
    exact ih n hn

lemma excludes [Infinite D] (r : Refuted T C []) (m : meets M d T C) : False := by
  let v := Infinite.natEmbedding D
  let e := Equiv.swap (v 0) d
  exact sound m r ⟨by simp [agrees],e ∘ v,e.injective.comp v.injective,Equiv.swap_apply_left _ _,
    by simp⟩

end

/-! ## Exhaustive questioning and coherent branches -/

section

variable {D : Type} {M : Structure D} {T : Set F} {C : ℕ → F} {d : D}
    {v w : ℕ → D} {q : Ask} {s : Sheet} {n : ℕ}

def passes (T : Set F) (C : ℕ → F) (a : Ask → ℕ) : Prop :=
  ∀ {q r t : Ask} {p : ℕ → ℕ → ℕ → Prop}, Test T C q r t p → p (a q) (a r) (a t)

lemma child (h : ¬Refuted T C s) (q : Ask) :
    ∃ n, ¬Refuted T C ((q,n)::s) := by
  by_contra! e
  exact h (.ask q e)

lemma bad_embeds (h : conflict T C s) : Refuted T C s := by
  rcases h with ⟨q,i,j,a,b,c⟩|⟨q,r,t,i,j,k,p,l,x,y,z,h⟩
  · exact .clash a b c
  · exact .fail l x y z h

lemma in_record (e : ℕ → Ask) (a : ℕ → ℕ) (i n : ℕ) (l : i < n) :
    (e i,a i) ∈ record e a n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    rw [record]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih k)

lemma passes_of_branch {e : ℕ → Ask} (se : Surjective e) {a : ℕ → ℕ}
    (b : ∀ n, ¬conflict T C (record e a n)) : ∃ f, passes T C f := by
  choose i h using se
  refine ⟨a ∘ i,?_⟩
  intro q r t p l
  let k := max (i q) (max (i r) (i t)) + 1
  have g (x : Ask) (d : i x < k) : (x,(a ∘ i) x) ∈ record e a k := by
    have u := in_record e a _ _ d
    rw [h] at u
    exact u
  by_contra bad
  exact b k (.inr ⟨q,r,t,_,_,_,_,l,g q (by unfold k; omega),g r (by unfold k; omega),
    g t (by unfold k; omega),bad⟩)

lemma avoiding (e : ℕ → Ask) (g : ¬Refuted T C []) : ¬barred T C e := by
  intro b
  let S := {s : Sheet // ¬Refuted T C s}
  let grow (k : ℕ) (u : S) : S :=
    ⟨(e k,(child u.property (e k)).choose)::u.val,(child u.property (e k)).choose_spec⟩
  let run : ℕ → S := Nat.rec ⟨[],g⟩ grow
  let a (k : ℕ) := (child (run k).property (e k)).choose
  have he (k : ℕ) : record e a k = (run k).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [record,ih]
  obtain ⟨k,hk⟩ := b a
  rw [he] at hk
  exact (run k).property (bad_embeds hk)

lemma branch (g : ¬Refuted T C []) : ∃ a, passes T C a := by
  let : Nonempty Ask := ⟨.origin 0⟩
  obtain ⟨e,se⟩ := exists_surjective_nat Ask
  have h := avoiding e g
  unfold barred at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  exact passes_of_branch se ha

end

/-! ## Reading a structure and proving the truth lemma -/

section

variable {D : Type} {M : Structure D} {T : Set F} {C : ℕ → F} {d : D}
    {v w : ℕ → D} {q : Ask} {s : Sheet} {n : ℕ}

def readModel (a : Ask → ℕ) : Structure ℕ := fun r i j k => a (relKey r i j k) ≠ 0

lemma look_insert (i x : ℕ) (e : Env) : look ((i,x)::e) = update (look e) i x := by
  funext j
  simp [look,update_apply]

lemma truth_lemma {a : Ask → ℕ} (h : passes T C a) (f : F) (e : Env) :
    a (.truth f e) ≠ 0 ↔ eval (readModel a) f (look e) := by
  induction f generalizing e with
  | atom r i j k => exact h (.atom r i j k e)
  | eq i j => exact h (.eq i j e)
  | neg f ih => exact (h (.neg f e)).trans (not_congr (ih e))
  | conj f g ih jh => exact (h (.conj f g e)).trans (and_congr (ih e) (jh e))
  | ex i f ih =>
    rw [eval]
    constructor
    · intro ht
      let x := a (.witness i f e)
      have hx := (ih ((i,x)::e)).mp (h (.give i f e x) ht rfl)
      rw [look_insert] at hx
      exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      rw [← look_insert] at hx
      exact h (.take i f e x) ((ih _).mpr hx)

lemma read_works {a : Ask → ℕ} (h : passes T C a) : meets (readModel a) 0 T C := by
  refine ⟨?_,?_⟩
  · exact fun f hf => (truth_lemma h f []).mp (h (.base f hf))
  · intro x
    let n := a (.origin x)
    have hx := (truth_lemma h _ [(0,x)]).mp (h (.belongs x n) rfl)
    rw [look_insert] at hx
    exact ⟨n,hx⟩

theorem predetermined (T : Set F) (C : ℕ → F) (e : ℕ → Ask) (se : Surjective e) :
    Refuted T C [] ↔ barred T C e := by
  constructor
  · intro r a
    by_contra! b
    obtain ⟨f,h⟩ := passes_of_branch se b
    exact excludes r (read_works h)
  · exact fun b => of_not_not (fun g => avoiding e g b)

lemma countable_countermodel (g : ¬Refuted T C []) : ∃ M : Structure ℕ, meets M 0 T C := by
  obtain ⟨a,h⟩ := branch g
  exact ⟨readModel a,read_works h⟩

theorem complete_calculus : calculus := by
  intro T C
  refine ⟨⟨fun r _ _ _ _ => excludes r,?_⟩,countable_countermodel,?_⟩
  · intro h
    by_contra g
    obtain ⟨M,hM⟩ := countable_countermodel g
    exact h ℕ M 0 hM
  · rintro ⟨M,hM⟩ e
    exact excludes e hM

end

/-! ## Application to the internal ultrapowers and their graph categories -/

section

variable {D : Type} {M : Structure D} {T : Set F} {C : ℕ → F} {d : D}
    {v w : ℕ → D} {q : Ask} {s : Sheet} {n : ℕ}

lemma negative (f : F) :
    meets M d (insert (.neg (sentence f)) {u | Diagram u}) originAt ↔
    tower D M d ∧ ¬eval M (sentence f) (fun _ => d) := by
  simp only [meets,tower,Set.forall_mem_insert,eval]
  tauto

theorem theory_test (f : F) :
    (search f ↔ ∀ (D : Type) [Infinite D] (M : Structure D) (d : D),
      tower D M d → eval M (sentence f) (fun _ => d)) ∧
    (¬search f ↔ ∃ M : Structure ℕ, tower ℕ M 0 ∧ ¬eval M (sentence f) (fun _ => 0)) := by
  unfold search
  obtain ⟨pos,neg⟩ := complete_calculus (insert (.neg (sentence f)) {u | Diagram u}) originAt
  rw [pos] at *
  simp only [negative,not_and,not_not] at neg ⊢
  exact ⟨trivial,neg⟩

end

end

end OMA.S_mo_456231

open OMA.S_mo_456231

theorem OMA.solution : type_of% @OMA.S_mo_456231.main := by
  exact ⟨complete_calculus,predetermined,theory_test⟩
