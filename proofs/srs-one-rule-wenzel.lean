import OMAStatements.S_srs_one_rule_wenzel
import Mathlib.Data.List.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.IntervalCases

open OMA.S_srs_one_rule_wenzel

namespace Wenzel

-- Run tokens. D is a permanent cut. S and T are loose threes and twos.
inductive Tok where
  | A | B | Y | D | S | T
  deriving DecidableEq

open Tok
abbrev Word := List Tok

inductive Move : Word → Word → Prop where
  | ay (v : Word) : Move (A::Y::v) (Y::B::v)
  | byy (v : Word) : Move (B::Y::v) (Y::A::A::v)
  | ays (v : Word) : Move (A::Y::S::v) (Y::A::Y::v)
  | byt (v : Word) : Move (B::Y::T::v) (Y::A::B::v)
  | ba (v : Word) : Move (B::A::v) (Y::A::D::S::v)
  | bb (v : Word) : Move (B::B::v) (Y::A::D::S::T::v)
  | bt (v : Word) : Move (B::T::v) (Y::A::D::v)
  | bd (v : Word) : Move (B::D::v) (Y::A::D::v)
  | last : Move [B] [Y,A]
  | pre (x : Tok) {v w : Word} : Move v w → Move (x::v) (x::w)

abbrev Good (w : Word) := Acc (fun b a => Move a b) w

private lemma cut {a b : Word} (h : Move a b) (u v : Word) (e : a = u ++ D::v) :
    (∃ u', Move u u' ∧ b = u' ++ D::v) ∨ (∃ v', Move v v' ∧ b = u ++ D::v') := by
  induction h generalizing u v with
  | pre x h ih =>
    cases u with
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact Or.inr ⟨_,h,rfl⟩
    | cons y u =>
      simp at e
      obtain ⟨rfl,e⟩ := e
      rcases ih u v e with ⟨w,g,rfl⟩ | ⟨w,g,rfl⟩
      · exact Or.inl ⟨_,Move.pre x g,rfl⟩
      · exact Or.inr ⟨_,g,rfl⟩
  | last => cases u <;> simp at e
  | bd w =>
    cases u with
    | nil => simp at e
    | cons x u =>
      cases u with
      | nil =>
        simp at e
        obtain ⟨rfl,rfl⟩ := e
        exact Or.inl ⟨_,Move.last,rfl⟩
      | cons y u =>
        simp at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact Or.inl ⟨_,Move.bd _,rfl⟩
  | ay w | byy w | ba w | bb w | bt w =>
    rcases u with _ | ⟨x, _ | ⟨y,u⟩⟩ <;> simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    left
    first
      | exact ⟨_,Move.ay _,rfl⟩
      | exact ⟨_,Move.byy _,rfl⟩
      | exact ⟨_,Move.ba _,rfl⟩
      | exact ⟨_,Move.bb _,rfl⟩
      | exact ⟨_,Move.bt _,rfl⟩
  | ays w | byt w =>
    rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z,u⟩⟩⟩ <;> simp at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    left
    first | exact ⟨_,Move.ays _,rfl⟩ | exact ⟨_,Move.byt _,rfl⟩

private lemma joinGood {u v : Word} (hu : Good u) (hv : Good v) : Good (u ++ D::v) := by
  induction hu generalizing v with
  | intro a _ ih =>
    induction hv with
    | intro b hb jh =>
      constructor
      intro y h
      rcases cut h a b rfl with ⟨u',g,rfl⟩ | ⟨v',g,rfl⟩
      · exact ih _ g (Acc.intro _ hb)
      · exact jh _ g

private lemma inert {w : Word} (g : Good w) : Good (S::w) ∧ Good (T::w) := by
  induction g with
  | intro a _ ih =>
    constructor
    · constructor
      intro y h
      cases h with
      | pre _ k => exact (ih _ k).1
    · constructor
      intro y h
      cases h with
      | pre _ k => exact (ih _ k).2



-- A and B are particles. Reading a Y reverses the colour convention.
def turns : Word → Bool → ℕ
  | [], _ => 0
  | A::v, c => (if c then 1 else 0) + turns v false
  | B::v, c => (if c then 0 else 1) + turns v true
  | Y::v, c => turns v (!c)
  | _::v, c => turns v c

def runs (w : Word) := min (turns w false) (turns w true)

def flag : Word → ℕ → ℕ
  | [], z => z
  | A::w, _ => flag w 0
  | _::w, _ => flag w 1

def cost : Word → ℕ → ℕ
  | [], z => z
  | A::v, z | B::v, z => cost v (z+1)
  | Y::v, z => cost v (3*z)
  | _::v, z => cost v z

def loose : Word → ℕ
  | [] => 0
  | A::v | B::v | Y::v => loose v
  | _::v => loose v + 1

def phase (w : Word) := 2*runs w + flag w 1
def smaller (v w : Word) :=
  loose v < loose w ∨ (loose v = loose w ∧
    (phase v < phase w ∨ (phase v = phase w ∧ cost v 0 < cost w 0)))

private lemma costMono (v : Word) : StrictMono (cost v) := by
  induction v with
  | nil => exact fun _ _ h => h
  | cons x v ih =>
    intro a b h
    cases x <;> simp only [cost] <;> apply ih <;> omega

private lemma costMin (v : Word) (a : ℕ) : a ≤ cost v a := by
  induction v generalizing a with
  | nil => exact le_rfl
  | cons x v ih =>
    cases x <;> simp only [cost] <;> refine le_trans ?_ (ih _) <;> omega

private lemma looseApp (p v : Word) : loose (p++v) = loose p + loose v := by
  induction p with
  | nil => simp [loose]
  | cons x p ih => cases x <;> simp only [List.cons_append,loose,ih] <;> omega

private lemma costApp (p v : Word) (z : ℕ) : cost (p++v) z = cost v (cost p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons x p ih => cases x <;> simp [cost,ih]

private lemma flagApp (p v : Word) (z : ℕ) : flag (p++v) z = flag v (flag p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons x p ih => cases x <;> simp [flag,ih]

private lemma turnsApp (p v : Word) (c : Bool) :
    runs v ≤ turns (p++v) c := by
  induction p generalizing c with
  | nil => cases c <;> simp [runs]
  | cons x p ih =>
    have := ih true
    have := ih false
    cases x <;> cases c <;> simp [turns] <;> omega

private lemma turnsDiff (p v w : Word) (d : ℕ)
    (h : ∀ c, turns w c = turns v c + d) :
    runs (p++w) = runs (p++v) + d := by
  have eq (c : Bool) : turns (p++w) c = turns (p++v) c + d := by
    induction p generalizing c with
    | nil => exact h c
    | cons x p ih => cases x <;> simp [turns,ih,Nat.add_assoc]
  unfold runs
  rw [eq,eq]
  omega

-- If a constant-colour suffix after B ends in A, a Y intervenes.
private lemma intervenes (v : Word) (h : turns v true = 0) (g : flag v 1 = 0)
    (z : ℕ) : 3*z+1 < cost v (z+1) := by
  induction v generalizing z with
  | nil => simp [flag] at g
  | cons x v ih =>
    cases x <;> simp [turns,cost,flag] at *
    · have := ih h g (z+1)
      omega
    · have := costMin v (3*(z+1))
      omega
    all_goals exact ih h g z

private lemma truncate (p v : Word) : smaller (p++[Y,A]) (p++B::v) := by
  have r := turnsDiff p [Y,A] (B::v) (turns v true) (by intro c; cases c <;> simp [turns])
  unfold smaller phase
  rw [looseApp, looseApp, flagApp, flagApp, costApp, costApp]
  simp only [cost,loose,flag]
  by_cases h : turns v true = 0 ∧ flag v 1 = 0
  · have := intervenes v h.1 h.2 (cost p 0)
    omega
  · omega

private lemma detach (p v : Word) (x : Tok) (nv : v ≠ []) :
    smaller v (p++B::x::v) := by
  have r : runs v ≤ runs (p++B::x::v) := by
    rw [show p++B::x::v = (p++[B,x])++v by simp]
    exact le_min (turnsApp _ _ _) (turnsApp _ _ _)
  have eq : ∀ z, flag v z = flag v 1 := by
    intro z
    cases v with
    | nil => contradiction
    | cons a v => cases a <;> rfl
  have l : loose v ≤ loose (x::v) := by cases x <;> simp [loose]
  have ct : cost v 0 < cost (x::v) (cost p 0+1) := by
    cases x <;> simp only [cost] <;> apply costMono <;> omega
  have f : flag (x::v) 1 = flag v 1 := by cases x <;> simp [flag,eq]
  unfold smaller phase
  rw [looseApp,flagApp,costApp]
  simp only [loose,flag,cost,f]
  omega



private lemma nilGood : Good [] := by
  constructor
  intro b h
  cases h

private lemma nextGood {u v : Word} (h : Move u v) (p : Word)
    (ih : ∀ w, smaller w (p++u) → Good w) : Good (p++v) := by
  induction h generalizing p with
  | pre x h j =>
    rw [show ∀ v : Word, p++x::v = (p++[x])++v by intro v; simp] at ih ⊢
    exact j _ ih
  | ay v =>
    apply ih
    have r := turnsDiff p (Y::B::v) (A::Y::v) 0 (by intro c; cases c <;> simp [turns])
    unfold smaller phase
    rw [looseApp,looseApp,flagApp,flagApp,costApp,costApp]
    simp only [loose,flag,cost]
    have lt := costMono v (show 3*cost p 0+1 < 3*(cost p 0+1) by omega)
    refine Or.inr ⟨trivial, ?_⟩
    have fl : flag v 0 ≤ flag v 1 := by
      cases v with
      | nil => simp [flag]
      | cons x v => cases x <;> simp [flag]
    omega
  | byy v =>
    apply ih
    have r := turnsDiff p (Y::A::A::v) (B::Y::v) 0 (by intro c; cases c <;> simp [turns])
    unfold smaller phase
    rw [looseApp,looseApp,flagApp,flagApp,costApp,costApp]
    simp only [loose,flag,cost]
    have lt := costMono v (show 3*cost p 0+1+1 < 3*(cost p 0+1) by omega)
    refine Or.inr ⟨trivial, ?_⟩
    have fl : flag v 0 ≤ flag v 1 := by
      cases v with
      | nil => simp [flag]
      | cons x v => cases x <;> simp [flag]
    omega
  | ays v | byt v =>
    apply ih
    left
    simp [looseApp,loose]
  | ba v =>
    have g : Good v := by
      by_cases e : v = []
      · rw [e]; exact nilGood
      exact ih _ (detach p v A e)
    rw [show p++Y::A::D::S::v = (p++[Y,A])++D::S::v by simp]
    exact joinGood (ih _ (truncate p _)) (inert g).1
  | bb v =>
    have g : Good v := by
      by_cases e : v = []
      · rw [e]; exact nilGood
      exact ih _ (detach p v B e)
    rw [show p++Y::A::D::S::T::v = (p++[Y,A])++D::S::T::v by simp]
    exact joinGood (ih _ (truncate p _)) (inert (inert g).2).1
  | bt v | bd v =>
    rw [show p++Y::A::D::v = (p++[Y,A])++D::v by simp]
    apply joinGood
    · exact ih _ (truncate p _)
    · apply ih
      left
      simp only [looseApp,loose]
      omega
  | last => exact ih _ (truncate p [])

private lemma allGood (w : Word) : Good w := by
  let rank (x : Word) := (loose x, phase x, cost x 0)
  have wf := (inferInstance : WellFoundedRelation (ℕ × ℕ × ℕ)).wf
  induction e : rank w using wf.induction generalizing w with
  | h a ih =>
    constructor
    intro y hy
    apply nextGood hy []
    intro v hv
    apply ih (rank v) _ v rfl
    subst a
    change Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (rank v) (rank w)
    change smaller v w at hv
    rcases hv with l | ⟨l,m | ⟨m,z⟩⟩
    · exact Prod.Lex.left _ _ l
    · unfold rank
      rw [l]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ m)
    · unfold rank
      rw [l,m]
      exact Prod.Lex.right _ (Prod.Lex.right _ z)





-- Read the list of run lengths from right to left. A=13, B=132,
-- Y=23, with 23 taking priority over absorbing a loose 2.
def push : ℕ → Word → Word
  | 1, S::T::v => B::v
  | 1, S::v => A::v
  | 2, S::v => Y::v
  | 2, v => T::v
  | 3, v => S::v
  | _, v => D::v

def encode (g : List ℕ) : Word := g.foldr push []

-- The redex begins in A or B, its result in Y. An arbitrary prefix
-- cannot consume any of these three tokens.
def Safe (w : Word) := ∃ x v, w = x::v ∧ x ≠ S ∧ x ≠ T

private lemma protect (n : ℕ) (p a b : Word) (ha : Safe a) (hb : Safe b) :
    ∃ q, push n (p++a) = q++a ∧ push n (p++b) = q++b := by
  obtain ⟨u,l,rfl,hu,hu'⟩ := ha
  obtain ⟨v,r,rfl,hv,hv'⟩ := hb
  rcases n with _ | _ | _ | _ | n
  · exact ⟨D::p,rfl,rfl⟩
  · rcases p with _ | ⟨x, _ | ⟨y,p⟩⟩
    · refine ⟨[D], ?_, ?_⟩
      · cases u <;> first | rfl | contradiction
      · cases v <;> first | rfl | contradiction
    · cases x
      all_goals first | exact ⟨[D,_],rfl,rfl⟩ | skip
      refine ⟨[A], ?_, ?_⟩
      · cases u <;> first | rfl | contradiction
      · cases v <;> first | rfl | contradiction
    · refine ⟨push 1 (x::y::p), ?_, ?_⟩ <;> cases x <;> cases y <;> rfl
  · cases p with
    | nil =>
      refine ⟨[T], ?_, ?_⟩
      · cases u <;> first | rfl | contradiction
      · cases v <;> first | rfl | contradiction
    | cons x p => exact ⟨push 2 (x::p), by cases x <;> rfl, by cases x <;> rfl⟩
  · exact ⟨S::p,rfl,rfl⟩
  · exact ⟨D::p,rfl,rfl⟩

private lemma protectAll (g : List ℕ) (a b : Word) (ha : Safe a) (hb : Safe b) :
    ∃ q, g.foldr push a = q++a ∧ g.foldr push b = q++b := by
  induction g with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons n g ih =>
    obtain ⟨p,h,k⟩ := ih
    simp only [List.foldr_cons,h,k]
    exact protect n p a b ha hb

set_option maxHeartbeats 3000000 in
private lemma tokenStep (g v : List ℕ) (n : ℕ) (hn : n ≤ 2) :
    Move (encode (g++1::3::2::(n+1)::v)) (encode (g++2::3::1::3::n::v)) := by
  let a := push 1 (push 3 (push 2 (push (n+1) (encode v))))
  let b := push 2 (push 3 (push 1 (push 3 (push n (encode v)))))
  have h : Safe a ∧ Safe b ∧ Move a b := by
    unfold a b
    generalize encode v = w
    interval_cases n <;> rcases w with _ | ⟨x, _ | ⟨y,w⟩⟩
    all_goals try cases x
    all_goals try cases y
    all_goals
      refine ⟨⟨_,_,rfl,by decide,by decide⟩,⟨_,_,rfl,by decide,by decide⟩,?_⟩
      first | exact Move.ay _ | exact Move.byy _ | exact Move.ays _ | exact Move.byt _
            | exact Move.ba _ | exact Move.bb _ | exact Move.bt _ | exact Move.bd _
  obtain ⟨p,hp,hq⟩ := protectAll g a b h.1 h.2.1
  unfold encode
  rw [List.foldr_append,List.foldr_append]
  change Move (g.foldr push a) (g.foldr push b)
  rw [hp,hq]
  have step := h.2.2
  clear hp hq
  induction p with
  | nil => exact step
  | cons x p ih => exact Move.pre x ih




-- Record the initial run of ones, then the run after each zero.
def parse : List (Fin 2) → ℕ × List ℕ
  | [] => (0,[])
  | x::w => if x = 0 then (0,(parse w).1 :: (parse w).2)
            else ((parse w).1 + 1,(parse w).2)

private lemma parseStep {w z : List (Fin 2)} (h : Step R w z) :
    ∃ (p v : List ℕ) (n : ℕ), (parse w).2 = p++1::3::2::(n+1)::v ∧
      (parse z).2 = p++2::3::1::3::n::v := by
  obtain ⟨u,v,l,r,h,rfl,rfl⟩ := h
  simp only [R,List.mem_singleton,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  let l : List (Fin 2) := [0,1,0,1,1,1,0,1,1,0,1]
  let r : List (Fin 2) := [0,1,1,0,1,1,1,0,1,0,1,1,1,0]
  suffices ∃ p : List ℕ, (parse (u++l++v)).1 = (parse (u++r++v)).1 ∧
      (parse (u++l++v)).2 = p++1::3::2::((parse v).1+1)::(parse v).2 ∧
      (parse (u++r++v)).2 = p++2::3::1::3::(parse v).1::(parse v).2 by
    obtain ⟨p,_,a,b⟩ := this
    exact ⟨p,_,_,a,b⟩
  induction u with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨p,e,a,b⟩ := ih
    by_cases hx : x = 0
    · refine ⟨(parse (u++r++v)).1 :: p, ?_⟩
      simp only [List.cons_append,parse,if_pos hx,e,a,b,and_self]
    · exact ⟨p,by simp only [List.cons_append,parse,if_neg hx,e,a,b,and_self]⟩

def excess : List ℕ → ℕ
  | [] => 0
  | n::v => (n-3) + excess v

private lemma excessApp (p v : List ℕ) : excess (p++v) = excess p + excess v := by
  induction p with
  | nil => simp [excess]
  | cons n p ih => simp [excess,ih,Nat.add_assoc]

private lemma decrease {w z : List (Fin 2)} (h : Step R w z)
    (hl : excess (parse w).2 ≤ excess (parse z).2) :
    excess (parse w).2 = excess (parse z).2 ∧
      Move (encode (parse w).2) (encode (parse z).2) := by
  obtain ⟨p,v,n,a,b⟩ := parseStep h
  rw [a,b] at hl ⊢
  simp only [excessApp,excess] at hl
  constructor
  · simp only [excessApp,excess]
    omega
  · exact tokenStep p v n (by omega)

private lemma stop (f : ℕ → List (Fin 2)) (h : ∀ n, Step R (f n) (f (n+1))) : False := by
  classical
  let m := fun n => excess (parse (f n)).2
  have ex : ∃ k, ∃ n, m n = k := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec ex
  have hm (i : ℕ) : Nat.find ex ≤ m i := Nat.find_min' ex ⟨i,rfl⟩
  have g := allGood (encode (parse (f n)).2)
  generalize e : encode (parse (f n)).2 = w at g
  induction g generalizing n with
  | intro a _ ih =>
    have le : m n ≤ m (n+1) := hn.trans_le (hm _)
    obtain ⟨eq,step⟩ := decrease (h n) le
    rw [e] at step
    exact ih _ step (n+1) (eq.symm.trans hn) rfl

end Wenzel

theorem OMA.solution : type_of% @OMA.S_srs_one_rule_wenzel.main := by
  rintro ⟨f,h⟩
  exact Wenzel.stop f h
