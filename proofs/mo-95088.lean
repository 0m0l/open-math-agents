import OMAStatements.S_mo_95088
import Mathlib

-- Problem: mo-95088
-- Upstream: https://mathoverflow.net/questions/95088
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95088
open OMA.S_mo_95088
abbrev Inc (I : List Nat) := I.Pairwise (· < ·)

lemma sorted (I : List Nat) : StrictlySorted I ↔ Inc I := by
  induction I with
  | nil => simp [StrictlySorted, Inc]
  | cons a I ih =>
    cases I with
    | nil => simp [StrictlySorted, Inc]
    | cons b I =>
      rw [StrictlySorted, ih, show Inc (a :: b :: I) ↔ _ from List.pairwise_cons]
      constructor
      · rintro ⟨h, p⟩
        refine ⟨?_, p⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        exact h.trans ((List.pairwise_cons.mp p).1 x hx)
      · exact fun h => ⟨h.1 b (by simp), h.2⟩

def invs (I J : List Nat) :=
  (I.map fun i => (J.map fun j => if j < i then 1 else 0).sum).sum

variable {I J K : List Nat} {a b : Nat}

lemma addL (I J K : List Nat) : invs (I ++ J) K = invs I K + invs J K := by
  simp [invs]
lemma addR (I J K : List Nat) : invs I (J ++ K) = invs I J + invs I K := by
  simp [invs, List.sum_map_add]
lemma permL (p : I.Perm J) (K : List Nat) : invs I K = invs J K :=
  (p.map _).sum_eq
lemma permR (p : I.Perm J) (K : List Nat) : invs K I = invs K J := by
  unfold invs
  exact congrArg List.sum (List.map_congr_left fun _ _ => (p.map _).sum_eq)

lemma small (h : ∀ x ∈ J, a < x) : invs [a] J = 0 ∧ invs J [a] = J.length := by
  induction J with
  | nil => simp [invs]
  | cons x J ih =>
    have t := h x (by simp)
    obtain ⟨u,v⟩ := ih (fun y hy => h y (by simp [hy]))
    simp [invs, t, Nat.not_lt.mpr t.le] at u v ⊢
    omega

lemma flip (n : Nat) (s : Int) :
    (if n % 2 = 0 then s else -s) = (-1 : Int)^n * s := by
  split
  next h => rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  next h => rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)).neg_one_pow, neg_one_mul]

lemma below (p : Inc (b :: J)) (h : a < b) : ∀ x ∈ b :: J, a < x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  exact h.trans ((List.pairwise_cons.mp p).1 x hx)

lemma prepend (p : K.Perm (I ++ J)) (hk : Inc K)
    (u : ∀ x ∈ I, a < x) (v : ∀ x ∈ J, a < x) : Inc (a :: K) := by
  refine List.pairwise_cons.mpr ⟨?_, hk⟩
  intro x hx
  exact (List.mem_append.mp (p.mem_iff.mp hx)).elim (u x) (v x)

lemma spec (I J : List Nat) (hi : Inc I) (hj : Inc J) :
    (¬ I.Disjoint J) ∧ extMulBasis I J = none ∨
    I.Disjoint J ∧ ∃ K, Inc K ∧ K.Perm (I ++ J) ∧
      extMulBasis I J = some ((-1 : Int)^invs I J, K) := by
  match I, J with
  | [], J => right; exact ⟨by simp, J, hj, by simp, by simp [extMulBasis, invs]⟩
  | a :: I, [] =>
    right
    refine ⟨by simp, _, hi, by simp, ?_⟩
    simp [extMulBasis, invs]
  | a :: I, b :: J =>
    rw [extMulBasis]
    by_cases h : a < b
    · rw [if_pos h, List.disjoint_cons_left]
      have v := below hj h
      have e : invs (a :: I) (b :: J) = invs I (b :: J) := by
        rw [← List.singleton_append, addL, (small v).1, zero_add]
      obtain ⟨u,t⟩ := List.pairwise_cons.mp hi
      rcases spec I (b :: J) t hj with ⟨d,r⟩ | ⟨d,K,q,p,r⟩
      · exact Or.inl ⟨fun z => d z.2, by rw [r]⟩
      exact Or.inr ⟨⟨fun m => lt_irrefl _ (v _ m), d⟩, _, prepend p q u v,
        p.cons a, by rw [r,e]⟩
    rw [if_neg h]
    by_cases g : b < a
    · rw [if_pos g, List.disjoint_cons_right]
      have u := below hi g
      have e : invs (a :: I) (b :: J) = (a :: I).length + invs (a :: I) J := by
        rw [← List.singleton_append (x := b), addR, (small u).2]
      obtain ⟨v,t⟩ := List.pairwise_cons.mp hj
      rcases spec (a :: I) J hi t with ⟨d,r⟩ | ⟨d,K,q,p,r⟩
      · exact Or.inl ⟨fun z => d z.2, by rw [r]⟩
      exact Or.inr ⟨⟨fun m => lt_irrefl _ (u _ m), d⟩, _, prepend p q u v,
        (p.cons b).trans List.perm_middle.symm, by rw [r,e,pow_add]; simp only [flip]⟩
    have : a = b := by omega
    subst b
    left
    simp [List.disjoint_cons_left]
termination_by I.length + J.length


lemma unique (hi : Inc I) (hj : Inc J) (p : I.Perm J) : I = J :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (lt_asymm h g).elim) hi hj p

lemma assoc (hi : Inc I) (hj : Inc J) (hk : Inc K) :
    extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K) := by
  rcases spec I J hi hj with ⟨d,r⟩ | ⟨d,X,hx,p,r⟩
  · rcases spec J K hj hk with ⟨_,s⟩ | ⟨_,Y,hy,q,s⟩
    · simp [r,s,extMulOpt,extMulOptR]
    rcases spec I Y hi hy with ⟨_,t⟩ | ⟨e,_⟩
    · simp [r,s,t,extMulOpt,extMulOptR]
    exact (d (List.disjoint_append_right.mp (q.disjoint_right.mp e)).1).elim
  rcases spec J K hj hk with ⟨f,s⟩ | ⟨f,Y,hy,q,s⟩
  · rcases spec X K hx hk with ⟨_,t⟩ | ⟨e,_⟩
    · simp [r,s,t,extMulOpt,extMulOptR]
    exact (f (List.disjoint_append_left.mp (p.disjoint_left.mp e)).2).elim
  have eq : X.Disjoint K ↔ I.Disjoint Y := by
    rw [p.disjoint_left,q.disjoint_right,List.disjoint_append_left,List.disjoint_append_right]
    tauto
  rcases spec X K hx hk with ⟨e,t⟩ | ⟨e,U,hu,m,t⟩ <;>
    rcases spec I Y hi hy with ⟨g,w⟩ | ⟨g,V,hv,n,w⟩
  · simp [r,s,t,w,extMulOpt,extMulOptR]
  · exact (e (eq.mpr g)).elim
  · exact (g (eq.mp e)).elim
  have z : U = V := by
    apply unique hu hv
    have l := m.trans (p.append (List.Perm.refl K))
    rw [List.append_assoc] at l
    exact l.trans (n.trans ((List.Perm.refl I).append q)).symm
  simp only [r,s,t,w,extMulOpt,extMulOptR,z,permL p,permR q,addL,addR,pow_add,mul_assoc]

lemma swapCount (d : I.Disjoint J) : invs I J + invs J I = I.length * J.length := by
  induction I with
  | nil => simp [invs]
  | cons a I ih =>
    obtain ⟨h,t⟩ := List.disjoint_cons_left.mp d
    have u : invs [a] J + invs J [a] = J.length := by
      clear ih t d
      induction J with
      | nil => simp [invs]
      | cons b J ih =>
        simp only [List.mem_cons, not_or] at h
        have v := ih h.2
        rw [← List.singleton_append (x := b), addR, addL]
        rcases lt_or_gt_of_ne h.1 with e | e
        · have w := small (J := [b]) (a := a) (by simpa using e)
          simp at w ⊢
          omega
        · have w := small (J := [a]) (a := b) (by simpa using e)
          simp at w ⊢
          omega
    rw [List.length_cons, Nat.add_mul, one_mul, ← List.singleton_append, addL, addR]
    specialize ih t
    omega

lemma degree (I : List Nat) : totalDeg I = I.sum := by
  induction I <;> simp_all [totalDeg]

lemma parity (h : AllOdd I) : totalDeg I % 2 = I.length % 2 := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    have u := h a (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    rw [totalDeg,List.length_cons]
    omega


lemma swapSign (d : I.Disjoint J) (hi : AllOdd I) (hj : AllOdd J) :
    (if totalDeg I * totalDeg J % 2 = 0 then (-1 : Int)^invs I J else -(-1 : Int)^invs I J)
      = (-1 : Int)^invs J I := by
  have e : totalDeg I * totalDeg J % 2 = I.length * J.length % 2 := by
    rw [Nat.mul_mod, parity hi, parity hj, ← Nat.mul_mod]
  rw [e,flip,← swapCount d,pow_add,mul_comm _ ((-1 : Int)^invs J I),mul_assoc,
    ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

def value (v : List Nat → Int) : Option (Int × List Nat) → Int
  | none => 0
  | some (s,K) => s * v K

lemma leftValue (v : List Nat → Int) (x : Option (Int × List Nat)) (C : List Nat) :
    value v (extMulOpt x C) = (match x with
         | none => 0
         | some (s, AB) => s * coprodCoeff v AB C) := by
  rcases x with _ | ⟨s,L⟩
  · rfl
  cases h : extMulBasis L C <;> simp [value,extMulOpt,coprodCoeff,h,mul_assoc]

lemma rightValue (v : List Nat → Int) (A : List Nat) (x : Option (Int × List Nat)) :
    value v (extMulOptR A x) = (match x with
         | none => 0
         | some (s, BC) => s * coprodCoeff v A BC) := by
  rcases x with _ | ⟨s,L⟩
  · rfl
  cases h : extMulBasis A L <;> simp [value,extMulOptR,coprodCoeff,h,mul_left_comm,mul_comm]

lemma primitive (v : List Nat → Int) :
    IsPrimitive v ↔ ∀ I : List Nat, StrictlySorted I → I.length ≠ 1 → v I = 0 := by
  constructor
  · rintro ⟨e,h⟩ (_ | ⟨a, _ | ⟨b,L⟩⟩) hs hn
    · exact e
    · simp at hn
    rw [StrictlySorted] at hs
    have t := h [a] (b :: L) (by simp [StrictlySorted]) hs.2 (by simp) (by simp)
    simpa [coprodCoeff,extMulBasis,hs.1] using t
  intro h
  refine ⟨h [] (by simp [StrictlySorted]) (by simp), ?_⟩
  intro A B ha hb ea eb
  rcases spec A B ((sorted A).mp ha) ((sorted B).mp hb) with ⟨_,r⟩ | ⟨_,L,hl,p,r⟩
  · simp [coprodCoeff,r]
  have z : L.length ≠ 1 := by
    rw [p.length_eq,List.length_append]
    have := List.length_pos_iff.mpr ea
    have := List.length_pos_iff.mpr eb
    omega
  simp [coprodCoeff,r,h L ((sorted L).mpr hl) z]

end OMA.Aux_mo_95088

open OMA.S_mo_95088 OMA.Aux_mo_95088

theorem OMA.solution : type_of% @OMA.S_mo_95088.main := by
  refine ⟨?_, ?_, ⟨primitive, ?_⟩, ?_⟩
  · intro I J hi hj
    have u := (sorted I).mp hi
    have v := (sorted J).mp hj
    have self : I ≠ [] → extMulBasis I I = none := by
      cases I <;> simp [extMulBasis]
    refine ⟨?_, ?_, ?_, self⟩
    · intro s K h
      rcases spec I J u v with ⟨_,r⟩ | ⟨_,L,q,p,r⟩
      · simp [r] at h
      rw [r] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨(sorted _).mpr q, by rw [p.length_eq,List.length_append],
        by rw [degree,p.sum_eq,List.sum_append,degree,degree], neg_one_pow_eq_or _ _⟩
    · rcases spec I J u v with ⟨d,r⟩ | ⟨d,_,_,_,r⟩ <;>
        rcases spec J I v u with ⟨f,t⟩ | ⟨f,_,_,_,t⟩ <;>
        rw [List.disjoint_comm] at f <;> simp_all only [not_true_eq_false,reduceCtorEq]
    · intro oi oj s K h
      rcases spec I J u v with ⟨_,r⟩ | ⟨d,L,q,p,r⟩
      · simp [r] at h
      rw [r] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases spec J I v u with ⟨f,_⟩ | ⟨_,M,w,m,t⟩
      · exact (f (List.disjoint_comm.mp d)).elim
      rw [t,swapSign d oi oj,unique w q (m.trans (p.trans List.perm_append_comm).symm)]
  · intro I J K hi hj hk
    refine ⟨by rw [extMulBasis], ?_, assoc ((sorted _).mp hi) ((sorted _).mp hj) ((sorted _).mp hk)⟩
    cases I <;> rw [extMulBasis]
  · intro v A B C ha hb hc
    have h := congrArg (value v) (assoc ((sorted _).mp ha) ((sorted _).mp hb) ((sorted _).mp hc))
    rw [leftValue,rightValue] at h
    exact h
  · constructor <;> rfl

