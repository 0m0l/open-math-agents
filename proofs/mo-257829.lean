import OMAStatements.S_mo_257829
import Mathlib

-- Problem: mo-257829
-- Upstream: https://mathoverflow.net/questions/257829
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_257829
open OMA.S_mo_257829

lemma lower (n : Nat) : n ≤ tri n := by
  induction n <;> simp [tri]

lemma inv (a b : Nat) : unpair (pair a b) = (a,b) := by
  have aux (s : Nat) (hs : a+b < s) : unpairStep (pair a b) s = (a,b) := by
    induction s with
    | zero => omega
    | succ s ih =>
      rw [unpairStep]
      by_cases h : s = a+b
      · subst s
        simp [pair, tri, show tri (a+b) + b < tri (a+b) + (a+b+1) by omega]
      · have ht : tri (a+b+1) ≤ tri s := by
          apply monotone_nat_of_le_succ (f := tri) _ (show a+b+1 ≤ s by omega)
          intro n
          rw [tri]
          omega
        rw [tri] at ht
        rw [if_neg (by unfold pair; omega)]
        exact ih (by omega)
  apply aux
  unfold pair
  have := lower (a+b)
  omega

lemma dec (u : List Nat) : decodeSeq (codeSeq u) = u := by
  suffices ∀ f, codeSeq u ≤ f → decodeSeqAux f (codeSeq u) = u from this _ le_rfl
  induction u with
  | nil => intro f _; cases f <;> rfl
  | cons a u ih =>
    intro f h
    cases f with
    | zero => simp [codeSeq] at h
    | succ f =>
      rw [codeSeq, decodeSeqAux, inv]
      exact congrArg (List.cons a) (ih f (by unfold codeSeq pair at h; omega))

lemma proj (a b : Baire) :
    fstBaire (pairBaire a b) = a ∧ sndBaire (pairBaire a b) = b := by
  constructor <;> funext n <;> simp [fstBaire, sndBaire, pairBaire,
    show (2*n+1)/2 = n by omega]

lemma same {f : Baire} {x y : Nat}
    (h : ∃ k, f k = x+1 ∧ ∀ j, j < k → f j = 0)
    (g : ∃ k, f k = y+1 ∧ ∀ j, j < k → f j = 0) : x = y := by
  obtain ⟨k,h,z⟩ := h
  obtain ⟨l,g,w⟩ := g
  rcases lt_trichotomy k l with t|t|t
  · have := w k t; omega
  · subst l; omega
  · have := z l t; omega

lemma pref {a b : Baire} {m : Nat} :
    prefixList a m = prefixList b m ↔ EqOnPrefix a b m := by
  induction m with
  | zero => simp [prefixList, EqOnPrefix]
  | succ m ih =>
    rw [prefixList, prefixList, List.append_singleton_inj, ih] 
    exact ⟨fun ⟨h,g⟩ i hi => by
      by_cases e : i = m
      · exact e.symm ▸ g
      · exact h i (by omega), fun h => ⟨fun i hi => h i (by omega), h m (by omega)⟩⟩

def Local (R : Baire → Baire → Prop) : Prop :=
  ∀ a b, R a b → ∀ n, ∃ m, ∀ c d, R c d → EqOnPrefix a c m → b n = d n

lemma loc (e : Baire) : Local (KleeneApplies e) := by
  intro a b h n
  obtain ⟨k,hk,hz⟩ := h n
  refine ⟨k, fun c d g t => same (f := fun j => e (codeSeq (n :: prefixList c j))) ?_ (g n)⟩
  refine ⟨k, ?_, ?_⟩
  · rwa [← pref.mpr t]
  · intro j hj
    rw [← pref.mpr (show EqOnPrefix a c j from fun i hi => t i (by omega))]
    exact hz j hj

lemma rep (R : Baire → Baire → Prop) (h : Local R) :
    ∃ e, ∀ a b, R a b → KleeneApplies e a b := by
  classical
  let P (n : Nat) (u : List Nat) (v : Nat) :=
    ∀ a b, R a b → prefixList a u.length = u → b n = v
  let F (n : Nat) (u : List Nat) := if t : ∃ v, P n u v then t.choose + 1 else 0
  refine ⟨fun z => F ((decodeSeq z).headD 0) (decodeSeq z).tail, ?_⟩
  intro a b hab n
  have len (k : Nat) : (prefixList a k).length = k := by
    induction k <;> simp_all only [prefixList, List.length_append, List.length_cons, List.length_nil]
  obtain ⟨m,hm⟩ := h a b hab n
  have ex : ∃ k, ∃ v, P n (prefixList a k) v := by
    refine ⟨m,b n,fun c d g t => (hm c d g (pref.mp ?_)).symm⟩
    rw [len] at t
    exact t.symm
  refine ⟨Nat.find ex, ?_, ?_⟩
  · simp only [dec, List.headD_cons, List.tail_cons, F, dif_pos (Nat.find_spec ex)]
    exact congrArg Nat.succ ((Nat.find_spec ex).choose_spec a b hab (by rw [len])).symm
  · intro j hj
    simp only [dec, List.headD_cons, List.tail_cons, F, dif_neg (Nat.find_min ex hj)]

lemma indexer (f : Baire) : ∃ e, ∀ a : Baire, KleeneApplies e a (fun n => a (f n)) := by
  obtain ⟨e,h⟩ := rep (fun a b => b = fun n => a (f n)) (by
    rintro a _ rfl n
    exact ⟨f n+1, by rintro c _ rfl t; exact t _ (by omega)⟩)
  exact ⟨e,fun a => h a _ rfl⟩

lemma many {R : Baire → Baire → Prop} (h : Local R) {a b} (g : R a b) (k : Nat) :
    ∃ m, ∀ c d, R c d → EqOnPrefix a c m → EqOnPrefix b d k := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ _ i hi => by omega⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨l,hl⟩ := h a b g k
    refine ⟨max m l, fun c d t u i hi => ?_⟩
    by_cases e : i = k
    · subst i; exact hl c d t (fun j hj => u j (by omega))
    · exact hm c d t (fun j hj => u j (by omega)) i (by omega)

def shift (i : Nat) (z : Nat) :=
  codeSeq ((2 * (decodeSeq z).headD 0 + i) :: (decodeSeq z).tail)

lemma splitAp {e a b} (h : KleeneApplies e a b) (i : Nat) :
    KleeneApplies (e ∘ shift i) a (fun n => b (2*n+i)) := by
  intro n
  simp only [Function.comp_apply, shift, dec, List.headD_cons, List.tail_cons]
  exact h _

lemma uniformAC : ∃ E, ∀ R e, RealizesForallExistsBaire R e →
    ∃ out, KleeneApplies E e out ∧ RealizesAC11Concl R out := by
  obtain ⟨E,h⟩ := indexer (pairBaire (shift 0) (shift 1))
  refine ⟨E, fun R e g => ⟨pairBaire (e ∘ shift 0) (e ∘ shift 1), ?_,
    e ∘ shift 0, e ∘ shift 1, rfl, ?_⟩⟩
  · have eq : pairBaire (e ∘ shift 0) (e ∘ shift 1) =
        fun n => e (pairBaire (shift 0) (shift 1) n) := by
      funext n
      unfold pairBaire
      split <;> rfl
    rw [eq]
    exact h e
  · intro a
    obtain ⟨b,s,t,u⟩ := g a
    refine ⟨b,s,?_,?_,u⟩
    · rw [← (proj b s).1]
      exact splitAp t 0
    · rw [← (proj b s).2]
      exact splitAp t 1

lemma weak (R : Baire → Baire → Nat → Prop) (e : Baire)
    (h : RealizesForallExistsNat R e) (a : Baire) :
    ∃ n m, ∀ b, EqOnPrefix a b m →
      ∃ s, KleeneApplies e b (pairBaire (fun _ => n) s) ∧ R s b n := by
  obtain ⟨n,s,t,_⟩ := h a
  obtain ⟨m,g⟩ := loc e a _ t 0
  refine ⟨n,m,fun b hb => ?_⟩
  obtain ⟨l,r,v,w⟩ := h b
  have eq : n = l := g b _ v hb
  exact eq.symm ▸ (show ∃ s, KleeneApplies e b (pairBaire (fun _ => l) s) ∧ R s b l from ⟨r,v,w⟩)

def test (a : Baire) (n : Nat) :=
  (n = 0 ∧ ∃ i, a i ≠ 0) ∨ (n ≠ 0 ∧ ∀ i, a i = 0)

lemma fail : ¬ ∃ n m, ∀ b, EqOnPrefix (fun _ => 0) b m → test b n := by
  rintro ⟨n,m,h⟩
  have t := h (fun _ => 0) (fun _ _ => rfl)
  simp [test] at t
  have g := h (fun i => if i = m then 1 else 0) (fun i hi => (if_neg hi.ne).symm)
  rcases g with g|g
  · exact t g.1
  · simpa using g.2 m

lemma neg (w : WC_N) (l : LPO) : False := by
  apply fail
  apply w test
  intro a
  rcases l a with h|h
  · exact ⟨0,.inl ⟨rfl,h⟩⟩
  · exact ⟨1,.inr ⟨by decide,h⟩⟩

lemma ten (h : AC_11_cont) : AC_10_cont := by
  intro R g
  obtain ⟨e,t⟩ := h (fun a b => R a (b 0)) (fun a => by
    obtain ⟨n,u⟩ := g a
    exact ⟨fun _ => n,u⟩)
  refine ⟨fun z => e (codeSeq (0 :: decodeSeq z)), fun a => ?_⟩
  obtain ⟨b,v,w⟩ := t a
  refine ⟨b 0,?_,w⟩
  simp only [KleeneVal, dec]
  exact v 0

lemma wc (h : AC_10_cont) : WC_N := by
  intro R g a
  obtain ⟨e,t⟩ := h R g
  obtain ⟨n,⟨k,v,w⟩,_⟩ := t a
  refine ⟨n,k,fun b hb => ?_⟩
  obtain ⟨l,u,r⟩ := t b
  have eq : n = l := by
    apply same (f := fun j => e (codeSeq (prefixList b j))) _ u
    refine ⟨k,by rwa [← pref.mpr hb],fun j hj => ?_⟩
    rw [← pref.mpr (show EqOnPrefix a b j from fun i hi => hb i (by omega))]
    exact w j hj
  rwa [eq]

lemma fan (bi : BI_D) : FT_D := by
  intro P bar
  let f : Nat → Nat := fun n => n % 2
  let Q (u : List Nat) := ∃ N, ∀ a, IsBinSeq a → prefixList a u.length = u.map f →
    ∃ k, k ≤ N ∧ P (prefixList a k) = true
  suffices Q [] by
    obtain ⟨N,h⟩ := this
    exact ⟨N,fun a g => h a g rfl⟩
  apply bi (fun u => P (u.map f)) Q
  · intro a
    obtain ⟨n,h⟩ := bar (f ∘ a) (by intro i; simp only [Function.comp_apply, f]; omega)
    have eq : (prefixList a n).map f = prefixList (f ∘ a) n := by
      clear h
      induction n <;> simp_all only [prefixList, List.map_nil, List.map_append,
        List.map_cons, Function.comp_apply]
    exact ⟨n,by change P ((prefixList a n).map f) = true; rwa [eq]⟩
  · intro u hu
    exact ⟨u.length,fun a _ h => ⟨_,le_rfl,by rwa [h]⟩⟩
  · intro u ih
    obtain ⟨N,h⟩ := ih 0
    obtain ⟨M,g⟩ := ih 1
    refine ⟨max N M,fun a b t => ?_⟩
    rcases b u.length with e|e
    · obtain ⟨k,l,r⟩ := h a b (by
        simp only [List.length_append, List.length_cons, List.length_nil, prefixList,
          List.map_append, List.map_cons, List.map_nil, t, e]
        rfl)
      exact ⟨k,by omega,r⟩
    · obtain ⟨k,l,r⟩ := g a b (by
        simp only [List.length_append, List.length_cons, List.length_nil, prefixList,
          List.map_append, List.map_cons, List.map_nil, t, e]
        rfl)
      exact ⟨k,by omega,r⟩

lemma bounded (P : List Nat → Bool) (Q : List Nat → Prop)
    (bar : IsBoundedDecBar P) (base : ∀ u, P u = true → Q u)
    (step : IsHereditary Q) : Q [] := by
  obtain ⟨N,h⟩ := bar
  by_contra bad
  have grow (n : Nat) : ∃ a : Baire, ∀ k, k ≤ n → ¬ Q (prefixList a k) := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0,fun k hk => by rw [Nat.eq_zero_of_le_zero hk]; exact bad⟩
    | succ n ih =>
      obtain ⟨a,t⟩ := ih
      have g := mt (step _) (t n le_rfl)
      push Not at g
      obtain ⟨x,g⟩ := g
      let b : Baire := fun i => if i = n then x else a i
      have eq (k : Nat) (hk : k ≤ n) : prefixList b k = prefixList a k :=
        pref.mpr fun i hi => if_neg (by omega)
      refine ⟨b,fun k hk => ?_⟩
      by_cases l : k ≤ n
      · rw [eq k l]; exact t k l
      · have : k = n+1 := by omega
        rw [this, prefixList, eq n le_rfl, show b n = x by simp [b]]
        exact g
  obtain ⟨a,t⟩ := grow N
  obtain ⟨k,l,r⟩ := h a
  exact t k l (base _ r)

end OMA.Aux_mo_257829

open OMA.S_mo_257829 OMA.Aux_mo_257829

theorem OMA.solution : type_of% @OMA.S_mo_257829.main := by
  refine ⟨⟨dec,proj,?_,?_,?_,?_,?_,?_,?_⟩,⟨uniformAC,weak,fun _ h => h⟩,
    ⟨ten,wc,neg,fun h => neg (wc (ten h))⟩,⟨fan,bounded,?_⟩,?_⟩
  · intro e a x y h g
    exact same (f := fun k => e (codeSeq (prefixList a k))) h g
  · intro e a b c h g
    funext n
    exact same (f := fun k => e (codeSeq (n :: prefixList a k))) (h n) (g n)
  · exact indexer id
  · intro b
    obtain ⟨e,h⟩ := rep (fun _ c => c = b) (by
      rintro a _ rfl n
      exact ⟨0,by rintro c _ rfl _; rfl⟩)
    exact ⟨e,fun a => h a b rfl⟩
  · obtain ⟨e,h⟩ := indexer (fun n => 2*n)
    obtain ⟨f,g⟩ := indexer (fun n => 2*n+1)
    refine ⟨e,f,fun a b => ?_,fun a b => ?_⟩
    · have t : KleeneApplies e (pairBaire a b) (fstBaire (pairBaire a b)) := h _
      rwa [(proj a b).1] at t
    · have t : KleeneApplies f (pairBaire a b) (sndBaire (pairBaire a b)) := g _
      rwa [(proj a b).2] at t
  · intro e f
    obtain ⟨p,h⟩ := rep (fun a z => ∃ b c, KleeneApplies e a b ∧
        KleeneApplies f a c ∧ z = pairBaire b c) (by
      rintro a _ ⟨b,c,u,v,rfl⟩ n
      obtain ⟨m,t⟩ := loc e a b u (n/2)
      obtain ⟨l,w⟩ := loc f a c v (n/2)
      refine ⟨max m l,?_⟩
      rintro d _ ⟨x,y,r,s,rfl⟩ g
      unfold pairBaire
      split
      · exact t d x r (fun i hi => g i (by omega))
      · exact w d y s (fun i hi => g i (by omega)))
    exact ⟨p,fun a b c u v => h a _ ⟨b,c,u,v,rfl⟩⟩
  · intro e f
    obtain ⟨p,h⟩ := rep (fun a c => ∃ b, KleeneApplies f a b ∧ KleeneApplies e b c) (by
      rintro a c ⟨b,u,v⟩ n
      obtain ⟨m,t⟩ := loc e b c v n
      obtain ⟨k,w⟩ := many (loc f) u m
      refine ⟨k,?_⟩
      rintro d z ⟨y,r,s⟩ g
      exact t y z s (w d y r g))
    exact ⟨p,fun a b c u v => h a c ⟨b,u,v⟩⟩
  · intro bi P e Q bar base step
    apply bi P (fun u => ∃ r, Q r u) _ base step
    intro a
    obtain ⟨n,_,h⟩ := bar a
    exact ⟨n,h⟩
  · intro e h
    obtain ⟨n,m,t⟩ := weak (fun _ => test) e h (fun _ => 0)
    apply fail
    refine ⟨n,m,fun b g => ?_⟩
    obtain ⟨_,_,u⟩ := t b g
    exact u
