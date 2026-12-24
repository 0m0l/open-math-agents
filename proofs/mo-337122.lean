import OMAStatements.S_mo_337122
import Mathlib

-- Problem: mo-337122
-- Upstream: https://mathoverflow.net/questions/337122
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_337122
open OMA.S_mo_337122

lemma pick (dc : DependentChoice0) {α β : Type} [Encodable α] [Inhabited α]
    (R : α → β → Prop) (h : ∀ i, ∃ b, R i b) : ∃ f : α → β, ∀ i, R i (f i) := by
  let d := fun n => (Encodable.decode (α := α) n).getD default
  obtain ⟨b, hb⟩ := h (d 0)
  let S := fun x y : Nat × β => y.1 = x.1 + 1 ∧ R (d y.1) y.2
  have hs : ∀ x, ∃ y, S x y := by
    intro x
    obtain ⟨z, hz⟩ := h (d (x.1 + 1))
    exact ⟨(x.1 + 1, z), rfl, hz⟩
  obtain ⟨g, hg, step⟩ := dc _ S hs (0,b)
  have aux (n : Nat) : (g n).1 = n ∧ R (d n) (g n).2 := by
    induction n with
    | zero => rw [hg]; exact ⟨rfl, hb⟩
    | succ n ih =>
      have e := (step n).1.trans (congrArg Nat.succ ih.1)
      have hr : R (d (g (n+1)).1) (g (n+1)).2 := (step n).2
      rw [e] at hr
      exact ⟨e, hr⟩
  refine ⟨fun i => (g (Encodable.encode i)).2, fun i => ?_⟩
  simpa only [d, Encodable.encodek, Option.getD_some] using (aux (Encodable.encode i)).2

abbrev Word := List Bool

def grid : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => match grid n with
    | (0,k) => (k+1,0)
    | (j+1,k) => (j,k+1)

def row : Nat → Nat
  | 0 => 0
  | n+1 => row n + n + 1

lemma walk (m a b : Nat) (h : grid m = (a+b,0)) : grid (m+b) = (a,b) := by
  induction b generalizing a with
  | zero => exact h
  | succ b ih =>
    rw [Nat.add_succ, grid, ih (a+1) (by rw [h, show a + 1 + b = a + b.succ by omega])]

lemma startRow (n : Nat) : grid (row n) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row, grid, walk (row n) 0 n (by rw [Nat.zero_add]; exact ih)]

def code : Word → Nat
  | [] => 0
  | b :: w => (2 * code w + b.toNat) + 1

def readWord : Nat → Word
  | 0 => []
  | n+1 => decide (n % 2 = 1) :: readWord (n / 2)
termination_by n => n
decreasing_by omega

lemma read_code (w : Word) : readWord (code w) = w := by
  induction w with
  | nil => rw [code, readWord]
  | cons b w ih =>
    rw [code, readWord, show (2 * code w + b.toNat) / 2 = code w by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega, ih]
    congr 1
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

abbrev indexPair : Encodable (Nat × Word) where
  encode p := row (p.1 + code p.2) + code p.2
  decode n := some ((grid n).1, readWord (grid n).2)
  encodek := by
    rintro ⟨a,w⟩
    dsimp only
    rw [walk _ a (code w) (startRow _), read_code]



lemma fusion (dc : DependentChoice0) (em : LEM) (s : Word)
    (A : Cantor → Prop) (ha : IsComeager A) :
    HasPerfectSubset (fun x => cylinder s x ∧ A x) := by
  obtain ⟨F, nd, cover⟩ := ha
  let _ := indexPair
  obtain ⟨t, ht⟩ := pick dc (fun p : Nat × Word => fun u =>
    ∀ x, cylinder (p.2 ++ u) x → ¬ F p.1 x) (fun p => nd p.1 p.2)
  let w : Cantor → Nat → Word := fun x => Nat.rec s fun n a =>
    let b := a ++ [x n]
    b ++ t (n,b)
  have eqn (x : Cantor) (n : Nat) :
      w x (n+1) = w x n ++ [x n] ++ t (n,w x n ++ [x n]) := rfl
  have pref (x : Cantor) (i j : Nat) (h : i ≤ j) : w x i <+: w x j := by
    induction j, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j _ ih =>
      rw [eqn]
      exact ih.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
  have len (x : Cantor) (n : Nat) : n ≤ (w x n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [eqn]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  let f : Cantor → Cantor := fun x i => (w x (i+1))[i]'(len x (i+1))
  have cyl (x : Cantor) (n : Nat) : cylinder (w x n) (f x) := by
    intro i hi
    unfold f
    exact ((pref x (i+1) (max (i+1) n) (le_max_left _ _)).getElem (len x (i+1))).trans
      (((pref x n (max (i+1) n) (le_max_right _ _)).getElem hi).symm)
  have same (x y : Cantor) (n : Nat) (h : ∀ i, i < n → y i = x i) : w y n = w x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [eqn, eqn x, ih (fun i hi => h i (by omega)), h n (by omega)]
  have bit (x : Cantor) (n : Nat) : f x (w x n).length = x n := by
    have hc := cyl x (n+1)
    rw [eqn] at hc
    rw [hc _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_concat_length rfl]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y he
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih => rw [← bit x n, ← bit y n, same y x n ih, he]
  · intro x
    refine ⟨cyl x 0, ?_⟩
    rcases em (A (f x)) with h | h
    · exact h
    obtain ⟨n, hn⟩ := cover _ h
    exact (ht (n,w x n ++ [x n]) _ (cyl x (n+1)) hn).elim
  · intro x n
    refine ⟨n, fun y hy j hj => ?_⟩
    have hc := cyl y n
    rw [same x y n hy] at hc
    exact (hc j (hj.trans_le (len x n))).trans (cyl x n j (hj.trans_le (len x n))).symm

lemma avoid (dc : DependentChoice0) (em : LEM) (s : Word)
    {A : Cantor → Prop} (ha : IsMeager A) : ∃ x, cylinder s x ∧ ¬ A x := by
  obtain ⟨F, nd, cov⟩ := ha
  have hc : IsComeager (fun x => ¬ A x) := by
    refine ⟨F, nd, fun x h => ?_⟩
    exact (em (A x)).elim (cov x) (fun hn => (h hn).elim)
  obtain ⟨f, _, hf, _⟩ := fusion dc em s _ hc
  exact ⟨_, hf default⟩

lemma unc (dc : DependentChoice0) (em : LEM) (A : Cantor → Prop)
    (hp : HasPerfectSubset A) : ¬ IsCountable A := by
  rintro ⟨g, hg⟩
  obtain ⟨f, inj, hf, _⟩ := hp
  have h (n : Nat) : ∃ x : Cantor, ∀ y, f y = g n → y = x := by
    rcases em (∃ y, f y = g n) with ⟨x,hx⟩ | hn
    · exact ⟨x, fun y hy => inj (hy.trans hx.symm)⟩
    exact ⟨default, fun y hy => (hn ⟨y,hy⟩).elim⟩
  obtain ⟨p,hp⟩ := pick dc _ h
  let z : Cantor := fun i => !(p i i)
  obtain ⟨n,hn⟩ := hg _ (hf z)
  have he := congrFun (hp n z hn.symm) n
  exact Bool.not_ne_self _ he

def patch (p : Word) (x : Cantor) : Cantor :=
  fun i => if h : i < p.length then p[i] else x i

lemma inside (p : Word) (x : Cantor) : cylinder p (patch p x) :=
  fun _ hi => dif_pos hi

lemma tail (p : Word) (x : Cantor) : TailEquiv x (patch p x) :=
  ⟨p.length, fun i hi => by unfold patch; rw [dif_neg (Nat.not_lt.mpr hi)]⟩

lemma pull (p : Word) {F : Cantor → Prop} (nd : S_mo_337122.IsNowhereDense F) :
    S_mo_337122.IsNowhereDense (fun x => F (patch p x)) := by
  intro s
  let a := s ++ p
  have ha : p.length ≤ a.length := by unfold a; rw [List.length_append]; omega
  obtain ⟨t, ht⟩ := nd (p ++ a.drop p.length)
  refine ⟨p ++ t, fun x hx => ht _ ?_⟩
  rw [← List.append_assoc] at hx
  change cylinder (a ++ t) x at hx
  rw [List.append_assoc, ← List.drop_append_of_le_length ha]
  intro i hi
  by_cases h : i < p.length
  · rw [List.getElem_append_left h]
    exact inside p x i h
  · have le := Nat.le_of_not_gt h
    rw [List.getElem_append_right le, List.getElem_drop]
    simp only [List.length_append, List.length_drop] at hi
    have hi' : i < (a ++ t).length := by rw [List.length_append]; omega
    unfold patch
    rw [dif_neg h, hx i hi']
    congr 1
    omega

lemma spread {A : Cantor → Prop} (hm : IsMeager A) :
    IsMeager (fun x => ∃ p, A (patch p x)) := by
  obtain ⟨F,nd,cov⟩ := hm
  let _ := indexPair
  let d := fun n => (Encodable.decode (α := Nat × Word) n).getD default
  refine ⟨fun n x => F (d n).1 (patch (d n).2 x), fun n => pull _ (nd _), ?_⟩
  rintro x ⟨p,hp⟩
  obtain ⟨n,hn⟩ := cov _ hp
  exact ⟨Encodable.encode (n,p), by simpa only [d, Encodable.encodek, Option.getD_some]⟩

lemma small {A B : Cantor → Prop} (h : IsMeager A) (sub : ∀ x, B x → A x) :
    IsMeager B := by
  obtain ⟨F,nd,cov⟩ := h
  exact ⟨F,nd,fun x hx => cov x (sub x hx)⟩

lemma law (em : LEM) (A : Cantor → Prop) (inv : IsTailInvariant A)
    (bp : HasBaireProperty A) : IsMeager A ∨ IsComeager A := by
  obtain ⟨U,op,hm⟩ := bp
  rcases em (∃ x, U x) with ⟨x,hx⟩ | he
  · obtain ⟨s,_,hs⟩ := op x hx
    right
    exact small (spread hm) fun y hy =>
      ⟨s, Or.inr ⟨hs _ (inside s y), fun h => hy ((inv _ _ (tail s y)).mpr h)⟩⟩
  exact Or.inl (small hm fun x hx => Or.inl ⟨hx,fun h => he ⟨x,h⟩⟩)

lemma noSelector (dc : DependentChoice0) (em : LEM) (V : Cantor → Prop)
    (tr : IsE0Transversal V) : ¬ HasBaireProperty V := by
  rintro ⟨U,op,hm⟩
  obtain ⟨x,_,hx⟩ := avoid dc em [] (spread hm)
  obtain ⟨y,⟨n,hn⟩,hy⟩ := tr.1 x
  let p := List.ofFn (fun i : Fin n => y i)
  have he : patch p x = y := by
    funext i
    unfold patch
    split
    · simp [p]
    · rename_i h
      exact hn i (by simpa [p] using h)
  have uy : U y := by
    rcases em (U y) with h | h
    · exact h
    exact (hx ⟨p, by rw [he]; exact Or.inl ⟨hy,h⟩⟩).elim
  obtain ⟨s,_,hs⟩ := op y uy
  let z := fun b : Bool => patch (s ++ [b]) x
  have vz (b : Bool) : V (z b) := by
    have hu : U (z b) := hs _ fun i hi => by
      unfold z
      rw [inside (s ++ [b]) x i (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hi]
    rcases em (V (z b)) with h | h
    · exact h
    exact (hx ⟨s ++ [b], Or.inr ⟨hu,h⟩⟩).elim
  have te : TailEquiv (z false) (z true) := by
    refine ⟨s.length + 1, fun i hi => ?_⟩
    simp only [z, patch, List.length_append, List.length_cons, List.length_nil, dif_neg (Nat.not_lt.mpr hi)]
  have bit (b : Bool) : z b s.length = b := by
    unfold z
    rw [inside _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_concat_length rfl]
  have bad := congrFun (tr.2 _ _ (vz false) (vz true) te) s.length
  rw [bit,bit] at bad
  contradiction

lemma thin {A : Cantor → Prop} (hc : IsCountable A) : IsMeager A := by
  obtain ⟨f,hf⟩ := hc
  refine ⟨fun n x => f n = x, ?_, hf⟩
  intro n s
  refine ⟨[!(f n s.length)], ?_⟩
  rintro _ h rfl
  have bad := h s.length (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  rw [List.getElem_concat_length rfl] at bad
  exact Bool.not_ne_self _ bad.symm

lemma perfect (dc : DependentChoice0) (em : LEM) (A : Cantor → Prop)
    (hc : IsComeager A) : HasPerfectSubset A := by
  obtain ⟨f,inj,hf,cont⟩ := fusion dc em [] A hc
  exact ⟨f,inj,fun x => (hf x).2,cont⟩

end OMA.Aux_mo_337122

open OMA.S_mo_337122 OMA.Aux_mo_337122

theorem OMA.solution : type_of% @OMA.S_mo_337122.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dc em
    refine ⟨?_, ?_, perfect dc em, unc dc em⟩
    · intro s hm
      obtain ⟨_,h,hn⟩ := avoid dc em s hm
      exact hn h
    · rintro A ⟨⟨F,nd,cov⟩,⟨G,ng,cg⟩⟩
      have total : IsMeager (fun _ => True) := by
        refine ⟨fun n x => F n x ∨ G n x, ?_, ?_⟩
        · intro n s
          obtain ⟨u,hu⟩ := nd n s
          obtain ⟨v,hv⟩ := ng n (s ++ u)
          refine ⟨u ++ v, fun x hx => ?_⟩
          rw [← List.append_assoc] at hx
          exact fun h => h.elim (hu x fun i hi => by
            rw [hx i (by rw [List.length_append]; omega), List.getElem_append_left hi]) (hv x hx)
        · intro x _
          rcases em (A x) with h | h
          · obtain ⟨n,hn⟩ := cov x h
            exact ⟨n,Or.inl hn⟩
          obtain ⟨n,hn⟩ := cg x h
          exact ⟨n,Or.inr hn⟩
      obtain ⟨_,_,h⟩ := avoid dc em [] total
      exact h trivial
  · intro dc em
    refine ⟨law em, ?_⟩
    intro D A inv bp
    have ti : IsTailInvariant A := by
      rintro x y ⟨n,h⟩
      exact inv x y ⟨D.leT_of_tail _ _ ⟨n,h⟩,
        D.leT_of_tail _ _ ⟨n,fun i hi => (h i hi).symm⟩⟩
    have h := law em A ti bp
    exact ⟨h,fun hn => perfect dc em A (h.resolve_left hn)⟩
  · intro _ D
    refine ⟨fun a => thin (D.lower_countable a), fun a =>
      small (thin (D.lower_countable a)) (fun _ h => h.1), ?_, fun h A _ => h A⟩
    intro a x y h
    exact ⟨fun e => D.leT_trans a x y e h.1, fun e => D.leT_trans a y x e h.2⟩
  · intro dc em
    refine ⟨noSelector dc em, ?_⟩
    rintro allbp ⟨V,h⟩
    exact noSelector dc em V h (allbp V)
