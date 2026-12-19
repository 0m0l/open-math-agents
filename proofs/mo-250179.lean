import OMAStatements.S_mo_250179
import Mathlib

-- Problem: mo-250179
-- Upstream: https://mathoverflow.net/questions/250179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_250179
open SimpleGraph Walk OMA.S_mo_250179
variable {V : Type} {G : SimpleGraph V} {σ : V → V → Bool} {a b c : V}

lemma parAdd (s : V → V → Bool) (p : G.Walk a b) (q : G.Walk b c) :
    walkParity s (p.append q) = (walkParity s p ^^ walkParity s q) := by
  induction p <;> simp_all [walkParity]

lemma parRev (hs : ∀ x y, σ x y = σ y x) (p : G.Walk a b) :
    walkParity σ p.reverse = walkParity σ p := by
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    rw [reverse_cons, parAdd, ih, walkParity]
    simp [walkParity, hs y x, Bool.xor_comm]

lemma simplifyWalk (hs : ∀ x y, σ x y = σ y x)
    (he : ∀ x (p : G.Walk x x), p.IsCycle → walkParity σ p = false)
    (p : G.Walk a b) : ∃ q : G.Walk a b, q.IsPath ∧ walkParity σ p = walkParity σ q := by
  induction p with
  | nil => exact ⟨nil, by simp, rfl⟩
  | @cons x y z h p ih =>
    obtain ⟨q,hq,e⟩ := ih
    rw [walkParity, e]
    by_cases hx : x ∈ q.support
    · obtain ⟨r,t,hr,ht,rfl⟩ := hq.mem_support_iff_exists_append.mp hx
      have hh : walkParity σ (cons h r) = false := by
        by_cases hl : 3 ≤ (cons h r).length
        · exact he _ _ (isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hr, hl⟩)
        cases r with
        | nil => exact (h.ne rfl).elim
        | cons g r =>
          cases r with
          | nil => simp [walkParity, hs x y]
          | cons => simp at hl
      rw [walkParity] at hh
      exact ⟨t, ht, by rw [parAdd, ← Bool.xor_assoc, hh]; simp⟩
    exact ⟨cons h q, (cons_isPath_iff ..).mpr ⟨hq,hx⟩, rfl⟩

lemma cycles (hs : ∀ x y, σ x y = σ y x) :
    IsBalanced G σ ↔ ∀ x (p : G.Walk x x), p.IsCycle → walkParity σ p = false := by
  constructor
  · rintro ⟨f,h⟩ x p _
    have aux : ∀ {u v} (q : G.Walk u v), walkParity σ q = (f u ^^ f v) := by
      intro u v q
      induction q with
      | nil => simp [walkParity]
      | cons g q ih => rw [walkParity, h _ _ g, ih]; simp
    simp [aux]
  intro he
  classical
  let root (x : V) := (G.connectedComponentMk x).out
  have reach (x : V) : G.Reachable x (root x) :=
    ConnectedComponent.exact (G.connectedComponentMk x).out_eq.symm
  let p (x : V) := (reach x).some
  refine ⟨fun x => walkParity σ (p x), fun x y h => ?_⟩
  have aux {u v} (q : G.Walk x u) (r : G.Walk y v) (e : u = v) :
      σ x y = (walkParity σ q ^^ walkParity σ r) := by
    subst v
    obtain ⟨t,ht,eq⟩ := simplifyWalk hs he (cons h (r.append q.reverse))
    rw [walkParity, parAdd, parRev hs, (isPath_iff_nil.mp ht).eq_nil, walkParity] at eq
    revert eq
    cases σ x y <;> cases walkParity σ q <;> cases walkParity σ r <;> decide
  exact aux (p x) (p y) (congrArg Quot.out (ConnectedComponent.sound h.reachable))

lemma constantOn {H : SimpleGraph V} {s : Set V} (hc : (H.induce s).Connected)
    (f : V → Bool) (hf : ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → f x = f y) :
    ∃ k, ∀ x ∈ s, f x = k := by
  obtain ⟨u⟩ := hc.nonempty
  refine ⟨f u, fun x hx => ?_⟩
  have aux {v w : s} (p : (H.induce s).Walk v w) : f v = f w := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hf _ (Subtype.property _) _ (Subtype.property _) h).trans ih
  exact aux (hc (⟨x,hx⟩ : s) u).some

abbrev K := (⊤ : SimpleGraph (Fin 3))

lemma obstruction (hb : IsBalanced G σ) : ¬ IsSignedMinor K oddSign G σ := by
  obtain ⟨f,h⟩ := hb
  rintro ⟨g,S,_,_,hc,he⟩
  let F (x : V) := f x ^^ g x
  have eq (x y) (e : G.Adj x y) : switchSign σ g x y = (F x ^^ F y) := by
    unfold switchSign F
    rw [h _ _ e]
    cases f x <;> cases f y <;> cases g x <;> cases g y <;> rfl
  choose k hk using fun i => constantOn (hc i) F (by
    intro x _ y _ e
    have t := e.2.1
    rw [eq _ _ e.1] at t
    simpa using t)
  have diff (i j) (ne : i ≠ j) : k i ≠ k j := by
    obtain ⟨x,hx,y,hy,e,t⟩ := he i j ne
    rw [eq _ _ e, hk i x hx, hk j y hy] at t
    simpa [oddSign] using t
  exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False) _ _ _
    (diff 0 1 (by decide)) (diff 1 2 (by decide)) (diff 0 2 (by decide))

lemma switchedPath (hs : ∀ x y, σ x y = σ y x) (p : G.Walk a b) (hp : p.IsPath) :
    ∃ f : V → Bool, f a = walkParity σ p ∧ f b = false ∧
      ∀ g : V → Bool, (∀ x ∈ p.support, g x = f x) →
        ∃ q : (evenSubgraph G (switchSign σ g)).Walk a b, q.support = p.support := by
  classical
  induction p with
  | nil => exact ⟨fun _ => false,rfl,rfl,fun _ _ => ⟨nil,rfl⟩⟩
  | @cons x y z h p ih =>
    obtain ⟨ht,hx⟩ := (cons_isPath_iff ..).mp hp
    obtain ⟨f,fy,fz,hf⟩ := ih ht
    let F (w : V) := if w = x then walkParity σ (cons h p) else f w
    have agree (w) (hw : w ∈ p.support) : F w = f w :=
      if_neg (by rintro rfl; contradiction)
    refine ⟨F, by simp [F], (agree _ p.end_mem_support).trans fz, fun g hg => ?_⟩
    have gg (w) (hw : w ∈ p.support) : g w = f w :=
      (hg _ (by simp [hw])).trans (agree _ hw)
    obtain ⟨q,hq⟩ := hf g gg
    have gx : g x = (σ x y ^^ walkParity σ p) := by
      rw [hg _ (by simp)]
      simp [F, walkParity]
    have gy := (gg _ p.start_mem_support).trans fy
    have e : (evenSubgraph G (switchSign σ g)).Adj x y :=
      ⟨h, by simp [switchSign,gx,gy], by rw [switchSign, hs y x, Bool.xor_comm (g y)]; simp [gx,gy]⟩
    exact ⟨cons e q, by simp [hq]⟩

lemma singleConn (H : SimpleGraph V) (x : V) : (H.induce {x}).Connected := by
  simp

lemma triangle {d : V} (hs : ∀ x y, σ x y = σ y x)
    (ab : G.Adj a b) (bc : G.Adj b c) (ad : G.Adj a d)
    (p : G.Walk d c) (hp : p.IsPath) (ha : a ∉ p.support) (hb : b ∉ p.support)
    (odd : (σ a b ^^ (σ b c ^^ (walkParity σ p ^^ σ a d))) = true) :
    IsSignedMinor K oddSign G σ := by
  classical
  obtain ⟨f,fd,fc,hf⟩ := switchedPath hs p hp
  let g (x : V) := if x = a then !(σ a d ^^ walkParity σ p) else
    if x = b then !σ b c else f x
  have agree (x) (hx : x ∈ p.support) : g x = f x := by
    have na : x ≠ a := by rintro rfl; contradiction
    have nb : x ≠ b := by rintro rfl; contradiction
    simp [g,na,nb]
  obtain ⟨q,hq⟩ := hf g agree
  have ga : g a = !(σ a d ^^ walkParity σ p) := by simp [g]
  have gb : g b = !σ b c := by simp [g,ab.ne.symm]
  have gc := (agree c p.end_mem_support).trans fc
  have gd := (agree d p.start_mem_support).trans fd
  let S : Fin 3 → Set V := ![{a},{b},{x | x ∈ p.support}]
  refine ⟨g,S,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨d,p.start_mem_support⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
    all_goals
      simp [S,ab.ne,ab.ne.symm,ha,hb] at ne ⊢
  · intro i
    fin_cases i
    · exact singleConn _ a
    · exact singleConn _ b
    · have h := q.connected_induce_support
      rw [hq] at h
      exact h
  · let R (i j : Fin 3) := ∃ x ∈ S i, ∃ y ∈ S j, G.Adj x y ∧ switchSign σ g x y = true
    have sym (i j) : R i j → R j i := by
      rintro ⟨x,hx,y,hy,e,t⟩
      exact ⟨y,hy,x,hx,e.symm,by rw [switchSign, hs y x, Bool.xor_comm (g y)]; exact t⟩
    have u : R 0 1 := by
      refine ⟨a,rfl,b,rfl,ab,?_⟩
      rw [switchSign,ga,gb]
      revert odd
      cases σ a b <;> cases σ b c <;> cases σ a d <;> cases walkParity σ p <;> decide
    have v : R 1 2 := ⟨b,rfl,c,p.end_mem_support,bc,by simp [switchSign,gb,gc]⟩
    have w : R 0 2 := by
      refine ⟨a,rfl,d,p.start_mem_support,ad,?_⟩
      rw [switchSign,ga,gd]
      cases σ a d <;> cases walkParity σ p <;> rfl
    intro i j e
    change i ≠ j at e
    change R i j
    fin_cases i <;> fin_cases j <;>
      first | exact (e rfl).elim | exact u | exact v | exact w | exact sym _ _ u | exact sym _ _ v | exact sym _ _ w

lemma oddMinor (hs : ∀ x y, σ x y = σ y x) (t : G.Walk a a)
    (ht : t.IsCycle) (ho : walkParity σ t = true) : IsSignedMinor K oddSign G σ := by
  cases t with
  | nil => exact (not_isCycle_nil ht).elim
  | @cons _ b _ ab r =>
    cases r with
    | nil => exact (ab.ne rfl).elim
    | @cons _ c _ bc r =>
      have len := (isCycle_iff_isPath_tail_and_le_length.mp ht).2
      have path := ((cons_isCycle_iff ..).mp ht).1
      obtain ⟨hr,hb⟩ := (cons_isPath_iff ..).mp path
      have aux (q : G.Walk a c) (eq : r = q.reverse) : IsSignedMinor K oddSign G σ := by
        subst r
        cases q with
        | nil => simp at len
        | @cons _ d _ ad p =>
          have hh := hr.reverse
          rw [reverse_reverse] at hh
          obtain ⟨hp,ha⟩ := (cons_isPath_iff ..).mp hh
          apply triangle hs ab bc ad p hp ha
          · simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons,not_or] at hb
            exact hb.2
          rw [walkParity, walkParity, parRev hs, walkParity, Bool.xor_comm (σ a d)] at ho
          exact ho
      exact aux r.reverse (reverse_reverse _).symm

lemma signed (hs : ∀ x y, σ x y = σ y x) :
    ¬ IsSignedMinor K oddSign G σ ↔ IsBalanced G σ := by
  refine ⟨fun h => (cycles hs).mpr ?_, obstruction⟩
  intro x t ht
  exact Bool.eq_false_iff.mpr fun e => h (oddMinor hs t ht e)

lemma forgetSign (h : IsSignedMinor K oddSign G σ) : IsMinor K G := by
  obtain ⟨g,S,hn,hd,hc,he⟩ := h
  refine ⟨S,hn,hd,fun i => Connected.mono ?_ (hc i),?_⟩
  · intro x y e
    exact e.1
  intro i j e
  obtain ⟨x,hx,y,hy,gxy,_⟩ := he i j e
  exact ⟨x,hx,y,hy,gxy⟩

lemma forest (hg : G.IsAcyclic) (hs : ∀ x y, σ x y = σ y x) :
    ¬ IsSignedMinor K oddSign G σ :=
  (signed hs).mpr ((cycles hs).mpr fun _ _ h => (hg _ h).elim)

lemma unsigned : ¬ IsMinor K G ↔ G.IsAcyclic := by
  classical
  constructor
  · intro h x t ht
    cases t with
    | nil => exact (not_isCycle_nil ht).elim
    | @cons _ y _ e p =>
      let s (a b : V) := decide (s(a,b) = s(x,y))
      have hs (a b) : s a b = s b a := by unfold s; rw [Sym2.eq_swap (a := a) (b := b)]
      have aux {a b} (q : G.Walk a b) (hq : s(x,y) ∉ q.edges) : walkParity s q = false := by
        induction q with
        | nil => rfl
        | cons g q ih =>
          simp only [edges_cons,List.mem_cons,not_or] at hq
          rw [walkParity, ih hq.2, Bool.xor_false]
          exact decide_eq_false (Ne.symm hq.1)
      apply h
      apply forgetSign (oddMinor hs (cons e p) ht ?_)
      rw [walkParity,aux p ((cons_isCycle_iff ..).mp ht).2]
      simp [s]
  · rintro hg ⟨S,hn,hd,hc,he⟩
    let s (x y : V) := decide (∃ i, x ∈ S i ∧ y ∈ S i) |>.not
    have hs (x y) : s x y = s y x := by simp [s,and_comm]
    apply forest hg hs
    refine ⟨fun _ => false,S,hn,hd,fun i => Connected.mono ?_ (hc i),?_⟩
    · intro x y e
      have t : s x y = false := by
        simp only [s,Bool.not_eq_false',decide_eq_true_eq]
        exact ⟨i,x.property,y.property⟩
      exact ⟨e,by simp [switchSign,t],by simp [switchSign,hs (y : V) x,t]⟩
    intro i j e
    obtain ⟨x,hx,y,hy,gxy⟩ := he i j e
    refine ⟨x,hx,y,hy,gxy,?_⟩
    have no : ¬ ∃ k, x ∈ S k ∧ y ∈ S k := by
      rintro ⟨k,hk,hl⟩
      by_cases ik : i = k
      · subst k
        exact Set.disjoint_left.mp (hd i j e) hl hy
      exact Set.disjoint_left.mp (hd i k ik) hx hk
    simp [switchSign,oddSign,s,no]

lemma bip : IsBalanced G oddSign ↔ G.IsBipartite := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨Coloring.mk (fun x => if f x then (1 : Fin 2) else 0) ?_⟩
    intro x y e
    have t := h x y e
    unfold oddSign at t
    revert t
    cases f x <;> cases f y <;> decide
  rintro ⟨f⟩
  refine ⟨fun x => decide (f x = 1), fun x y e => ?_⟩
  exact (by decide : ∀ i j : Fin 2, i ≠ j → true = (decide (i = 1) ^^ decide (j = 1)))
    _ _ (f.valid e)

lemma complete (n : ℕ) (hn : 3 ≤ n) :
    IsSignedMinor K oddSign (⊤ : SimpleGraph (Fin n)) oddSign := by
  let f := Fin.castLEEmb hn
  refine ⟨fun _ => false, fun i => {f i}, fun i => ⟨_,rfl⟩, ?_, fun i => singleConn _ _, ?_⟩
  · intro i j ne
    exact Set.disjoint_singleton.mpr (f.injective.ne ne)
  · intro i j e
    exact ⟨_,rfl,_,rfl,f.injective.ne e,rfl⟩

end OMA.Aux_mo_250179

open OMA.Aux_mo_250179 OMA.S_mo_250179

theorem OMA.solution : type_of% @OMA.S_mo_250179.main := by
  refine ⟨fun _ _ => unsigned, fun _ _ _ hs => ⟨signed hs, cycles hs⟩,
    fun _ _ => (signed (fun _ _ => rfl)).trans bip, fun _ _ _ hs hg => forest hg hs, ?_⟩
  intro n hn
  exact ⟨obstruction ⟨fun _ => false,fun _ _ _ => rfl⟩,
    forgetSign (complete n hn), complete n hn⟩
