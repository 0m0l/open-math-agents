import OMAStatements.S_oeis_a354568

namespace KneserProof
open SimpleGraph Equiv
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem hamiltonOfChain {a : V} {l : List V} (hc : (a :: l).IsChain G.Adj)
    (he : (a :: l).getLast (by simp) = a) (hu : l.Nodup)
    (hl : l.length = Fintype.card V) (hn : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  classical
  let w := Walk.ofSupport (a :: l) (by simp) hc
  let p : G.Walk a a := w.copy rfl he
  have hs : p.support = a :: l := by
    exact (Walk.support_copy w rfl he).trans (Walk.support_ofSupport _ hc)
  have hp : p.length = Fintype.card V := by
    simpa [hs, hl] using p.length_support.symm
  have h3 : 3 ≤ p.length := hp.symm ▸ hn
  have hne : ¬p.Nil := by
    intro h
    have := h.length_eq_zero
    omega
  refine fun _ => ⟨a, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, hp⟩⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, h3⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil p hne, hs]
  exact hu

theorem hamiltonOfOrbit (p : Perm V) (ha : ∀ x, G.Adj x (p x))
    (ht : ∀ x y, p.SameCycle x y) (hn : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  classical
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hc : p.IsCycleOn (↑(Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ]
    exact ⟨p.bijective.bijOn_univ, fun x _ y _ => ht x y⟩
  let f := fun i : Fin (Fintype.card V + 1) => (p ^ (i : ℕ)) a
  have hchain : (List.ofFn f).IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i _
    simpa [f, pow_succ'] using ha ((p ^ i) a)
  have hend : (List.ofFn f).getLast (by simp) = a := by
    rw [List.getLast_ofFn_succ]
    simpa [f] using hc.pow_card_apply (Finset.mem_univ a)
  simp only [List.ofFn_succ] at hchain hend
  refine hamiltonOfChain hchain ?_ ?_ (by simp) hn
  · simpa [f] using hend
  · apply List.nodup_ofFn.mpr
    intro i j hij
    change (p ^ (i.val + 1)) a = (p ^ (j.val + 1)) a at hij
    simp only [pow_succ', Perm.mul_apply, p.injective.eq_iff] at hij
    have hmod := (hc.pow_apply_eq_pow_apply (Finset.mem_univ a)).mp hij
    rw [Finset.card_univ] at hmod
    exact Fin.ext (hmod.eq_of_lt_of_lt i.isLt j.isLt)

end KneserProof

namespace KneserProof
open SimpleGraph Equiv
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem orbitClosed {p : Perm V} {s : V → Prop}
    (hs : ∀ x, s x → s (p x)) {x y : V} (h : p.SameCycle x y) (hx : s x) : s y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hs _ ih

theorem joinOrbits [DecidableEq V] (p : Perm V) {u v : V}
    (h : ¬ p.SameCycle u v) :
    let q := p * swap u v
    q.SameCycle u v ∧ ∀ x y, p.SameCycle x y → q.SameCycle x y := by
  let q := p * swap u v
  have hu : q u = p v := by simp [q]
  have hv : q v = p u := by simp [q]
  have ho (x : V) (hx : x ≠ u) (hy : x ≠ v) : q x = p x := by
    simp [q, swap_apply_of_ne_of_ne hx hy]
  have huv : q.SameCycle u v := by
    by_contra hn
    have cl : ∀ x, p.SameCycle v x ∧ q.SameCycle u x →
        p.SameCycle v (p x) ∧ q.SameCycle u (p x) := by
      rintro x ⟨h₁,h₂⟩
      have hxu : x ≠ u := fun e => h (e ▸ h₁.symm)
      have hxv : x ≠ v := fun e => hn (e ▸ h₂)
      exact ⟨h₁.apply_right, ho x hxu hxv ▸ h₂.apply_right⟩
    have hs : p.SameCycle v (p v) ∧ q.SameCycle u (p v) :=
      ⟨(Perm.SameCycle.refl p v).apply_right, hu ▸ (Perm.SameCycle.refl q u).apply_right⟩
    exact hn (orbitClosed (s := fun x => p.SameCycle v x ∧ q.SameCycle u x)
      cl hs.1.symm hs).2
  refine ⟨huv, fun x y hxy => ?_⟩
  apply orbitClosed (s := q.SameCycle x) _ hxy (.refl _ _)
  intro z hz
  by_cases zu : z = u
  · subst z
    rw [← hv]
    exact (hz.trans huv).apply_right
  by_cases zv : z = v
  · subst z
    rw [← hu]
    exact (hz.trans huv.symm).apply_right
  rw [← ho z zu zv]
  exact hz.apply_right

def Separate (e d : V × V) : Prop :=
  d.1 ≠ e.1 ∧ d.1 ≠ e.2 ∧ d.2 ≠ e.1 ∧ d.2 ≠ e.2

def Spans (p : Perm V) (es : List (V × V)) : Prop :=
  ∀ R : V → V → Prop, Equivalence R →
    (∀ x y, p.SameCycle x y → R x y) →
    (∀ e ∈ es, R e.1 e.2) → ∀ x y, R x y

theorem glue [DecidableEq V] (p : Perm V) (es : List (V × V))
    (hn : 3 ≤ Fintype.card V) (ha : ∀ x, G.Adj x (p x))
    (hg : ∀ e ∈ es, G.Adj e.1 (p e.2) ∧ G.Adj e.2 (p e.1))
    (hd : es.Pairwise Separate) (hc : Spans p es) : G.IsHamiltonian := by
  classical
  induction es generalizing p with
  | nil =>
    exact hamiltonOfOrbit p ha (hc _ (Perm.SameCycle.equivalence p)
      (fun _ _ h => h) (by simp)) hn
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    by_cases h : p.SameCycle u v
    · refine ih p ha (fun d hmem => hg d (List.mem_cons_of_mem _ hmem)) hd₂ ?_
      intro R hr hp he
      apply hc R hr hp
      intro d hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hp _ _ h
      · exact he _ hm
    let q := p * swap u v
    obtain ⟨h₁,h₂⟩ := joinOrbits p h
    refine ih q ?_ ?_ hd₂ ?_
    · intro x
      have hpair : G.Adj u (p v) ∧ G.Adj v (p u) := hg (u,v) (by simp)
      by_cases xu : x = u
      · subst x
        simpa [q] using hpair.1
      by_cases xv : x = v
      · subst x
        simpa [q] using hpair.2
      simpa [q, swap_apply_of_ne_of_ne xu xv] using ha x
    · intro d hm
      obtain ⟨h₃,h₄,h₅,h₆⟩ := hd₁ d hm
      simpa only [q, Perm.mul_apply, swap_apply_of_ne_of_ne h₃ h₄,
        swap_apply_of_ne_of_ne h₅ h₆] using hg d (List.mem_cons_of_mem _ hm)
    · intro R hr hp he
      apply hc R hr (fun x y hxy => hp x y (h₂ x y hxy))
      intro d hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hp _ _ h₁
      · exact he _ hm

end KneserProof

namespace KneserProof
open Equiv SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def Alternate (G : SimpleGraph V) (p : Perm V) (x : V) : List V → V → Prop
  | [], z => G.Adj x z
  | y :: l, z => G.Adj x (p y) ∧ Alternate G p y l z

theorem Alternate.transfer {p q : Perm V} {x z : V} {l : List V}
    (h : Alternate G p x l z) (he : ∀ y ∈ l, q y = p y) : Alternate G q x l z := by
  induction l generalizing x with
  | nil => exact h
  | cons y l ih =>
    rw [Alternate] at h ⊢
    rw [he y List.mem_cons_self]
    exact ⟨h.1,ih h.2 (fun w hw => he w (List.mem_cons_of_mem _ hw))⟩

variable [Fintype V] [DecidableEq V]

theorem unaffected (p : Perm V) {a b x y : V}
    (ha : ¬p.SameCycle a x) (hb : ¬p.SameCycle b x)
    (h : (p * swap a b).SameCycle x y) : p.SameCycle x y := by
  apply orbitClosed (s := p.SameCycle x) _ h (.refl _ _)
  intro z hz
  have h₁ : z ≠ a := fun e => ha (e ▸ hz.symm)
  have h₂ : z ≠ b := fun e => hb (e ▸ hz.symm)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne h₁ h₂]
  exact hz.apply_right

theorem dropSource (p : Perm V) (a b : V) (l : List V)
    (hd : (a :: b :: l).Pairwise (fun x y => ¬p.SameCycle x y)) :
    (b :: l).Pairwise (fun x y => ¬(p * swap a b).SameCycle x y) := by
  obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hd
  obtain ⟨hb,hl⟩ := List.pairwise_cons.mp ht
  apply List.pairwise_cons.mpr
  constructor
  · intro y hy e
    exact hb y hy (unaffected p (ha y (List.mem_cons_of_mem _ hy)) (hb y hy) e.symm).symm
  · exact hl.imp_of_mem (fun {x _} hx _ hxy e =>
      hxy (unaffected p (ha x (List.mem_cons_of_mem _ hx)) (hb x hx) e))

theorem joinMany (p : Perm V) (a : V) (l : List V)
    (ha : ∀ x, x ≠ a → G.Adj x (p x))
    (hd : (a :: l).Pairwise (fun x y => ¬p.SameCycle x y))
    (hc : Alternate G p a l (p a)) :
    ∃ q : Perm V, (∀ x, G.Adj x (q x)) ∧
      (∀ x y, p.SameCycle x y → q.SameCycle x y) ∧
      (∀ x ∈ l, q.SameCycle a x) ∧ (∀ x ∉ a :: l, q x = p x) := by
  induction l generalizing p a with
  | nil =>
    refine ⟨p,?_,fun _ _ e => e,by simp,by simp⟩
    intro x
    by_cases hx : x = a
    · subst x
      exact hc
    · exact ha x hx
  | cons b l ih =>
    let r := p * swap a b
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hd
    have hab := h₁ b List.mem_cons_self
    obtain ⟨h₃,_⟩ := List.pairwise_cons.mp h₂
    obtain ⟨hjoin,hkeep⟩ := joinOrbits p hab
    have other (x : V) (h : x ≠ a) (h' : x ≠ b) : r x = p x := by
      simp [r,swap_apply_of_ne_of_ne h h']
    rw [Alternate] at hc
    have hr : ∀ x, x ≠ b → G.Adj x (r x) := by
      intro x hx
      by_cases h : x = a
      · subst x
        simpa [r] using hc.1
      · rw [other x h hx]
        exact ha _ h
    have ht : Alternate G r b l (r b) := by
      rw [show r b = p a by simp [r]]
      apply hc.2.transfer
      intro x hx
      apply other
      · exact fun e => h₁ x (List.mem_cons_of_mem _ hx) (e ▸ Perm.SameCycle.rfl)
      · exact fun e => h₃ x hx (e ▸ Perm.SameCycle.rfl)
    obtain ⟨q,hq,hk,hm,ho⟩ := ih r b hr (dropSource p a b l hd) ht
    refine ⟨q,hq,fun x y h => hk x y (hkeep x y h),?_,?_⟩
    · intro x hx
      have hj := hk _ _ hjoin
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hj
      · exact hj.trans (hm x hx)
    · intro x hx
      simp only [List.mem_cons,not_or] at hx
      exact (ho x (by simp [hx])).trans (other x hx.1 hx.2.1)

theorem hamiltonOfAlternating (p : Perm V) (a : V) (l : List V)
    (hn : 3 ≤ Fintype.card V) (ha : ∀ x, G.Adj x (p x))
    (hd : (a :: l).Pairwise (fun x y => ¬p.SameCycle x y))
    (hc : Alternate G p a l (p a))
    (hs : ∀ x, ∃ y ∈ a :: l, p.SameCycle y x) : G.IsHamiltonian := by
  obtain ⟨q,hq,hk,hm,_⟩ := joinMany p a l (fun x _ => ha x) hd hc
  have all (x : V) : q.SameCycle a x := by
    obtain ⟨y,hy,e⟩ := hs x
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hk _ _ e
    · exact (hm _ hy).trans (hk _ _ e)
  exact hamiltonOfOrbit q hq (fun x y => (all x).symm.trans (all y)) hn

end KneserProof

namespace KneserProof
open Equiv SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def Link (G : SimpleGraph V) (p : Perm V) (x y : V) : Prop :=
  (G.Adj x (p y) ∧ G.Adj y (p x)) ∨ (G.Adj x y ∧ G.Adj (p x) (p y))

def Reorients (p q : Perm V) (g : V → V) : Prop :=
  ∀ x, (g x = x ∧ q (g x) = p x) ∨ (g x = p x ∧ q (g x) = x)

omit [Fintype V] in
theorem reorientLink {p q : Perm V} {g : V → V} (hg : Reorients p q g)
    {x y : V} (h : Link G p x y) : Link G q (g x) (g y) := by
  unfold Link at *
  have hx := hg x
  have hy := hg y
  grind [SimpleGraph.Adj.symm]

theorem prepareLink {p : Perm V} {u v : V} (ha : ∀ x, G.Adj x (p x))
    (h : ¬ p.SameCycle u v) (hc : Link G p u v) :
    ∃ (q : Perm V) (g : V → V), Function.Injective g ∧ Reorients p q g ∧
      (∀ x, G.Adj x (q x)) ∧ (∀ x y, p.SameCycle x y → q.SameCycle x y) ∧
      ¬q.SameCycle (g u) (g v) ∧ G.Adj (g u) (q (g v)) ∧ G.Adj (g v) (q (g u)) := by
  classical
  rcases hc with h₁ | ⟨h₁,h₂⟩
  · exact ⟨p,id,Function.injective_id,fun _ => Or.inl ⟨rfl,rfl⟩,ha,fun _ _ e => e,h,h₁⟩
  let g := fun x => if p.SameCycle v x then p x else x
  let f := fun x => if p.SameCycle v x then p.symm x else p x
  have gf (x : V) : f (g x) = if p.SameCycle v x then x else p x := by
    by_cases e : p.SameCycle v x
    · simp [g, f, e, e.apply_right]
    · simp [g, f, e]
  have gi : Function.Injective g := by
    intro x y eq
    have hx : p.SameCycle v (g x) ↔ p.SameCycle v x := by
      unfold g
      split <;> simp
    have hy : p.SameCycle v (g y) ↔ p.SameCycle v y := by
      unfold g
      split <;> simp
    rw [eq, hy] at hx
    by_cases e : p.SameCycle v x
    · simpa [g, e, hx.mpr e] using eq
    · simpa [g, e, mt hx.mp e] using eq
  have fi : Function.Injective f := by
    intro x y eq
    have hf (z : V) : p.SameCycle v (f z) ↔ p.SameCycle v z := by
      unfold f
      split <;> simp
    have hx := hf x
    rw [eq,hf] at hx
    by_cases e : p.SameCycle v x
    · simpa [f, e, hx.mpr e] using eq
    · simpa [f, e, mt hx.mp e] using eq
  let q : Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have hq (x : V) : q x = if p.SameCycle v x then p.symm x else p x := rfl
  have hqp (x y : V) (e : q.SameCycle x y) : p.SameCycle x y := by
    apply orbitClosed (s := p.SameCycle x) _ e (.refl _ _)
    intro z hz
    rw [hq]
    split
    · exact hz.symm_apply_right
    · exact hz.apply_right
  have hvu : ¬p.SameCycle v u := fun e => h e.symm
  have gu : g u = u := if_neg hvu
  have gv : g v = p v := if_pos (.refl _ _)
  refine ⟨q,g,gi,?_,?_,?_,?_,?_,?_⟩
  · intro x
    change (g x = x ∧ f (g x) = p x) ∨ (g x = p x ∧ f (g x) = x)
    rw [gf]
    unfold g
    split <;> simp
  · intro x
    rw [hq]
    split
    · simpa using (ha (p.symm x)).symm
    · exact ha x
  · intro x y e
    apply orbitClosed (s := q.SameCycle x) _ e (.refl _ _)
    intro z hz
    by_cases he : p.SameCycle v z
    · have heq : q (p z) = z := by simp [hq, he]
      exact Perm.SameCycle.of_apply_right (heq.symm ▸ hz : q.SameCycle x (q (p z)))
    · rw [show p z = q z by rw [hq, if_neg he]]
      exact hz.apply_right
  · rw [gu, gv]
    exact fun e => h (hqp _ _ e).of_apply_right
  · rw [gu,gv,hq,if_pos (Perm.SameCycle.refl p v).apply_right,p.symm_apply_apply]
    exact h₁
  · rw [gu,gv,hq,if_neg hvu]
    exact h₂.symm

theorem glueFlexible [DecidableEq V] (p : Perm V) (es : List (V × V))
    (hn : 3 ≤ Fintype.card V) (ha : ∀ x, G.Adj x (p x))
    (hd : es.Pairwise Separate) (hc : Spans p es)
    (f : V → V) (hi : Function.Injective f) (hf : ∀ x, p.SameCycle x (f x))
    (hg : ∀ e ∈ es, Link G p (f e.1) (f e.2)) : G.IsHamiltonian := by
  induction es generalizing p f with
  | nil =>
    exact hamiltonOfOrbit p ha (hc _ (Perm.SameCycle.equivalence p)
      (fun _ _ h => h) (by simp)) hn
  | cons e es ih =>
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    have hs (r : Perm V) (hp : ∀ x y, p.SameCycle x y → r.SameCycle x y)
        (he : r.SameCycle e.1 e.2) : Spans r es := by
      intro R hr ht hm
      apply hc R hr (fun x y h => ht x y (hp x y h))
      intro d h
      rcases List.mem_cons.mp h with rfl | h
      · exact ht _ _ he
      · exact hm d h
    by_cases h : p.SameCycle (f e.1) (f e.2)
    · have he := (hf e.1).trans (h.trans (hf e.2).symm)
      exact ih p ha hd₂ (hs p (fun _ _ z => z) he) f hi hf
        (fun d m => hg d (List.mem_cons_of_mem _ m))
    obtain ⟨q,g,gi,go,qa,pq,hne,hu,hv⟩ := prepareLink ha h (hg e (by simp))
    let t := g ∘ f
    have ti := gi.comp hi
    have ht (x : V) : q.SameCycle x (t x) := by
      apply pq
      change p.SameCycle x (g (f x))
      rcases go (f x) with a | a
      · rw [a.1]
        exact hf x
      · rw [a.1]
        exact (hf x).apply_right
    let r := q * swap (t e.1) (t e.2)
    obtain ⟨he,qr⟩ := joinOrbits q hne
    have pr (x y : V) (hxy : p.SameCycle x y) : r.SameCycle x y := qr x y (pq x y hxy)
    have er : r.SameCycle e.1 e.2 :=
      (qr _ _ (ht e.1)).trans (he.trans (qr _ _ (ht e.2)).symm)
    have other (x : V) (h₁ : x ≠ e.1) (h₂ : x ≠ e.2) : r (t x) = q (t x) := by
      exact congrArg q (swap_apply_of_ne_of_ne (ti.ne h₁) (ti.ne h₂))
    refine ih r ?_ hd₂ (hs r pr er) t ti (fun x => qr _ _ (ht x)) ?_
    · intro x
      by_cases h₁ : x = t e.1
      · rw [h₁, show r (t e.1) = q (t e.2) by simp [r]]
        exact hu
      by_cases h₂ : x = t e.2
      · rw [h₂, show r (t e.2) = q (t e.1) by simp [r]]
        exact hv
      simpa [r,swap_apply_of_ne_of_ne h₁ h₂] using qa x
    · intro d hm
      obtain ⟨a,b,c,d'⟩ := hd₁ d hm
      unfold Link
      rw [other _ a b,other _ c d']
      exact reorientLink go (hg d (List.mem_cons_of_mem _ hm))

end KneserProof

namespace KneserProof
open SimpleGraph
variable {V : Type*}

private theorem findCrossAux (p q : V → Bool) (x : V) (l : List V)
    (h : l.length + 1 + (if q x then 1 else 0) <
      (x :: l).countP p + (x :: l).countP q) :
    ∃ L u v R, x :: l = L ++ u :: v :: R ∧ p u ∧ q v := by
  induction l generalizing x with
  | nil =>
    simp only [List.length_nil, List.countP_cons, List.countP_nil] at h
    split_ifs at h <;> omega
  | cons y l ih =>
    by_cases e : p x ∧ q y
    · exact ⟨[], x, y, l, rfl, e⟩
    have hh : l.length + 1 + (if q y then 1 else 0) <
        (y :: l).countP p + (y :: l).countP q := by
      rw [List.length_cons, List.countP_cons, List.countP_cons (p := q)] at h
      split_ifs at * <;> grind
    obtain ⟨L,u,v,R,eq,hu,hv⟩ := ih y hh
    exact ⟨x :: L,u,v,R, congrArg (x :: ·) eq, hu,hv⟩

private theorem findCross (p q : V → Bool) (l : List V)
    (h : l.length + 1 < l.countP p + l.countP q) :
    ∃ L u v R, l = L ++ u :: v :: R ∧ p u ∧ q v := by
  cases l with
  | nil => simp at h
  | cons x l =>
    apply findCrossAux
    rw [List.length_cons] at h
    split <;> omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def gaps (x : V) : List V → V → ℕ
  | [], y => if G.Adj x y then 0 else 1
  | z :: l, y => (if G.Adj x z then 0 else 1) + gaps z l y

theorem gapsSplit (x : V) (l : List V) (y : V) (r : List V) (z : V) :
    gaps G x (l ++ y :: r) z = gaps G x l y + gaps G y r z := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => simp only [List.cons_append, gaps, ih, Nat.add_assoc]

theorem gapsReverse (x : V) (l : List V) (y : V) :
    gaps G x l.reverse y = gaps G y l x := by
  induction l generalizing y with
  | nil => simp only [List.reverse_nil, gaps, G.adj_comm x y]
  | cons u l ih =>
    rw [List.reverse_cons, gapsSplit, ih, gaps, gaps, Nat.add_comm]
    simp only [G.adj_comm u y]

variable [Fintype V] [DecidableEq V]

def OrderFull (l : List V) : Prop := l.Nodup ∧ l.toFinset = Finset.univ

theorem OrderFull.perm {l r : List V} (h : OrderFull l) (e : r.Perm l) : OrderFull r :=
  ⟨e.nodup_iff.mpr h.1, (List.toFinset_eq_of_perm _ _ e).trans h.2⟩

theorem OrderFull.length {l : List V} (h : OrderFull l) : l.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup h.1, h.2, Finset.card_univ]

theorem OrderFull.count {x y : V} {l : List V} (h : OrderFull (x :: y :: l))
    (hxy : ¬ G.Adj x y) :
    (Finset.univ.filter (G.Adj x)).card = l.countP (fun z => decide (G.Adj x z)) := by
  rw [← h.2, h.1.card_eq_countP]
  simp [hxy]

theorem bestFirst
    (hd : ∀ x, Fintype.card V ≤ 2 * (Finset.univ.filter (G.Adj x)).card)
    (a b : V) (l : List V) (hf : OrderFull (a :: b :: l))
    (hb : ∀ x m, OrderFull (x :: m) → gaps G a (b :: l) a ≤ gaps G x m x) :
    G.Adj a b := by
  by_contra hab
  have hba : ¬ G.Adj b a := fun e => hab e.symm
  have da := hd a
  have db := hd b
  rw [hf.count G hab] at da
  rw [(hf.perm (List.Perm.swap _ _ _)).count G hba] at db
  have len := hf.length
  simp only [List.length_cons] at len
  obtain ⟨L,u,v,R,eq,hu,hv⟩ := findCross
    (fun z => decide (G.Adj a z)) (fun z => decide (G.Adj b z)) l (by omega)
  subst l
  have hua : G.Adj u a := (of_decide_eq_true hu : G.Adj a u).symm
  have hbv : G.Adj b v := of_decide_eq_true hv
  have ep : (a :: (u :: L.reverse ++ b :: v :: R)).Perm (a :: b :: (L ++ u :: v :: R)) := by
    apply List.Perm.cons
    have t : (u :: L.reverse ++ b :: v :: R).Perm (b :: (u :: L.reverse ++ v :: R)) :=
      List.perm_middle
    apply t.trans
    apply List.Perm.cons
    exact ((List.reverse_perm L).append_right (v :: R) |>.cons u).trans List.perm_middle.symm
  have h := hb _ _ (hf.perm ep)
  simp only [List.cons_append, gaps, gapsSplit, gapsReverse] at h
  simp only [hab, hbv, hua.symm, if_false, if_true] at h
  omega


theorem bestChain
    (hd : ∀ x, Fintype.card V ≤ 2 * (Finset.univ.filter (G.Adj x)).card)
    (a : V) (l r : List V) (hf : OrderFull (a :: (l ++ r)))
    (hb : ∀ x m, OrderFull (x :: m) → gaps G a (l ++ r) a ≤ gaps G x m x) :
    (a :: l).IsChain G.Adj := by
  induction l generalizing a r with
  | nil => exact .singleton _
  | cons b l ih =>
    refine List.isChain_cons_cons.mpr ⟨bestFirst G hd a b (l ++ r) hf hb, ?_⟩
    apply ih b (r ++ [a])
    · rw [← List.append_assoc]
      exact hf.perm (List.perm_append_singleton a (b :: (l ++ r)))
    · intro x m hx
      rw [← List.append_assoc, gapsSplit, gaps, Nat.add_comm]
      exact hb x m hx

theorem dirac (hn : 3 ≤ Fintype.card V)
    (hd : ∀ x, Fintype.card V ≤ 2 * (Finset.univ.filter (G.Adj x)).card) :
    G.IsHamiltonian := by
  classical
  let P := fun n => ∃ a l, OrderFull (a :: l) ∧ gaps G a l a = n
  have hex : ∃ n, P n := by
    let s := (Finset.univ : Finset V).toList
    have h : OrderFull s := ⟨Finset.nodup_toList _, Finset.toList_toFinset _⟩
    have hl := h.length
    cases hs : s with
    | nil => rw [hs, List.length_nil] at hl; omega
    | cons x m => exact ⟨_, x, m, hs ▸ h, rfl⟩
  obtain ⟨a,l,hf,he⟩ := Nat.find_spec hex
  have hb : ∀ x m, OrderFull (x :: m) → gaps G a l a ≤ gaps G x m x := by
    intro x m hx
    rw [he]
    exact Nat.find_min' hex ⟨x, m, hx, rfl⟩
  have hl := hf.length
  cases l with
  | nil => simp at hl; omega
  | cons b l =>
    have hc : (b :: (l ++ [a])).IsChain G.Adj := by
      apply bestChain G hd b (l ++ [a]) []
      · rw [List.append_nil]
        exact hf.perm (List.perm_append_singleton a (b :: l))
      · intro x m hx
        rw [List.append_nil, gapsSplit, gaps, Nat.add_comm]
        exact hb x m hx
    have hu := hf.perm (List.perm_append_singleton a (b :: l))
    exact hamiltonOfChain (a := a) (l := b :: (l ++ [a]))
      (List.isChain_cons_cons.mpr ⟨bestFirst G hd a b l hf hb, hc⟩)
      (by simp) hu.1 hu.length hn

end KneserProof

namespace KneserProof

theorem chooseLoss (n k t : ℕ) (ht : t ≤ n) :
    n.choose (k+1) ≤ (n-t).choose (k+1) + t * (n-1).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (by omega)
    have hm := Nat.choose_le_choose k (show n-(t+1) ≤ n-1 by omega)
    rw [show n-t = (n-(t+1))+1 by omega, Nat.choose_succ_succ] at h
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at h
    omega

theorem largeBound (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) (hb : 2*k*k ≤ n) :
    n.choose k ≤ 2 * (n-k).choose k := by
  have hl := chooseLoss n (k-1) k (by omega)
  rw [Nat.sub_add_cancel hk] at hl
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk] at h
  have hc : 2 * (k * (n-1).choose (k-1)) ≤ n.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    calc
      _ = 2*k*k * (n-1).choose (k-1) := by ring
      _ ≤ n * (n-1).choose (k-1) := Nat.mul_le_mul_right _ hb
      _ = _ := h
  omega

end KneserProof

namespace KneserProof
variable {V : Type*}

def Step (A B : Finset V) (x : V) (i j : ℕ) : Prop :=
  (x ∈ A ∧ x ∉ B ∧ j = i+1) ∨
  (x ∉ A ∧ x ∈ B ∧ i = j+1) ∨
  (x ∉ A ∧ x ∉ B ∧ i = 0 ∧ j = 0)

def Scan (A B : Finset V) : List V → ℕ → ℕ → Prop
  | [], i, j => i = j
  | x :: l, i, j => ∃ t, Step A B x i t ∧ Scan A B l t j

variable {A B C : Finset V} {l : List V} {i j u v : ℕ}

theorem Scan.congrRight (h : Scan A B l i j)
    (he : ∀ x ∈ l, x ∈ B ↔ x ∈ C) : Scan A C l i j := by
  induction l generalizing i with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    refine ⟨t, ?_, ih ht (fun y hy => he y (List.mem_cons_of_mem _ hy))⟩
    simpa only [Step, he x (by simp)] using hs

theorem scanExists [DecidableEq V] (A : Finset V) (l : List V) (hn : l.Nodup) (i : ℕ) :
    ∃ B j, Scan A B l i j ∧ ∀ y ∈ B, y ∈ l := by
  induction l generalizing i with
  | nil => exact ⟨∅, i, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    by_cases ha : x ∈ A
    · obtain ⟨B,j,hb,hs⟩ := ih hl (i+1)
      exact ⟨B,j,⟨i+1, Or.inl ⟨ha, fun h => hx (hs _ h), rfl⟩, hb⟩,
        fun y hy => List.mem_cons_of_mem _ (hs y hy)⟩
    cases i with
    | zero =>
      obtain ⟨B,j,hb,hs⟩ := ih hl 0
      exact ⟨B,j,⟨0, Or.inr (Or.inr ⟨ha, fun h => hx (hs _ h), rfl, rfl⟩), hb⟩,
        fun y hy => List.mem_cons_of_mem _ (hs y hy)⟩
    | succ i =>
      obtain ⟨B,j,hb,hs⟩ := ih hl i
      refine ⟨insert x B,j,⟨i, Or.inr (Or.inl ⟨ha, Finset.mem_insert_self _ _, rfl⟩),
        hb.congrRight ?_⟩, ?_⟩
      · intro y hy
        have hne : y ≠ x := fun e => hx (e ▸ hy)
        simp [hne]
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs y hy)

theorem Scan.append {r : List V} (h : Scan A B l i j) (hr : Scan A B r j v) :
    Scan A B (l ++ r) i v := by
  induction l generalizing i with
  | nil =>
    change i = j at h
    exact h.symm ▸ hr
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    exact ⟨t,hs,ih ht⟩

theorem Scan.reverse (h : Scan A B l i j) : Scan B A l.reverse j i := by
  induction l generalizing i with
  | nil => exact Eq.symm (show i = j from h)
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    rw [List.reverse_cons]
    apply (ih ht).append
    exact ⟨i, by unfold Step at *; tauto, rfl⟩

theorem Scan.monotone (h : Scan A B l i j) (h' : Scan A C l u v) (hle : i ≤ u) :
    j ≤ v ∧ ∀ x ∈ l, x ∈ B → x ∈ C := by
  induction l generalizing i u with
  | nil =>
    change i = j at h
    change u = v at h'
    exact ⟨by omega, by simp⟩
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    obtain ⟨w,hw,hc⟩ := h'
    have hh : t ≤ w ∧ (x ∈ B → x ∈ C) := by
      unfold Step at hs hw
      grind
    obtain ⟨h₁,h₂⟩ := ih ht hc hh.1
    exact ⟨h₁, fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hh.2) (h₂ y)⟩

variable [DecidableEq V]

def tally (A : Finset V) (l : List V) := l.countP (fun x => decide (x ∈ A))

theorem tallyCons (A : Finset V) (x : V) (l : List V) :
    tally A (x :: l) = tally A l + if x ∈ A then 1 else 0 := by
  simp only [tally, List.countP_cons, decide_eq_true_eq]

theorem Scan.balance (h : Scan A B l i j) : i + tally A l = j + tally B l := by
  induction l generalizing i with
  | nil => exact congrArg (· + tally A []) (show i = j from h)
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    have := ih ht
    rw [tallyCons,tallyCons]
    unfold Step at hs
    grind

theorem Scan.high (h : Scan A B l i j) (hl : l.length ≤ i) :
    j + l.length = i + 2 * tally A l := by
  induction l generalizing i with
  | nil =>
    change i = j at h
    simp [tally, h]
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    rw [List.length_cons] at hl
    unfold Step at hs
    have := ih ht (by grind)
    rw [List.length_cons, tallyCons]
    grind

theorem scanLoop (A : Finset V) (l : List V) (hn : l.Nodup)
    (hs : 2 * tally A l ≤ l.length) : ∃ B i, Scan A B l i i := by
  classical
  let P := fun i => ∃ B j, Scan A B l i j ∧ j ≤ i
  have hex : ∃ i, P i := by
    obtain ⟨B,j,h,_⟩ := scanExists A l hn l.length
    have := h.high le_rfl
    exact ⟨l.length,B,j,h,by omega⟩
  obtain ⟨B,j,h,hj⟩ := Nat.find_spec hex
  have he : j = Nat.find hex := by
    by_contra he
    obtain ⟨C,v,hc,_⟩ := scanExists A l hn (Nat.find hex - 1)
    have hv := (hc.monotone h (by omega)).1
    exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨C,v,hc,by omega⟩
  exact ⟨B,j,he.symm ▸ h⟩

end KneserProof

namespace KneserProof
open Equiv
variable {V : Type*} {A B C : Finset V} {l : List V} {i j u v : ℕ}

theorem Scan.exclusive (h : Scan A B l i j) {x : V} (hx : x ∈ l) (ha : x ∈ A) : x ∉ B := by
  induction l generalizing i with
  | nil => simp at hx
  | cons y l ih =>
    obtain ⟨t,hs,ht⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold Step at hs
      tauto
    · exact ih ht hx

theorem Scan.unique (hl : ∀ x, x ∈ l) (h : Scan A B l i j)
    (hc : Scan A C l u v) (he : B.card = C.card) : B = C := by
  rcases le_total i u with hle | hle
  · exact Finset.eq_of_subset_of_card_le (fun x => (h.monotone hc hle).2 x (hl x)) he.ge
  · exact (Finset.eq_of_subset_of_card_le (fun x => (hc.monotone h hle).2 x (hl x)) he.le).symm

variable [DecidableEq V]

theorem Scan.opposite (h : Scan A B l i j) (h' : Scan B A l u v) :
    (i + u = 0 ∧ tally A l + tally B l = 0) ∨
    (0 < i + u ∧ tally A l + tally B l = l.length) := by
  induction l generalizing i u with
  | nil => simp [tally]; omega
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    obtain ⟨w,hw,hc⟩ := h'
    have := ih ht hc
    rw [List.length_cons, tallyCons, tallyCons]
    unfold Step at hs hw
    grind

theorem tallyTotal (A : Finset V) (hn : l.Nodup) (hl : ∀ x, x ∈ l) : tally A l = A.card := by
  have he : l.toFinset.filter (· ∈ A) = A := by
    ext x
    simp [hl x]
  exact (hn.card_eq_countP (P := (· ∈ A))).symm.trans (congrArg Finset.card he)

abbrev Layer (V : Type*) (k : ℕ) := {A : Finset V // A.card = k}

def Matched {k : ℕ} (l : List V) (a b : Layer V k) := ∃ i, Scan a.val b.val l i i

variable {k : ℕ} {a b c : Layer V k}

theorem matchExists (hn : l.Nodup) (hl : ∀ x, x ∈ l) (hs : 2*k ≤ l.length)
    (a : Layer V k) : ∃ b, Matched l a b := by
  have ha : tally a.val l = k := (tallyTotal a.val hn hl).trans a.property
  obtain ⟨B,i,h⟩ := scanLoop a.val l hn (by omega)
  have hb := h.balance
  rw [ha,tallyTotal B hn hl] at hb
  exact ⟨⟨B,by omega⟩,i,h⟩

omit [DecidableEq V] in
theorem Matched.reverse (h : Matched l a b) : Matched l.reverse b a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.reverse⟩

omit [DecidableEq V] in
theorem Matched.unique (hl : ∀ x, x ∈ l) (h : Matched l a b) (h' : Matched l a c) :
    b = c := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact Subtype.ext (hi.unique hl hj (b.property.trans c.property.symm))

omit [DecidableEq V] in
theorem Matched.disjoint (hl : ∀ x, x ∈ l) (h : Matched l a b) : Disjoint a.val b.val := by
  obtain ⟨i,hi⟩ := h
  exact Finset.disjoint_left.mpr fun x => hi.exclusive (hl x)

theorem Matched.asymm (hn : l.Nodup) (hl : ∀ x, x ∈ l) (hk : 1 ≤ k) (hs : 2*k < l.length)
    (h : Matched l a b) : ¬ Matched l b a := by
  obtain ⟨i,hi⟩ := h
  rintro ⟨j,hj⟩
  have ho := hi.opposite hj
  rw [tallyTotal _ hn hl, tallyTotal _ hn hl, a.property,b.property] at ho
  omega

theorem factorExists [Fintype V] (hn : l.Nodup) (hl : ∀ x, x ∈ l)
    (hk : 1 ≤ k) (hs : 2*k < l.length) :
    ∃ p : Perm (Layer V k), (∀ a, Matched l a (p a)) ∧
      (∀ a, Disjoint a.val (p a).val) ∧ ∀ a, p (p a) ≠ a := by
  choose f hf using matchExists hn hl hs.le
  have hinj : Function.Injective f := by
    intro x y he
    have hy : Matched l y (f x) := he.symm ▸ hf y
    exact (hf x).reverse.unique (by simpa using hl) hy.reverse
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hm : ∀ a, Matched l a (p a) := hf
  refine ⟨p,hm,fun a => (hm a).disjoint hl, ?_⟩
  intro a he
  have h := hm (p a)
  rw [he] at h
  exact (hm a).asymm hn hl hk hs h

end KneserProof

namespace KneserProof
open OMA.S_oeis_a354568
abbrev Vertex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

theorem vertexCard (n k : ℕ) : Fintype.card (Vertex n k) = n.choose k := by
  simp [Vertex]

theorem vertexLower {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k < n) :
    3 ≤ Fintype.card (Vertex n k) := by
  rw [vertexCard]
  by_cases h : k = 1
  · rw [h, Nat.choose_one_right]
    omega
  calc
    3 ≤ k+1 := by omega
    _ = (k+1).choose k := (Nat.choose_succ_self_right k).symm
    _ ≤ n.choose k := Nat.choose_le_choose _ (by omega)

theorem adjacent {n k : ℕ} (hk : 1 ≤ k) (a b : Vertex n k) :
    (kneser n k).Adj a b ↔ Disjoint a.val b.val := by
  rw [kneser, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2.elim id (fun e => e.symm), fun h => ⟨?_, Or.inl h⟩⟩
  rintro rfl
  have h0 := disjoint_self.mp h
  have hz : a.val.card = 0 := Finset.card_eq_zero.mpr h0
  rw [a.property] at hz
  omega

theorem degreeCount {n k : ℕ} (hk : 1 ≤ k) (a : Vertex n k)
    [DecidablePred ((kneser n k).Adj a)] :
    (Finset.univ.filter ((kneser n k).Adj a)).card = (n-k).choose k := by
  have he : (Finset.univ.filter ((kneser n k).Adj a)).image Subtype.val =
      a.valᶜ.powersetCard k := by
    ext b
    rw [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(adjacent hk a v).mp (Finset.mem_filter.mp hv).2, v.property⟩
    · rintro ⟨h,hb⟩
      exact ⟨⟨b,hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (adjacent hk a _).mpr h⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, he, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin, a.property]

theorem dense {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k < n)
    (hd : n.choose k ≤ 2 * (n-k).choose k) : (kneser n k).IsHamiltonian := by
  classical
  apply dirac _ (vertexLower hk hn)
  intro a
  rw [vertexCard, degreeCount hk]
  exact hd

theorem singletons (n : ℕ) (hn : 2 < n) : (kneser n 1).IsHamiltonian := by
  apply dense (by decide) hn
  rw [Nat.choose_one_right, Nat.choose_one_right]
  omega

theorem pairBound (n : ℕ) (hn : 8 ≤ n) : n.choose 2 ≤ 2 * (n-2).choose 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n + 1 - 2 = n - 2 + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 by rfl]
    omega


theorem cert6_2 : (kneser 6 2).IsHamiltonian := by
  let a : Vertex 6 2 := ⟨{3,4}, by decide⟩
  let l : List (Vertex 6 2) := [⟨{1,5}, by decide⟩,
    ⟨{0,4}, by decide⟩,
    ⟨{2,5}, by decide⟩,
    ⟨{0,3}, by decide⟩,
    ⟨{1,4}, by decide⟩,
    ⟨{3,5}, by decide⟩,
    ⟨{2,4}, by decide⟩,
    ⟨{0,1}, by decide⟩,
    ⟨{2,3}, by decide⟩,
    ⟨{4,5}, by decide⟩,
    ⟨{0,2}, by decide⟩,
    ⟨{1,3}, by decide⟩,
    ⟨{0,5}, by decide⟩,
    ⟨{1,2}, by decide⟩,
    ⟨{3,4}, by decide⟩]
  refine hamiltonOfChain (a := a) (l := l) ?_ ?_ ?_ ?_ (vertexLower (by decide) (by decide))
  · dsimp only [a, l, kneser]
    decide
  · rfl
  · dsimp only [l]
    decide
  · rw [vertexCard]
    rfl

theorem cert7_2 : (kneser 7 2).IsHamiltonian := by
  let a : Vertex 7 2 := ⟨{1,6}, by decide⟩
  let l : List (Vertex 7 2) := [⟨{0,5}, by decide⟩,
    ⟨{2,3}, by decide⟩,
    ⟨{4,5}, by decide⟩,
    ⟨{0,6}, by decide⟩,
    ⟨{1,2}, by decide⟩,
    ⟨{3,4}, by decide⟩,
    ⟨{5,6}, by decide⟩,
    ⟨{0,1}, by decide⟩,
    ⟨{4,6}, by decide⟩,
    ⟨{3,5}, by decide⟩,
    ⟨{2,4}, by decide⟩,
    ⟨{1,3}, by decide⟩,
    ⟨{0,2}, by decide⟩,
    ⟨{1,4}, by decide⟩,
    ⟨{2,5}, by decide⟩,
    ⟨{3,6}, by decide⟩,
    ⟨{0,4}, by decide⟩,
    ⟨{1,5}, by decide⟩,
    ⟨{2,6}, by decide⟩,
    ⟨{0,3}, by decide⟩,
    ⟨{1,6}, by decide⟩]
  refine hamiltonOfChain (a := a) (l := l) ?_ ?_ ?_ ?_ (vertexLower (by decide) (by decide))
  · dsimp only [a, l, kneser]
    decide
  · rfl
  · dsimp only [l]
    decide
  · rw [vertexCard]
    rfl

theorem pairs (n : ℕ) (hn : 6 ≤ n) : (kneser n 2).IsHamiltonian := by
  by_cases h : 8 ≤ n
  · exact dense (by decide) (by omega) (pairBound n h)
  have he : n = 6 ∨ n = 7 := by omega
  rcases he with rfl | rfl
  · exact cert6_2
  · exact cert7_2

end KneserProof

namespace KneserProof
variable {V : Type*} {A B C D : Finset V} {l r : List V} {i j : ℕ}

theorem Scan.split (h : Scan A B (l ++ r) i j) :
    ∃ t, Scan A B l i t ∧ Scan A B r t j := by
  induction l generalizing i with
  | nil => exact ⟨i,rfl,h⟩
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    obtain ⟨u,hu,hr⟩ := ih ht
    exact ⟨u,⟨t,hs,hu⟩,hr⟩

theorem Matched.rotate {k : ℕ} {a b : Layer V k} (h : Matched (l ++ r) a b) :
    Matched (r ++ l) a b := by
  obtain ⟨_,hi⟩ := h
  obtain ⟨t,hl,hr⟩ := hi.split
  exact ⟨t,hr.append hl⟩

def Block (A B : Finset V) (l : List V) := ∀ i, Scan A B l i i

theorem Block.empty (A B : Finset V) : Block A B [] := fun _ => rfl

theorem Block.append (h : Block A B l) (g : Block A B r) : Block A B (l ++ r) :=
  fun i => (h i).append (g i)

def Up (A B : Finset V) (x : V) := x ∈ A ∧ x ∉ B
def Down (A B : Finset V) (x : V) := x ∉ A ∧ x ∈ B
def Idle (A B : Finset V) (x : V) := x ∉ A ∧ x ∉ B

theorem Block.wrap {x y : V} (h : Block A B l) (hx : Up A B x) (hy : Down A B y) :
    Block A B (x :: (l ++ [y])) := by
  intro i
  exact ⟨i+1, Or.inl ⟨hx.1,hx.2,rfl⟩, (h (i+1)).append
    (show Scan A B [y] (i+1) i from ⟨i, Or.inr (Or.inl ⟨hy.1,hy.2,rfl⟩),rfl⟩)⟩

theorem Scan.wrapIdle {x y : V} (h : Scan A B l 0 0) (hx : Idle A B x) (hy : Idle A B y) :
    Scan A B (x :: (l ++ [y])) 0 0 := by
  exact ⟨0, Or.inr (Or.inr ⟨hx.1,hx.2,rfl,rfl⟩), h.append
    (show Scan A B [y] 0 0 from ⟨0, Or.inr (Or.inr ⟨hy.1,hy.2,rfl,rfl⟩),rfl⟩)⟩

structure Compatible (A B C D : Finset V) (l : List V) : Prop where
  first : Scan A B l 0 0
  second : Scan C D l 0 0
  cross : ∀ x ∈ l, (x ∈ A → x ∉ D) ∧ (x ∈ C → x ∉ B)

theorem Compatible.append (h : Compatible A B C D l) (g : Compatible A B C D r) :
    Compatible A B C D (l ++ r) := by
  refine ⟨h.first.append g.first,h.second.append g.second,fun x hx => ?_⟩
  exact (List.mem_append.mp hx).elim (h.cross x) (g.cross x)

theorem Compatible.symm (h : Compatible A B C D l) : Compatible C D A B l :=
  ⟨h.second,h.first,fun x hx => (h.cross x hx).symm⟩

theorem Compatible.same (h : Scan A B l 0 0)
    (he : ∀ x ∈ l, (x ∈ A ↔ x ∈ C) ∧ (x ∈ B ↔ x ∈ D)) :
    Compatible A B C D l := by
  refine ⟨h,?_,?_⟩
  · have hh := h.congrRight (C := D) (fun x hx => (he x hx).2)
    have hr := hh.reverse.congrRight (C := C)
      (fun x hx => (he x (List.mem_reverse.mp hx)).1)
    simpa using hr.reverse
  · intro x hx
    have := h.exclusive hx
    rw [← (he x hx).1, ← (he x hx).2]
    exact ⟨this,this⟩

theorem Compatible.visible {x y : V}
    (h : Block A B l) (hx : Up A B x) (hy : Down A B y)
    (ix : Idle C D x) (iy : Idle C D y)
    (he : ∀ z ∈ l, (z ∈ A ↔ z ∈ C) ∧ (z ∈ B ↔ z ∈ D)) :
    Compatible A B C D (x :: (l ++ [y])) := by
  have hi := Compatible.same (h 0) he
  refine ⟨h.wrap hx hy 0,hi.second.wrapIdle ix iy,?_⟩
  intro z hz
  rw [List.mem_cons,List.mem_append,List.mem_singleton] at hz
  rcases hz with rfl | hz | rfl
  · exact ⟨fun _ => ix.2,fun _ => hx.2⟩
  · exact hi.cross _ hz
  · exact ⟨fun _ => iy.2,fun hc => (iy.1 hc).elim⟩

theorem Compatible.rotated {k : ℕ} {a b c d : Layer V k}
    (h : Compatible a.val b.val c.val d.val (l ++ r)) (hl : ∀ x, x ∈ r ++ l) :
    Matched (r ++ l) a b ∧ Matched (r ++ l) c d ∧
    Disjoint a.val d.val ∧ Disjoint c.val b.val := by
  have hm (x : V) : x ∈ l ++ r := List.mem_append.mpr (List.mem_append.mp (hl x)).symm
  exact ⟨Matched.rotate ⟨0,h.first⟩,Matched.rotate ⟨0,h.second⟩,
    Finset.disjoint_left.mpr (fun x => (h.cross x (hm x)).1),
    Finset.disjoint_left.mpr (fun x => (h.cross x (hm x)).2)⟩

end KneserProof

namespace KneserProof
open Equiv SimpleGraph
variable {V : Type*} {k : ℕ} {l : List V}

def Connector (l : List V) (a c : Layer V k) : Prop :=
  ∃ b d : Layer V k, Matched l a b ∧ Matched l c d ∧
    ((Disjoint a.val d.val ∧ Disjoint c.val b.val) ∨
     (Disjoint a.val c.val ∧ Disjoint b.val d.val))

theorem visibleConnector {a b c d : Layer V k} {s t : List V}
    (h : Compatible a.val b.val c.val d.val (s ++ t)) (hl : ∀ x, x ∈ t ++ s) :
    Connector (t ++ s) a c := by
  obtain ⟨ab,cd,ad,cb⟩ := h.rotated hl
  exact ⟨b,d,ab,cd,Or.inl ⟨ad,cb⟩⟩

def ConnectedBy (l : List V) (es : List (Layer V k × Layer V k)) : Prop :=
  ∀ R : Layer V k → Layer V k → Prop, Equivalence R →
    (∀ a b, Matched l a b → R a b) →
    (∀ e ∈ es, R e.1 e.2) → ∀ a b, R a b

def HasConnectors (l : List V) (k : ℕ) : Prop :=
  ∃ es : List (Layer V k × Layer V k),
    es.Pairwise Separate ∧ ConnectedBy l es ∧ ∀ e ∈ es, Connector l e.1 e.2

theorem ConnectedBy.spans {es : List (Layer V k × Layer V k)}
    (h : ConnectedBy l es) (hl : ∀ x, x ∈ l)
    (p : Perm (Layer V k)) (hm : ∀ a, Matched l a (p a)) : Spans p es := by
  intro R hr hp
  apply h R hr
  intro a b hab
  rw [hab.unique hl (hm a)]
  exact hp _ _ (Perm.SameCycle.refl p a).apply_right

theorem Connector.link {a c : Layer V k} (h : Connector l a c)
    (G : SimpleGraph (Layer V k)) (ha : ∀ x y : Layer V k, Disjoint x.val y.val → G.Adj x y)
    (hl : ∀ x, x ∈ l) (p : Perm (Layer V k)) (hm : ∀ x, Matched l x (p x)) :
    Link G p a c := by
  obtain ⟨b,d,hb,hd,hc⟩ := h
  rw [hb.unique hl (hm a),hd.unique hl (hm c)] at hc
  rcases hc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨ha _ _ h₁,ha _ _ h₂⟩
  · exact Or.inr ⟨ha _ _ h₁,ha _ _ h₂⟩

theorem assemble [Fintype V] [DecidableEq V] (G : SimpleGraph (Layer V k))
    (ha : ∀ x y : Layer V k, Disjoint x.val y.val → G.Adj x y)
    (hn : l.Nodup) (hl : ∀ x, x ∈ l) (hk : 1 ≤ k) (hs : 2*k < l.length)
    (hv : 3 ≤ Fintype.card (Layer V k)) (h : HasConnectors l k) : G.IsHamiltonian := by
  obtain ⟨p,hm,hd,_⟩ := factorExists hn hl hk hs
  obtain ⟨es,he,hc,hg⟩ := h
  exact glueFlexible p es hv (fun x => ha _ _ (hd x)) he (hc.spans hl p hm)
    id Function.injective_id (fun x => Perm.SameCycle.refl p x)
    (fun e he => (hg e he).link G ha hl p hm)

end KneserProof

namespace KneserProof
open OMA.S_oeis_a354568

theorem kneserFactor (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    ∃ p : Equiv.Perm (Vertex n k), (∀ a, Matched (List.finRange n) a (p a)) ∧
      (∀ a, (kneser n k).Adj a (p a)) ∧ ∀ a, p (p a) ≠ a := by
  obtain ⟨p,hm,hd,ht⟩ := factorExists (List.nodup_finRange n) (by simp) hk (by simpa using hn)
  exact ⟨p,hm,fun a => (adjacent hk a _).mpr (hd a),ht⟩

theorem ofConnectors (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n)
    (h : HasConnectors (List.finRange n) k) : (kneser n k).IsHamiltonian :=
  assemble (kneser n k) (fun x y => (adjacent hk x y).mpr)
    (List.nodup_finRange n) (by simp) hk (by simpa using hn) (vertexLower hk hn) h

theorem smallOrDense (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) (he : (n,k) ≠ (5,2))
    (hs : k ≤ 2 ∨ n.choose k ≤ 2 * (n-k).choose k) : (kneser n k).IsHamiltonian := by
  rcases hs with hs | hs
  · have h : k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl
    · exact singletons _ hn
    · have : n ≠ 5 := fun e => he (by rw [e])
      exact pairs _ (by omega)
  · exact dense hk hn hs

theorem large (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) (hs : 2*k*k ≤ n) :
    (kneser n k).IsHamiltonian :=
  dense hk hn (largeBound n k hk hn hs)

theorem reduction
    (odd : ∀ k, 3 ≤ k → (kneser (2*k+1) k).IsHamiltonian)
    (even : ∀ k, 3 ≤ k → (kneser (2*k+2) k).IsHamiltonian)
    (trees : ∀ n k : ℕ, 3 ≤ k → 2*k+3 ≤ n → n < 2*k*k →
      2 * (n-k).choose k < n.choose k → HasConnectors (List.finRange n) k) :
    ∀ n k : ℕ, 1 ≤ k → 2*k < n → (n,k) ≠ (5,2) → (kneser n k).IsHamiltonian := by
  intro n k hk hn he
  by_cases hs : k ≤ 2 ∨ n.choose k ≤ 2 * (n-k).choose k
  · exact smallOrDense n k hk hn he hs
  have h3 : 3 ≤ k := by omega
  by_cases hl : 2*k*k ≤ n
  · exact large n k hk hn hl
  by_cases h1 : n = 2*k+1
  · subst n
    exact odd k h3
  by_cases h2 : n = 2*k+2
  · subst n
    exact even k h3
  exact ofConnectors n k hk hn (trees n k h3 (by omega) (by omega) (by omega))

end KneserProof

namespace KneserProof
namespace Carrier

variable {V : Type*} [DecidableEq V] {A B : Finset V} {l : List V} {r u v w i j : ℕ}

def step (A : Finset V) (r v : ℕ) (x : V) :=
  if x ∈ A then min r (v + 1) else v - 1

def load (A : Finset V) (r v : ℕ) (x : V) :=
  if x ∈ A ∧ v < r then 1 else 0

def run (A : Finset V) (r v : ℕ) : List V → ℕ
  | [] => v
  | x :: xs => run A r (step A r v x) xs

def gain (A : Finset V) (r v : ℕ) : List V → ℕ
  | [] => 0
  | x :: xs => load A r v x + gain A r (step A r v x) xs

theorem bound (A : Finset V) (l : List V) (h : v ≤ r) : run A r v l ≤ r := by
  induction l generalizing v with
  | nil => exact h
  | cons x l ih =>
    apply ih
    unfold step
    split <;> omega

theorem compareRun (A : Finset V) (l : List V) (h : v ≤ w) :
    run A r v l ≤ run A r w l ∧ gain A r w l ≤ gain A r v l := by
  induction l generalizing v w with
  | nil => exact ⟨h,le_rfl⟩
  | cons x l ih =>
    have hh : step A r v x ≤ step A r w x := by unfold step; split <;> omega
    have hg : load A r w x ≤ load A r v x := by unfold load; split_ifs <;> grind
    exact ⟨(ih hh).1,Nat.add_le_add hg (ih hh).2⟩

theorem unloadBound (A : Finset V) (l : List V) (h : v ≤ w) :
    run A r w l + gain A r v l + v ≤ run A r v l + gain A r w l + w := by
  induction l generalizing v w with
  | nil => simp [run,gain,add_comm]
  | cons x l ih =>
    have hh : step A r v x ≤ step A r w x := by unfold step; split <;> omega
    have ht := ih hh
    have hs : step A r w x + load A r v x + v ≤ step A r v x + load A r w x + w := by
      unfold step load
      by_cases hx : x ∈ A <;> simp [hx] <;> (try split_ifs) <;> omega
    simp only [run,gain]
    omega

theorem loopGain (hv : run A r v l = v) (hw : run A r w l = w) :
    gain A r v l = gain A r w l := by
  rcases le_total v w with h | h
  · have := (compareRun (r := r) A l h).2
    have := unloadBound (r := r) A l h
    omega
  · have := (compareRun (r := r) A l h).2
    have := unloadBound (r := r) A l h
    omega

theorem fixedInterval (f : ℕ → ℕ) (hm : Monotone f) {a b : ℕ}
    (hab : a ≤ b) (ha : a ≤ f a) (hb : f b ≤ b) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ f v = v := by
  classical
  have hex : ∃ v, a ≤ v ∧ f v ≤ v := ⟨b,hab,hb⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec hex
  have h₃ := Nat.find_min' hex (show a ≤ b ∧ f b ≤ b from ⟨hab,hb⟩)
  exact ⟨_,h₁,h₃,le_antisymm h₂ (Nat.find_min' hex ⟨ha.trans (hm h₁),hm h₂⟩)⟩

theorem fixed (A : Finset V) (l : List V) (r : ℕ) :
    ∃ v, v ≤ r ∧ run A r v l = v := by
  obtain ⟨v,_,hv,he⟩ := fixedInterval (fun v => run A r v l)
    (fun _ _ h => (compareRun A l h).1) (Nat.zero_le r) (Nat.zero_le _) (bound A l le_rfl)
  exact ⟨v,hv,he⟩

noncomputable def energy (A : Finset V) (l : List V) (r : ℕ) :=
  gain A r (fixed A l r).choose l

theorem energy_eq (h : run A r v l = v) : energy A l r = gain A r v l :=
  loopGain (fixed A l r).choose_spec.2 h

theorem below (h : Scan A B l i j) (hv : v ≤ i) : run A r v l ≤ j := by
  induction l generalizing i v with
  | nil => exact hv.trans (le_of_eq (show i = j from h))
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    apply ih ht
    unfold Step at hs
    unfold step
    rcases hs with ⟨ha,_,he⟩ | ⟨ha,_,he⟩ | ⟨ha,_,_,_⟩ <;> simp [ha] <;> omega

def Coupled (r i v w : ℕ) := v ≤ i ∧ v+w ≤ r ∧ (v = i ∨ v+w = r)

theorem localLaw {x : V} (hs : Step A B x i j) (h : Coupled r i v w) :
    Coupled r j (step A r v x) (step B r w x) ∧
    load A r v x + v = load B r w x + step A r v x := by
  unfold Coupled at *
  rcases hs with ⟨ha,hb,he⟩ | ⟨ha,hb,he⟩ | ⟨ha,hb,_,_⟩ <;>
    simp [step,load,ha,hb] <;> (try split_ifs) <;> omega

theorem transport (h : Scan A B l i j) (hc : Coupled r i v w) :
    Coupled r j (run A r v l) (run B r w l) ∧
    gain A r v l + v = gain B r w l + run A r v l := by
  induction l generalizing i v w with
  | nil =>
    change i = j at h
    subst j
    exact ⟨hc,rfl⟩
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    obtain ⟨hs',he⟩ := localLaw hs hc
    obtain ⟨hc',he'⟩ := ih ht hs'
    refine ⟨hc',?_⟩
    simp only [gain,run]
    omega

theorem invariant (h : Scan A B l i i) (r : ℕ) : energy A l r = energy B l r := by
  obtain ⟨v,_,hv,he⟩ := fixedInterval (fun v => run A r v l)
    (fun _ _ h => (compareRun A l h).1) (Nat.zero_le (min r i)) (Nat.zero_le _)
    (le_min (bound A l (min_le_left r i)) (below h (min_le_right r i)))
  change run A r v l = v at he
  let a := if v = i then 0 else r-v
  have hloop (w : ℕ) (hw : a ≤ w) (hw' : w ≤ r-v) :
      a ≤ run B r w l ∧ run B r w l ≤ r-v := by
    have hc : Coupled r i v w := by unfold Coupled; unfold a at *; split_ifs at * <;> omega
    have ht := (transport h hc).1
    rw [he] at ht
    unfold Coupled at ht
    unfold a
    split <;> omega
  have hab : a ≤ r-v := by unfold a; split <;> omega
  obtain ⟨w,hw,hw',hf⟩ := fixedInterval (fun w => run B r w l)
    (fun _ _ h => (compareRun B l h).1) hab (hloop _ le_rfl hab).1 (hloop _ hab le_rfl).2
  have hc : Coupled r i v w := by unfold Coupled; unfold a at hw; split_ifs at hw <;> omega
  have ht := (transport h hc).2
  rw [energy_eq he, energy_eq (show run B r w l = w from hf)]
  omega

end Carrier

theorem Matched.energy {V : Type*} [DecidableEq V] {k : ℕ} {a b : Layer V k} {l : List V}
    (h : Matched l a b) : Carrier.energy a.val l = Carrier.energy b.val l := by
  obtain ⟨_,hi⟩ := h
  exact funext (Carrier.invariant hi)

end KneserProof

namespace KneserProof.Carrier
variable {V : Type*} [DecidableEq V] {A B : Finset V} {l : List V} {r u v w i j : ℕ}

def Near (r u v : ℕ) := u ≤ r ∧ u ≤ v ∧ v ≤ u+1

theorem nearStep (h : Near r u v) (A : Finset V) (x : V) :
    Near r (step A r u x) (step A (r+1) v x) ∧ load A r u x ≤ load A (r+1) v x := by
  unfold Near at *
  by_cases ha : x ∈ A <;> simp [step,load,ha] <;> (try split_ifs) <;> omega

theorem nearRun (h : Near r u v) (A : Finset V) (l : List V) :
    Near r (run A r u l) (run A (r+1) v l) ∧ gain A r u l ≤ gain A (r+1) v l := by
  induction l generalizing u v with
  | nil => exact ⟨h,le_rfl⟩
  | cons x l ih =>
    obtain ⟨hn,hl⟩ := nearStep h A x
    obtain ⟨hr,hg⟩ := ih hn
    exact ⟨hr,Nat.add_le_add hl hg⟩

theorem nextFixed (hu : u ≤ r) (he : run A r u l = u) :
    ∃ v, Near r u v ∧ run A (r+1) v l = v := by
  have h₁ := (nearRun (show Near r u u from ⟨hu,le_rfl,by omega⟩) A l).1
  have h₂ := (nearRun (show Near r u (u+1) from ⟨hu,by omega,le_rfl⟩) A l).1
  rw [he] at h₁ h₂
  obtain ⟨v,hv,hv',hf⟩ := fixedInterval (fun v => run A (r+1) v l)
    (fun _ _ h => (compareRun A l h).1) (Nat.le_succ u) h₁.2.1 h₂.2.2
  exact ⟨v,⟨hu,hv,hv'⟩,hf⟩

theorem increasing (A : Finset V) (l : List V) (r : ℕ) :
    energy A l r ≤ energy A l (r+1) := by
  obtain ⟨_,hu,he⟩ := fixed A l r
  obtain ⟨_,hn,hf⟩ := nextFixed hu he
  rw [energy_eq he,energy_eq hf]
  exact (nearRun hn A l).2

def credit (u v w : ℕ) := if u < v ∧ v = w then 1 else 0

theorem creditStep (h : Near r u v) (g : Near (r+1) v w) (A : Finset V) (x : V) :
    load A r u x + load A (r+2) w x +
        credit (step A r u x) (step A (r+1) v x) (step A (r+2) w x) ≤
      2 * load A (r+1) v x + credit u v w := by
  unfold Near at *
  by_cases ha : x ∈ A <;> simp only [credit,step,load,ha,if_true,if_false,true_and,false_and]
  · by_cases h₁ : u < r
    · have h₂ : v < r+1 := by omega
      have h₃ : w < r+2 := by omega
      simp [h₁,h₂,h₃,
        min_eq_right (show v+1 ≤ r+1 by omega),min_eq_right (show w+1 ≤ r+2 by omega)]
    · split_ifs <;> omega
  · split_ifs <;> omega

theorem creditRun (h : Near r u v) (g : Near (r+1) v w) (A : Finset V) (l : List V) :
    gain A r u l + gain A (r+2) w l +
        credit (run A r u l) (run A (r+1) v l) (run A (r+2) w l) ≤
      2 * gain A (r+1) v l + credit u v w := by
  induction l generalizing u v w with
  | nil => simp [gain,run]
  | cons x l ih =>
    have ht := ih (nearStep h A x).1 (nearStep g A x).1
    rw [show r+1+1 = r+2 by rfl] at ht
    have hs := creditStep h g A x
    simp only [gain,run]
    omega

noncomputable def column (A : Finset V) (l : List V) (r : ℕ) := energy A l (r+1) - energy A l r

theorem concave (A : Finset V) (l : List V) (r : ℕ) :
    column A l (r+1) ≤ column A l r := by
  obtain ⟨u,hu,he⟩ := fixed A l r
  obtain ⟨v,hv,hf⟩ := nextFixed hu he
  obtain ⟨w,hw,hg⟩ := nextFixed (show v ≤ r+1 by unfold Near at hv; omega) hf
  have hc := creditRun hv hw A l
  rw [he,hf,hg,← energy_eq he,← energy_eq hf,← energy_eq hg] at hc
  unfold column
  omega

theorem sumColumns (A : Finset V) (l : List V) (r : ℕ) :
    ∑ i ∈ Finset.range r, column A l i = energy A l r := by
  induction r with
  | zero =>
    have h (v : ℕ) : gain A 0 v l = 0 := by
      induction l generalizing v with
      | nil => rfl
      | cons x l ih => simp [gain,load,ih]
    simp [energy,h]
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,column,Nat.add_sub_of_le (increasing A l r)]

theorem fullGain (h : Scan A B l i j) (hi : i + tally A l ≤ r) :
    run A r i l = j ∧ gain A r i l = tally A l := by
  induction l generalizing i with
  | nil => exact ⟨h,rfl⟩
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    rw [tallyCons] at hi
    have hh : step A r i x = t ∧ load A r i x = if x ∈ A then 1 else 0 := by
      rcases hs with ⟨ha,_,he⟩ | ⟨ha,_,he⟩ | ⟨ha,_,_,_⟩ <;>
        simp [step,load,ha] at hi ⊢ <;> omega
    obtain ⟨hr,hg⟩ := ih ht (by rw [← hh.1]; unfold step; split <;> simp_all <;> omega)
    rw [run,gain,hh.1,hh.2,hr,hg,tallyCons,add_comm]
    exact ⟨rfl,rfl⟩

end KneserProof.Carrier

namespace KneserProof
variable {V : Type*} {A B : Finset V} {l : List V} {i j k s : ℕ}

theorem byLength {motive : List V → Prop} (l : List V)
    (ind : ∀ l, (∀ v : List V, v.length < l.length → motive v) → motive l) : motive l :=
  (measure (List.length (α := V))).wf.induction l ind

theorem Scan.pop (h : Scan A B l i j) (hij : j < i) :
    ∃ u x v, l = u ++ x :: v ∧ Block A B u ∧ Down A B x ∧ Scan A B v (i-1) j := by
  induction l using byLength generalizing i with
  | ind l ih =>
    cases l with
    | nil => exact (hij.ne (show i = j from h).symm).elim
    | cons x l =>
      obtain ⟨t,hs,ht⟩ := h
      rcases hs with ⟨ha,hb,rfl⟩ | ⟨ha,hb,rfl⟩ | ⟨_,_,hi,_⟩
      · obtain ⟨u,y,v,he,hu,hy,hv⟩ := ih l (by simp) ht (by omega)
        rw [Nat.add_sub_cancel] at hv
        obtain ⟨w,z,p,hp,hw,hz,ht'⟩ := ih v (by simp [he]; omega) hv hij
        refine ⟨(x :: (u ++ [y])) ++ w,z,p,?_,(hu.wrap ⟨ha,hb⟩ hy).append hw,hz,ht'⟩
        simp [he,hp]
      · exact ⟨[],x,l,rfl,Block.empty A B,⟨ha,hb⟩,ht⟩
      · omega

inductive Forest (A B : Finset V) : List V → ℕ → Prop
  | empty : Forest A B [] 0
  | gap {x l s} : Idle A B x → Forest A B l s → Forest A B (x :: l) (s+1)
  | tree {x y u l s} : Up A B x → Block A B u → Down A B y →
      Forest A B l s → Forest A B (x :: (u ++ y :: l)) s

theorem Scan.parse (h : Scan A B l 0 0) : ∃ s, Forest A B l s := by
  induction l using byLength with
  | ind l ih =>
    cases l with
    | nil => exact ⟨0,.empty⟩
    | cons x l =>
      obtain ⟨t,hs,ht⟩ := h
      rcases hs with ⟨ha,hb,rfl⟩ | ⟨_,_,he⟩ | ⟨ha,hb,_,rfl⟩
      · obtain ⟨u,y,v,he,hu,hy,hv⟩ := ht.pop (by decide)
        obtain ⟨s,hv'⟩ := ih v (by simp [he]; omega) hv
        exact ⟨s,he.symm ▸ Forest.tree ⟨ha,hb⟩ hu hy hv'⟩
      · omega
      · obtain ⟨s,hf⟩ := ih l (by simp) ht
        exact ⟨s+1,.gap ⟨ha,hb⟩ hf⟩

variable [DecidableEq V]

theorem tallyAppend (A : Finset V) (l r : List V) :
    tally A (l ++ r) = tally A l + tally A r := by simp [tally]

theorem Scan.countOrCut (h : Scan A B l i j) :
    l.length = tally A l + tally B l ∨
    ∃ u v, l = u ++ v ∧ Scan A B u i 0 ∧ Scan A B v 0 j := by
  induction l generalizing i with
  | nil => left; simp [tally]
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    rcases ih ht with he | ⟨u,v,he,hu,hv⟩
    · rcases hs with ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩ | ⟨ha,hb,hi,hj⟩
      · left; simp [he,tallyCons,ha,hb]; omega
      · left; simp [he,tallyCons,ha,hb]; omega
      · subst i t
        exact Or.inr ⟨[],x :: l,rfl,rfl,⟨0,Or.inr (Or.inr ⟨ha,hb,rfl,rfl⟩),ht⟩⟩
    · exact Or.inr ⟨x :: u,v,by simp [he],⟨t,hs,hu⟩,hv⟩

theorem Block.size (h : Block A B l) : l.length = 2 * tally A l := by
  have := (h l.length).high le_rfl
  omega

theorem Forest.size (h : Forest A B l s) : l.length = 2 * tally A l + s := by
  induction h with
  | empty => simp [tally]
  | gap hx _ ih => rw [List.length_cons,tallyCons,if_neg hx.1]; omega
  | tree hx hu hy _ ih =>
    have := hu.size
    rw [List.length_cons,List.length_append,List.length_cons,tallyCons,if_pos hx.1,
      tallyAppend,tallyCons,if_neg hy.1]
    omega

theorem Matched.cut {a b : Layer V k} (h : Matched l a b) (hn : l.Nodup)
    (hl : ∀ x, x ∈ l) (hs : 2*k < l.length) :
    ∃ u v, l = u ++ v ∧ Scan a.val b.val (v ++ u) 0 0 ∧
      tally a.val (v ++ u) = k ∧ Forest a.val b.val (v ++ u) (l.length - 2*k) := by
  obtain ⟨i,hi⟩ := h
  have ha := (tallyTotal a.val hn hl).trans a.property
  have hb := (tallyTotal b.val hn hl).trans b.property
  rcases hi.countOrCut with he | ⟨u,v,he,hu,hv⟩
  · omega
  have ht := hv.append hu
  obtain ⟨s,hf⟩ := ht.parse
  have ha' : tally a.val (v ++ u) = k := by
    rw [he,tallyAppend] at ha
    rw [tallyAppend,add_comm,ha]
  have hc := hf.size
  rw [List.length_append,ha'] at hc
  have hlen : l.length = u.length + v.length := by simp [he]
  exact ⟨u,v,he,ht,ha',show Forest _ _ _ _ from (show s = l.length - 2*k by omega) ▸ hf⟩

end KneserProof

namespace KneserProof
namespace Carrier
variable {V : Type*} [DecidableEq V] {k : ℕ} {a b : Layer V k} {l : List V}

theorem run_append (A : Finset V) (r i : ℕ) (u v : List V) :
    run A r i (u ++ v) = run A r (run A r i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons x u ih => exact ih _

theorem gain_append (A : Finset V) (r i : ℕ) (u v : List V) :
    gain A r i (u ++ v) = gain A r i u + gain A r (run A r i u) v := by
  induction u generalizing i with
  | nil => simp [run,gain]
  | cons x u ih => simp only [List.cons_append,gain,run,ih,add_assoc]

theorem rotate (A : Finset V) (u v : List V) (r : ℕ) :
    energy A (u ++ v) r = energy A (v ++ u) r := by
  obtain ⟨i,_,hi⟩ := fixed A (u ++ v) r
  rw [energy_eq hi]
  rw [run_append] at hi
  have hh : run A r (run A r i u) (v ++ u) = run A r i u := by rw [run_append,hi]
  rw [energy_eq hh,gain_append,gain_append,hi,add_comm]

theorem saturated (h : Matched l a b) (hn : l.Nodup) (hl : ∀ x, x ∈ l)
    (hs : 2*k < l.length) {r : ℕ} (hr : k ≤ r) : energy a.val l r = k := by
  obtain ⟨u,v,he,ht,ha,_⟩ := h.cut hn hl hs
  obtain ⟨hf,hg⟩ := fullGain (r := r) ht (by omega)
  rw [he,rotate,energy_eq hf,hg,ha]

theorem columns (h : Matched l a b) (hn : l.Nodup) (hl : ∀ x, x ∈ l)
    (hs : 2*k < l.length) : ∑ i ∈ Finset.range k, column a.val l i = k := by
  rw [sumColumns,saturated h hn hl hs le_rfl]

theorem colBound (h : Matched l a b) (hn : l.Nodup) (hl : ∀ x, x ∈ l)
    (hs : 2*k < l.length) (i : ℕ) : column a.val l i ≤ k := by
  by_cases hi : i < k
  · refine le_trans ?_ (columns h hn hl hs).le
    exact Finset.single_le_sum (f := column a.val l) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
  · unfold column
    rw [saturated h hn hl hs (show k ≤ i+1 by omega),saturated h hn hl hs (by omega)]
    omega

noncomputable def speed (a : Layer V k) (l : List V) (j : ℕ) :=
  ∑ i ∈ Finset.range k, if j < column a.val l i then 1 else 0

theorem speed_antitone (a : Layer V k) (l : List V) : Antitone (speed a l) := by
  intro u v huv
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem countUnder {c d : ℕ} (hc : c ≤ d) :
    (∑ j ∈ Finset.range d, if j < c then 1 else 0) = c := by
  have he : (Finset.range d).filter (· < c) = Finset.range c := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter,he]
  simp

theorem speedSum (h : Matched l a b) (hn : l.Nodup) (hl : ∀ x, x ∈ l)
    (hs : 2*k < l.length) : ∑ j ∈ Finset.range k, speed a l j = k := by
  unfold speed
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl (fun i _ => countUnder (colBound h hn hl hs i))).trans
    (columns h hn hl hs)

theorem speed_positive (a : Layer V k) (l : List V) (hk : 0 < k) (j : ℕ) :
    0 < speed a l j ↔ j < column a.val l 0 := by
  have hm : Antitone (column a.val l) := antitone_nat_of_succ_le (concave a.val l)
  constructor
  · intro h
    by_contra! h'
    have hz : speed a l j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (not_lt.mpr ((hm (Nat.zero_le i)).trans h'))
    omega
  · intro h
    have ht := Finset.single_le_sum
      (f := fun i => if j < column a.val l i then 1 else 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
    rw [if_pos h] at ht
    exact ht

end Carrier

theorem Matched.speeds {V : Type*} [DecidableEq V] {k : ℕ} {a b : Layer V k} {l : List V}
    (h : Matched l a b) : Carrier.speed a l = Carrier.speed b l := by
  funext j
  have hc : Carrier.column a.val l = Carrier.column b.val l := by
    funext i
    unfold Carrier.column
    rw [h.energy]
  unfold Carrier.speed
  rw [hc]

end KneserProof

namespace KneserProof.Pivot
variable {V : Type*} [LinearOrder V] {l : List V} {k : ℕ} {p i j : V}
  {x y z w : Layer V k}

def Moved (p i : V) (y z : Layer V k) :=
  p ∉ y.val ∧ i ∈ y.val ∧ ∀ t, t ∈ z.val ↔ t = p ∨ (t ∈ y.val ∧ t ≠ i)

omit [LinearOrder V] in
theorem Moved.target (h : Moved p i y z) (g : Moved p i y w) : z = w := by
  apply Subtype.ext
  ext t
  rw [h.2.2,g.2.2]

theorem Moved.source (h : Moved p i x z) (g : Moved p i y z) : x = y := by
  apply Subtype.ext
  ext t
  by_cases ht : t = p
  · subst t
    exact iff_of_false h.1 g.1
  by_cases hi : t = i
  · subst t
    exact iff_of_true h.2.1 g.2.1
  have he := (h.2.2 t).symm.trans (g.2.2 t)
  simpa [ht,hi] using he

def Candidate (l : List V) (p : V) (x : Layer V k) (i : V) (z : Layer V k) :=
  p ∉ x.val ∧ ∃ y w, Matched l x y ∧ Matched l z w ∧ Moved p i y z ∧ i ∉ w.val

def Last (l : List V) (p : V) (x : Layer V k) (i : V) (z : Layer V k) :=
  Candidate l p x i z ∧ ∀ j w, Candidate l p x j w → j ≤ i

def Selected (l : List V) (p : V) (x z : Layer V k) :=
  ∃ i, Last l p x i z ∧ ∀ j y, Last l p y j z → j ≤ i

theorem Candidate.valid (hl : ∀ t, t ∈ l) (h : Candidate l p x i z) :
    Connector l x z := by
  obtain ⟨hp,y,w,hy,hw,hm,hi⟩ := h
  refine ⟨y,w,hy,hw,Or.inr ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩⟩
  · intro t ht hz
    rcases (hm.2.2 t).mp hz with rfl | ⟨ht',_⟩
    · exact hp ht
    · exact Finset.disjoint_left.mp (hy.disjoint hl) ht ht'
  · intro t ht ht'
    by_cases hi' : t = i
    · exact hi (hi' ▸ ht')
    exact Finset.disjoint_left.mp (hw.disjoint hl) ((hm.2.2 t).mpr (.inr ⟨ht,hi'⟩)) ht'

theorem Selected.valid (hl : ∀ t, t ∈ l) (h : Selected l p x z) : Connector l x z := by
  obtain ⟨_,⟨hc,_⟩,_⟩ := h
  exact hc.valid hl

theorem Selected.mark (h : Selected l p x z) : p ∉ x.val ∧ p ∈ z.val := by
  obtain ⟨_,⟨⟨hp,_,_,_,_,hm,_⟩,_⟩,_⟩ := h
  exact ⟨hp,(hm.2.2 p).mpr (.inl rfl)⟩

theorem Selected.target (hl : ∀ t, t ∈ l) (h : Selected l p x z)
    (g : Selected l p x w) : z = w := by
  obtain ⟨i,⟨hi,hmax⟩,_⟩ := h
  obtain ⟨j,⟨hj,gmax⟩,_⟩ := g
  have he := le_antisymm (hmax j w hj) (gmax i z hi)
  subst j
  obtain ⟨_,a,_,ha,_,hm,_⟩ := hi
  obtain ⟨_,b,_,hb,_,gm,_⟩ := hj
  cases ha.unique hl hb
  exact hm.target gm

theorem Selected.source (hl : ∀ t, t ∈ l) (h : Selected l p x z)
    (g : Selected l p y z) : x = y := by
  obtain ⟨i,hi,hmax⟩ := h
  obtain ⟨j,hj,gmax⟩ := g
  have he := le_antisymm (hmax j y hj) (gmax i x hi)
  subst j
  obtain ⟨⟨_,a,_,ha,_,hm,_⟩,_⟩ := hi
  obtain ⟨⟨_,b,_,hb,_,gm,_⟩,_⟩ := hj
  cases hm.source gm
  exact ha.reverse.unique (by simpa using hl) hb.reverse

theorem Selected.apart (hl : ∀ t, t ∈ l) (h : Selected l p x z)
    (g : Selected l p y w) (hne : (x,z) ≠ (y,w)) : Separate (x,z) (y,w) := by
  refine ⟨?_,?_,?_,?_⟩
  · change y ≠ x
    rintro rfl
    exact hne (Prod.ext rfl (h.target hl g))
  · exact fun e => g.mark.1 ((show y = z from e).symm ▸ h.mark.2)
  · exact fun e => h.mark.1 ((show w = x from e) ▸ g.mark.2)
  · change w ≠ z
    rintro rfl
    exact hne (Prod.ext (h.source hl g) rfl)

theorem Candidate.atTop (h : Candidate l p x i z) (hi : ∀ j, j ≤ i) :
    Selected l p x z :=
  ⟨i,⟨h,fun j _ _ => hi j⟩,fun j _ _ => hi j⟩

variable [Fintype V]

theorem lastExists (h : Candidate l p x i z) : ∃ j w, Last l p x j w := by
  classical
  let s := Finset.univ.filter (fun j => ∃ w, Candidate l p x j w)
  have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,h⟩
  have hn : s.Nonempty := ⟨i,hs⟩
  obtain ⟨w,hw⟩ := (Finset.mem_filter.mp (s.max'_mem hn)).2
  exact ⟨_,w,hw,fun j y hy => s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy⟩)⟩

theorem selectedExists (h : Last l p x i z) : ∃ y, Selected l p y z := by
  classical
  let s := Finset.univ.filter (fun j => ∃ y, Last l p y j z)
  have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h⟩
  have hn : s.Nonempty := ⟨i,hs⟩
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp (s.max'_mem hn)).2
  exact ⟨y,_,hy,fun j w hw => s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw⟩)⟩

noncomputable def family (l : List V) (p : V) (k : ℕ) : List (Layer V k × Layer V k) := by
  classical
  exact (Finset.univ.filter (fun e : Layer V k × Layer V k => Selected l p e.1 e.2)).toList

theorem mem_family {e : Layer V k × Layer V k} :
    e ∈ family l p k ↔ Selected l p e.1 e.2 := by
  classical
  simp [family]

theorem disjointFamily (hl : ∀ t, t ∈ l) (p : V) (k : ℕ) :
    (family l p k).Pairwise Separate := by
  classical
  have hn : (family l p k).Nodup := by unfold family; exact Finset.nodup_toList _
  exact hn.pairwise_of_forall_ne (fun _ hx _ hy hne =>
    (mem_family.mp hx).apart hl (mem_family.mp hy) hne)

end KneserProof.Pivot

namespace KneserProof
variable {V : Type*} {A B C D : Finset V} {l : List V} {i j k t u : ℕ}

theorem Scan.contract (h : Scan A B l i j) (g : Scan C D l t u)
    (he : ∀ x ∈ l, x ∈ A ↔ x ∈ C) : u ≤ j + (t-i) := by
  induction l generalizing i t with
  | nil =>
    change i = j at h
    change t = u at g
    omega
  | cons x l ih =>
    obtain ⟨a,ha,h'⟩ := h
    obtain ⟨b,hb,g'⟩ := g
    have hh := ih h' g' (fun y hy => he y (List.mem_cons_of_mem _ hy))
    have := he x List.mem_cons_self
    unfold Step at ha hb
    grind

variable [DecidableEq V]

def FloorUp (A B : Finset V) (l : List V) (i j : ℕ) :=
  ∃ v x w, l = v ++ x :: w ∧ Scan A B v i 0 ∧ x ∈ A ∧ Scan A B w 1 j

theorem Scan.floorOrLower (h : Scan A B l i j) :
    FloorUp A B l i j ∨
    ((i = 0 → j = 0 ∧ tally A l = 0) ∧
      (0 < j → 0 < i ∧ Scan A B l (i-1) (j-1))) := by
  induction l generalizing i with
  | nil =>
    change i = j at h
    subst j
    exact Or.inr ⟨fun hi => ⟨hi,rfl⟩,fun hi => ⟨hi,rfl⟩⟩
  | cons x l ih =>
    obtain ⟨a,ha,ht⟩ := h
    rcases ih ht with ⟨v,y,w,he,hv,hy,hw⟩ | ⟨hz,hp⟩
    · exact Or.inl ⟨x :: v,y,w,by simp [he],⟨a,ha,hv⟩,hy,hw⟩
    by_cases hi : i = 0
    · subst i
      rcases ha with ⟨hx,_,rfl⟩ | ⟨_,_,he⟩ | ⟨hx,_,_,rfl⟩
      · exact Or.inl ⟨[],x,l,rfl,rfl,hx,ht⟩
      · omega
      · obtain ⟨hj,hl⟩ := hz rfl
        exact Or.inr ⟨fun _ => ⟨hj,by simp [tallyCons,hx,hl]⟩,fun hj' => by omega⟩
    right
    refine ⟨fun he => (hi he).elim,fun hj => ⟨by omega,?_⟩⟩
    obtain ⟨ha',hh⟩ := hp hj
    refine ⟨a-1,?_,hh⟩
    unfold Step at ha ⊢
    grind

theorem floorLoop (A : Finset V) (l : List V) (hn : l.Nodup)
    (hs : 2 * tally A l ≤ l.length) (hk : 0 < tally A l) :
    ∃ B i, FloorUp A B l i i := by
  classical
  obtain ⟨B,i,hi⟩ := scanLoop A l hn hs
  have hex : ∃ t, Scan A B l t t := ⟨i,hi⟩
  rcases (Nat.find_spec hex).floorOrLower with h | ⟨hz,hp⟩
  · exact ⟨B,_,h⟩
  have ht : 0 < Nat.find hex := Nat.pos_of_ne_zero (fun e => hk.ne' (hz e).2)
  exact (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) (hp ht).2).elim

end KneserProof

namespace KneserProof.Pivot
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q : V} {l : List V} {x y : Layer V k}

theorem candidateExists (hn : (p :: q :: l).Nodup) (hl : ∀ t, t ∈ p :: q :: l)
    (hk : 0 < k) (hs : 2*k ≤ l.length) (h : Matched (p :: q :: l) x y)
    (hx : p ∉ x.val) (hy : p ∉ y.val) :
    ∃ i z, Candidate (p :: q :: l) p x i z := by
  have hq : q ∉ y.val := by
    obtain ⟨_,a,ha,b,hb,_⟩ := h
    unfold Step at ha hb
    grind
  have ht := (tallyTotal y.val hn hl).trans y.property
  rw [tallyCons,tallyCons,if_neg hy,if_neg hq] at ht
  obtain ⟨hp,hn'⟩ := List.nodup_cons.mp hn
  obtain ⟨hq',hn''⟩ := List.nodup_cons.mp hn'
  obtain ⟨B,t,v,i,w,he,hv,hi,hw⟩ := floorLoop y.val l hn'' (by omega) (by omega)
  have hpi : p ≠ i := by rintro rfl; exact hy hi
  have ht' : p ∉ y.val.erase i := fun hp => hy (Finset.mem_of_mem_erase hp)
  let z : Layer V k := ⟨insert p (y.val.erase i),by
    rw [Finset.card_insert_of_notMem ht', Finset.card_erase_of_mem hi, y.property]
    omega⟩
  have hm : Moved p i y z := by
    refine ⟨hy,hi,fun a => ?_⟩
    simp [z,and_comm]
  obtain ⟨d,hd⟩ := matchExists hn hl (k := k) (by simp; omega) z
  refine ⟨i,z,hx,y,d,h,hd,hm,?_⟩
  have hpz : p ∈ z.val := (hm.2.2 p).mpr (.inl rfl)
  have hqz : q ∉ z.val := by
    have : p ≠ q := fun e => hp (e ▸ List.mem_cons_self)
    simp [hm.2.2,hq,Ne.symm this]
  obtain ⟨r,a,ha,b,hb,hb'⟩ := hd
  have hbr : b = r := by unfold Step at ha hb; grind
  subst b
  subst l
  obtain ⟨c,hv',hc⟩ := hb'.split
  obtain ⟨e,hs',hw'⟩ := hc
  intro he'
  have hce : c = e+1 := by unfold Step at hs'; grind
  have heq : ∀ a ∈ w ++ v, a ∈ y.val ↔ a ∈ z.val := by
    intro a ha'
    have ham : a ∈ v ++ i :: w := by simp at ha' ⊢; tauto
    have hap : a ≠ p := by rintro rfl; exact hp (List.mem_cons_of_mem _ ham)
    have hai : a ≠ i := by
      rintro rfl
      simp only [List.nodup_append,List.nodup_cons] at hn''
      simp at ha'
      tauto
    simp [hm.2.2,hap,hai]
  have := (hw.append hv).contract (hw'.append hv') heq
  omega

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv
variable {V : Type*} [Fintype V] {k : ℕ} {l : List V}
  {f : Perm (Layer V k)} {a : Layer V k} {p q : V}

def Always (f : Perm (Layer V k)) (a : Layer V k) (p : V) :=
  ∀ x, f.SameCycle a x → p ∈ x.val ∨ p ∈ (f x).val

theorem Always.next (hp : Always f a p) (hm : ∀ x, Matched (p :: q :: l) x (f x)) :
    Always f a q := by
  intro x hx
  by_contra! h
  have localStep (y : Layer V k) : (p ∈ y.val → p ∉ (f y).val) ∧
      (q ∈ y.val → q ∉ (f y).val) ∧ (p ∈ y.val → q ∉ y.val → q ∈ (f y).val) := by
    obtain ⟨_,_,h₁,_,h₂,_⟩ := hm y
    unfold Step at h₁ h₂
    grind
  have hpx : p ∉ x.val := fun hx' => h.2 ((localStep x).2.2 hx' h.1)
  have start : p ∈ (f x).val ↔ q ∉ (f x).val := iff_of_true ((hp x hx).resolve_left hpx) h.2
  have step (y : Layer V k) (hy : f.SameCycle a y ∧ (p ∈ y.val ↔ q ∉ y.val)) :
      f.SameCycle a (f y) ∧ (p ∈ (f y).val ↔ q ∉ (f y).val) := by
    refine ⟨hy.1.apply_right,?_⟩
    have := hp y hy.1
    have := localStep y
    grind
  have he := orbitClosed (s := fun y => f.SameCycle a y ∧ (p ∈ y.val ↔ q ∉ y.val))
    step (Perm.SameCycle.refl f x).apply_right.symm ⟨hx.apply_right,start⟩
  exact hpx (he.2.mpr h.1)

theorem Always.all (hp : Always f a p) (r : List V) (hm : ∀ x, Matched ((p :: l) ++ r) x (f x)) :
    ∀ q ∈ p :: l, Always f a q := by
  induction l generalizing r p with
  | nil => simpa using hp
  | cons q l ih =>
    have hq := hp.next (l := l ++ r) hm
    have ht : ∀ x, Matched ((q :: l) ++ (r ++ [p])) x (f x) := by
      intro x
      have h : Matched ([p] ++ ((q :: l) ++ r)) x (f x) := hm x
      simpa using h.rotate
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hp
    · exact ih hq _ ht z hz

variable [DecidableEq V]

omit [Fintype V] in
theorem coveredLength {A B : Finset V} {i j : ℕ} (h : Scan A B l i j)
    (hc : ∀ p ∈ l, p ∈ A ∨ p ∈ B) : l.length = tally A l + tally B l := by
  induction l generalizing i with
  | nil => simp [tally]
  | cons x l ih =>
    obtain ⟨_,hs,ht⟩ := h
    have hh := ih ht (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    have := hc x List.mem_cons_self
    rw [List.length_cons,tallyCons,tallyCons]
    unfold Step at hs
    grind

theorem gapOrbit (hn : (p :: l).Nodup) (hl : ∀ t, t ∈ p :: l)
    (hs : 2*k < (p :: l).length) (hm : ∀ x, Matched (p :: l) x (f x)) (a : Layer V k) :
    ∃ x, f.SameCycle a x ∧ p ∉ x.val ∧ p ∉ (f x).val := by
  by_contra! hh
  have hp : Always f a p := by
    intro x hx
    exact or_iff_not_imp_left.mpr (hh x hx)
  have ha := hp.all [] (by simpa using hm)
  obtain ⟨_,hi⟩ := hm a
  have hc := coveredLength hi (fun t ht => ha t ht a (.refl _ _))
  rw [tallyTotal _ hn hl,tallyTotal _ hn hl,a.property,(f a).property] at hc
  omega

end KneserProof.Pivot

namespace KneserProof.Pivot
variable {V : Type*} [LinearOrder V] {k : ℕ} {l v u w : List V}
    {x y z d b : Layer V k} {p i j m : V} {r t : ℕ}

theorem splitOrder (hs : l.Pairwise (· < ·)) (hi : i ∈ l) (hj : j ∈ l) (hij : i < j) :
    ∃ v u w, l = v ++ i :: (u ++ j :: w) := by
  obtain ⟨v,s,rfl⟩ := List.mem_iff_append.mp hi
  have hj' : j ∈ s := by
    rcases List.mem_append.mp hj with h | h
    · exact (hij.asymm ((List.pairwise_append.mp hs).2.2 j h i List.mem_cons_self)).elim
    · exact (List.mem_cons.mp h).resolve_left hij.ne'
  obtain ⟨u,w,rfl⟩ := List.mem_iff_append.mp hj'
  exact ⟨v,u,w,rfl⟩

theorem tailHeight (hs : (p :: (v ++ i :: (u ++ j :: w))).Pairwise (· < ·))
    (hm : Moved p i y z) (hp : p ∈ b.val)
    (hy : Matched (p :: (v ++ i :: (u ++ j :: w))) y b)
    (hz : Scan z.val d.val (p :: v) r 0) (hu : Scan z.val d.val u 0 0)
    (hw : Scan z.val d.val w 0 r) (hj : j ∉ z.val) : 0 < r := by
  have hpi := (List.pairwise_cons.mp hs).1
  obtain ⟨h₁,h₂,h₃⟩ := List.pairwise_append.mp (List.pairwise_cons.mp hs).2
  have hi := (List.pairwise_cons.mp h₂).1
  obtain ⟨_,a,ha,h⟩ := hy
  obtain ⟨c,hv,h⟩ := h.split
  obtain ⟨e,he,h⟩ := h
  obtain ⟨f,hf,g,hg,hw'⟩ := h.split
  obtain ⟨s,hp',hv'⟩ := hz
  have hpz := (hm.2.2 p).mpr (.inl rfl)
  have hjy : j ∉ y.val := fun h => hj ((hm.2.2 j).mpr
    (.inr ⟨h,(hi j (by simp)).ne'⟩))
  have agree (a : V) (h : a ∈ v ++ i :: (u ++ j :: w)) (hne : a ≠ i) :
      a ∈ z.val ↔ a ∈ y.val := by simp [hm.2.2,(hpi a h).ne',hne]
  have hc := hv'.contract hv (fun a h => agree a (by simp [h]) (h₃ a h i List.mem_cons_self).ne)
  have hf' := hu.contract hf (fun a h => agree a (by simp [h]) (hi a (by simp [h])).ne')
  have hw'' := hw.contract hw' (fun a h => agree a (by simp [h]) (hi a (by simp [h])).ne')
  have hiy := hm.2.1
  unfold Step at ha he hg hp'
  grind

theorem shiftGap (hn : l.Nodup) (hl : ∀ a, a ∈ l)
    (hsize : 2*k ≤ l.length) (h : Matched l x y) (hx : p ∉ x.val)
    (hm : Moved p i y z) (him : i ≠ m) (hmz : m ∈ z.val) (hmp : m ≠ p)
    (he : l = v ++ i :: (u ++ m :: w))
    (h₁ : ∃ d : Finset V, Scan z.val d (w ++ v) 1 0 ∧
      ∀ C D a b, Scan C D u a b → (∀ t ∈ u, t ∈ z.val ↔ t ∈ C) → b ≤ a - 1) :
    ∃ z', Candidate l p x m z' := by
  have hmy := ((hm.2.2 m).mp hmz).resolve_left hmp
  have hp' : p ∉ y.val.erase m := fun hp => hm.1 (Finset.mem_of_mem_erase hp)
  let z' : Layer V k := ⟨insert p (y.val.erase m),by
    rw [Finset.card_insert_of_notMem hp', Finset.card_erase_of_mem hmy.1,y.property]
    have := Finset.card_pos.mpr (show y.val.Nonempty from ⟨m,hmy.1⟩)
    rw [y.property] at this
    omega⟩
  have hm' : Moved p m y z' := ⟨hm.1,hmy.1,fun a => by simp [z',and_comm]⟩
  obtain ⟨d,hd⟩ := matchExists hn hl hsize z'
  refine ⟨z',hx,y,d,h,hd,hm',?_⟩
  have agree (t : V) (hi : t ≠ i) (hj : t ≠ m) : t ∈ z.val ↔ t ∈ z'.val := by
    simp [hm.2.2,hm'.2.2,hi,hj]
  subst l
  obtain ⟨_,hn,hv₀⟩ := List.nodup_append.mp hn
  obtain ⟨hi₀,hn⟩ := List.nodup_cons.mp hn
  obtain ⟨_,hn,hu₀⟩ := List.nodup_append.mp hn
  have hw₀ := (List.nodup_cons.mp hn).1
  obtain ⟨r,hr⟩ := hd
  obtain ⟨a,hv,b,hb,hb'⟩ := hr.split
  obtain ⟨c,hc,e,he',hw⟩ := hb'.split
  obtain ⟨D,hD,hu⟩ := h₁
  have hcb := hu _ _ _ _ hc (fun t ht => agree t (fun et => hi₀ (by simp [← et,ht]))
    (hu₀ t ht m List.mem_cons_self))
  have hab := hD.contract (hw.append hv) (by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact agree t (fun et => hi₀ (by simp [← et,ht])) (fun et => hw₀ (et ▸ ht))
    · exact agree t (hv₀ t ht i List.mem_cons_self) (hv₀ t ht m (by simp)))
  have hiz := (hm'.2.2 i).mpr (.inr ⟨hm.2.1,him⟩)
  intro hmd
  unfold Step at hb he'
  grind

end KneserProof.Pivot

namespace KneserProof.Pivot
variable {V : Type*} [LinearOrder V] {k : ℕ} {l : List V}
  {x y z b : Layer V k} {p i : V}

theorem Last.noLater (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hsize : 2*k ≤ (p :: l).length)
    (h : Last (p :: l) p x i z) (hx : Matched (p :: l) x y)
    (hy : Matched (p :: l) y b) (hp : p ∈ b.val)
    {d : Layer V k} (hd : Matched (p :: l) z d)
    {j : V} (hjz : j ∉ z.val) (hj : j ∉ d.val) : j ≤ i := by
  obtain ⟨⟨hxp,y₀,d₀,h₀,hd₀,hm,hi⟩,hmax⟩ := h
  cases hx.unique hl h₀
  cases hd.unique hl hd₀
  by_contra! hij
  have hip : i ≠ p := by rintro rfl; exact hm.1 hm.2.1
  have hjp : j ≠ p := by rintro rfl; exact hjz ((hm.2.2 _).mpr (.inl rfl))
  have hiz : i ∉ z.val := by simp [hm.2.2,hip]
  obtain ⟨v,u,w,rfl⟩ := splitOrder (List.pairwise_cons.mp hs).2
    ((List.mem_cons.mp (hl i)).resolve_left hip) ((List.mem_cons.mp (hl j)).resolve_left hjp) hij
  obtain ⟨r,hr⟩ := hd
  change Scan _ _ ((p :: v) ++ i :: (u ++ j :: w)) _ _ at hr
  obtain ⟨a,hv,c,hc,ht⟩ := hr.split
  obtain ⟨e,hu,f,hf,hw⟩ := ht.split
  have h₀ : a = 0 ∧ c = 0 ∧ e = 0 ∧ f = 0 := by
    unfold Step at hc hf
    grind
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h₀
  have hr := tailHeight hs hm hp hy hv hu hw hjz
  obtain ⟨s,m,t,rfl,hs',hmz,ht'⟩ := hw.floorOrLower.resolve_right
    (fun h => hr.ne' (h.1 rfl).1)
  have hpm : p < m := (List.pairwise_cons.mp hs).1 _ (by simp)
  have him : i < m := (List.pairwise_cons.mp
    (List.pairwise_append.mp (List.pairwise_cons.mp hs).2).2.1).1 _ (by simp)
  suffices hh : ∃ z', Candidate (p :: (v ++ i :: (u ++ j :: (s ++ m :: t)))) p x m z' by
    exact him.not_ge (hmax m _ hh.choose_spec)
  refine shiftGap (v := p :: v) (u := u ++ j :: s) (w := t)
    hn hl hsize hx hxp hm him.ne hmz hpm.ne' (by simp) ?_
  refine ⟨_,ht'.append hv,?_⟩
  intro C D a b hscan hagree
  obtain ⟨e,he,f,hf,hf'⟩ := hscan.split
  have h₁ := hu.contract he (fun t ht => hagree t (by simp [ht]))
  have h₂ := hs'.contract hf' (fun t ht => hagree t (by simp [ht]))
  have hjc := mt (hagree j (by simp)).mpr hjz
  unfold Step at hf
  grind

theorem Last.ready (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hsize : 2*k ≤ (p :: l).length)
    (h : Last (p :: l) p x i z) (hx : Matched (p :: l) x y)
    (hy : Matched (p :: l) y b) (hp : p ∈ b.val) : Selected (p :: l) p x z := by
  refine ⟨i,h,?_⟩
  rintro j x' ⟨⟨_,y',d',_,hd',hm',hj⟩,_⟩
  have hjp : j ≠ p := by rintro rfl; exact hm'.1 hm'.2.1
  exact h.noLater hn hl hs hsize hx hy hp hd' (by simp [hm'.2.2,hjp]) hj

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv
variable {V : Type*} [Fintype V] {k : ℕ} {l : List V}
  {p q : V} {f : Perm (Layer V k)}

omit [Fintype V] in
theorem zeroScanOrbit (a : Layer V k)
    (h : ∀ x, f.SameCycle a x → Scan x.val (f x).val l 0 0) :
    ∀ t ∈ l, t ∉ a.val := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hn (x : Layer V k) (hx : f.SameCycle a x) : p ∉ x.val := by
      obtain ⟨_,hs,_⟩ := h (f.symm x) hx.symm_apply_right
      rw [f.apply_symm_apply] at hs
      unfold Step at hs
      grind
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hn a (.refl _ _)
    apply ih _ t ht
    intro x hx
    obtain ⟨i,hs,ht⟩ := h x hx
    have he : i = 0 := by
      have := hn x hx
      unfold Step at hs
      grind
    exact he ▸ ht

variable [LinearOrder V]

theorem readyOrbit (hn : (p :: l).Nodup) (hl : ∀ t, t ∈ p :: l)
    (hk : 0 < k) (hs : 2*k < (p :: l).length) (hm : ∀ x, Matched (p :: l) x (f x))
    (a : Layer V k) :
    ∃ x, f.SameCycle a x ∧ p ∉ x.val ∧ p ∉ (f x).val ∧ p ∈ (f (f x)).val := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := gapOrbit hn hl hs hm a
  by_contra! hh
  have step (x : Layer V k) (hx : f.SameCycle a x ∧ p ∉ x.val ∧ p ∉ (f x).val) :
      f.SameCycle a (f x) ∧ p ∉ (f x).val ∧ p ∉ (f (f x)).val :=
    ⟨hx.1.apply_right,hx.2.2,hh x hx.1 hx.2.1 hx.2.2⟩
  have hz : ∀ x, f.SameCycle a x → Scan x.val (f x).val (p :: l) 0 0 := by
    intro x hx
    obtain ⟨_,hx₁,hx₂⟩ := orbitClosed (s := fun x =>
      f.SameCycle a x ∧ p ∉ x.val ∧ p ∉ (f x).val) step (hu.symm.trans hx) ⟨hu,hu₁,hu₂⟩
    obtain ⟨i,t,hi,ht⟩ := hm x
    have he : i = 0 := by unfold Step at hi; grind
    subst i
    exact ⟨t,hi,ht⟩
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < a.val.card by rw [a.property]; exact hk)
  exact zeroScanOrbit a hz t (hl t) ht

theorem activeOrbit (hn : (p :: q :: l).Nodup) (hl : ∀ t, t ∈ p :: q :: l)
    (hs : (p :: q :: l).Pairwise (· < ·)) (hk : 0 < k) (hlen : 2*k ≤ l.length)
    (hm : ∀ x, Matched (p :: q :: l) x (f x)) (a : Layer V k) :
    ∃ x z, f.SameCycle a x ∧ Selected (p :: q :: l) p x z := by
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := readyOrbit hn hl hk (by simp; omega) hm a
  obtain ⟨_,_,hc⟩ := candidateExists hn hl hk hlen (hm x) h₁ h₂
  obtain ⟨_,z,hz⟩ := lastExists hc
  exact ⟨x,z,hx,hz.ready hn hl hs (by simp; omega) (hm x) (hm (f x)) h₃⟩

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv OMA.S_oeis_a354568

variable {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
  {l : List V} {p : V} {f : Perm (Layer V k)}

def Descent (l : List V) (p : V) (f : Perm (Layer V k)) :=
  ∃ (root : Layer V k) (rank : Layer V k → ℕ), ∀ a,
    p ∉ a.val → p ∉ (f a).val →
    f.SameCycle a root ∨ ∃ x z b, f.SameCycle a x ∧ Selected l p x z ∧
      f.SameCycle z b ∧ p ∉ b.val ∧ p ∉ (f b).val ∧ rank b < rank a

theorem Descent.connected (hn : (p :: l).Nodup) (hl : ∀ t, t ∈ p :: l)
    (hs : 2*k < (p :: l).length) (hm : ∀ x, Matched (p :: l) x (f x))
    (hd : Descent (p :: l) p f) :
    ConnectedBy (p :: l) (family (p :: l) p k) := by
  obtain ⟨root,rank,hstep⟩ := hd
  intro R hr hf he
  have hc (a b : Layer V k) (hab : f.SameCycle a b) : R a b :=
    orbitClosed (s := R a) (fun x hx => hr.trans hx (hf _ _ (hm x))) hab (hr.refl _)
  have go (n : ℕ) (a : Layer V k) (hn : rank a = n)
      (ha : p ∉ a.val) (hb : p ∉ (f a).val) : R a root := by
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      rcases hstep a ha hb with h | ⟨x,z,b,hax,hxz,hzb,hb,hb',hlt⟩
      · exact hc a root h
      have he' : R x z := he (x,z) (mem_family.mpr hxz)
      exact hr.trans (hc a x hax) (hr.trans he' (hr.trans (hc z b hzb)
        (ih (rank b) (by omega) b rfl hb hb')))
  have all (x : Layer V k) : R x root := by
    obtain ⟨a,hxa,ha,hb⟩ := gapOrbit hn hl hs hm x
    exact hr.trans (hc x a hxa) (go _ a rfl ha hb)
  exact fun a b => hr.trans (all a) (hr.symm (all b))

theorem Descent.connectors (hn : (p :: l).Nodup) (hl : ∀ t, t ∈ p :: l)
    (hs : 2*k < (p :: l).length) (hm : ∀ x, Matched (p :: l) x (f x))
    (hd : Descent (p :: l) p f) : HasConnectors (p :: l) k :=
  ⟨_,disjointFamily hl p k,hd.connected hn hl hs hm,
    fun _ he => (mem_family.mp he).valid hl⟩

def Ranked (n k : ℕ) :=
  ∀ (p : Fin n) (l : List (Fin n)), List.finRange n = p :: l →
    ∀ f : Perm (Vertex n k), (∀ x, Matched (p :: l) x (f x)) → Descent (p :: l) p f

theorem Ranked.hasConnectors {n : ℕ} (hk : 1 ≤ k) (hs : 2*k < n) (h : Ranked n k) :
    HasConnectors (List.finRange n) k := by
  obtain ⟨g,hm,_⟩ := kneserFactor n k hk hs
  have hn := List.nodup_finRange n
  have hl : ∀ t, t ∈ List.finRange n := by simp
  have ht : 2*k < (List.finRange n).length := by simpa using hs
  cases he : List.finRange n with
  | nil => simp [he] at ht
  | cons p l =>
    rw [he] at hn hl ht hm
    exact (h p l he g hm).connectors hn hl ht hm

theorem reduction
    (odd : ∀ k, 3 ≤ k → (kneser (2*k+1) k).IsHamiltonian)
    (links : ∀ n k : ℕ, 3 ≤ k → 2*k+2 ≤ n → n < 2*k*k →
      2 * (n-k).choose k < n.choose k → Ranked n k) :
    ∀ n k : ℕ, 1 ≤ k → 2*k < n → (n,k) ≠ (5,2) → (kneser n k).IsHamiltonian := by
  intro n k hk hn he
  by_cases hs : k ≤ 2 ∨ n.choose k ≤ 2 * (n-k).choose k
  · exact smallOrDense n k hk hn he hs
  by_cases hl : 2*k*k ≤ n
  · exact large n k hk hn hl
  by_cases h1 : n = 2*k+1
  · subst n
    exact odd k (by omega)
  exact ofConnectors n k hk hn
    ((links n k (by omega) (by omega) (by omega) (by omega)).hasConnectors hk hn)

end KneserProof.Pivot

namespace KneserProof.Carrier
variable {V : Type*} [DecidableEq V] {A B : Finset V} {l : List V} {r i j : ℕ}

theorem gain_congr (he : ∀ x ∈ l, x ∈ A ↔ x ∈ B) :
    gain A r i l = gain B r i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [gain,gain,ih (fun a ha => he a (List.mem_cons_of_mem _ ha))]
    simp only [load,step,he x List.mem_cons_self]

theorem startFree (h : Scan A B l 0 j) (hi : i ≤ r) :
    gain B r i l = gain B r 0 l := by
  have h₁ := (transport h (show Coupled r 0 0 i from ⟨le_rfl,by omega,.inl rfl⟩)).2
  have h₂ := (transport h (show Coupled r 0 0 0 from ⟨le_rfl,by omega,.inl rfl⟩)).2
  omega

theorem extraLoad (h : Scan A B l i j) (hc : ∀ x ∈ l, x ∈ A ∨ x ∈ B) (hi : i < r) :
    gain A r (i+1) l < gain A r i l ∨ (j < r ∧ run A r i l = j) := by
  induction l generalizing i with
  | nil => exact .inr ⟨(show i = j from h) ▸ hi,h⟩
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    have h' := ih ht (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    rcases hs with ⟨ha,_,rfl⟩ | ⟨ha,_,rfl⟩ | ⟨ha,hb,_⟩
    · by_cases he : i+1 < r
      · simpa [gain,run,step,load,ha,he,hi,min_eq_right (show i+2 ≤ r by omega),
          min_eq_right (show i+1 ≤ r by omega)] using h' he
      · have he' : r = i+1 := by omega
        subst r
        left
        simp [gain,step,load,ha]
    · have hh : t < r := by omega
      simpa [gain,run,step,load,ha] using h' hh
    · exact ((hc x List.mem_cons_self).elim ha hb).elim

theorem pivotGain {p i : V} {u w : List V} {D : Finset V} {j t : ℕ}
    (hp : p ∉ A) (hi : i ∈ A) (hp' : p ∈ B) (hi' : i ∉ B)
    (hu : ∀ x ∈ u, x ∈ A ↔ x ∈ B) (hw : ∀ x ∈ w, x ∈ A ↔ x ∈ B)
    (hx : Scan D A u 0 j) {C : Finset V}
    (hz : Scan B C (w ++ p :: u) 0 0) (ht : Scan B C w 0 t)
    (hc : ∀ x ∈ w, x ∈ B ∨ x ∈ C) (hr : 0 < r) :
    energy A (p :: (u ++ i :: w)) r ≤ energy B (p :: (u ++ i :: w)) r ∧
    (gain B r 1 w < gain B r 0 w → run B r 0 w < r →
      energy A (p :: (u ++ i :: w)) r < energy B (p :: (u ++ i :: w)) r) := by
  have hh : run B r 0 (i :: (w ++ p :: u)) = 0 := by
    simpa [run,step,hi'] using (show run B r 0 (w ++ p :: u) = 0 from
      Nat.eq_zero_of_le_zero (below hz le_rfl))
  change energy A ((p :: u) ++ (i :: w)) r ≤ energy B ((p :: u) ++ (i :: w)) r ∧
    (_ → _ → energy A ((p :: u) ++ (i :: w)) r < energy B ((p :: u) ++ (i :: w)) r)
  rw [rotate A,rotate B,List.cons_append,energy_eq hh]
  obtain ⟨v,_,hv⟩ := fixed A (i :: (w ++ p :: u)) r
  rw [energy_eq hv]
  have hb := (compareRun (r := r) A (i :: (w ++ p :: u)) (Nat.zero_le v)).2
  have hu₁ := startFree hx (r := r) (i := run A r 1 w - 1)
    (le_trans (Nat.sub_le _ _) (bound _ _ hr))
  have hu₂ := startFree hx (r := r) (i := min r (run B r 0 w + 1)) (min_le_left _ _)
  have hw₁ : gain A r 1 w = gain B r 1 w := gain_congr hw
  have hu₃ : gain B r (min r (run B r 0 w + 1)) u = gain A r 0 u :=
    (gain_congr (fun x hx => (hu x hx).symm)).trans hu₂
  have ha : gain A r 0 (i :: (w ++ p :: u)) = 1 + (gain B r 1 w + gain A r 0 u) := by
    simp only [gain,gain_append,step,load,hi,hp,hr,true_and,if_true,false_and,if_false,
      Nat.zero_add,min_eq_right (show 1 ≤ r from hr),hu₁,hw₁]
  have hb' : gain B r 0 (i :: (w ++ p :: u)) = gain B r 0 w +
      ((if run B r 0 w < r then 1 else 0) + gain A r 0 u) := by
    simp [gain,gain_append,step,load,hi',hp',hu₃]
  rw [ha] at hb
  rw [hb']
  have hle := (compareRun (r := r) B w (Nat.zero_le 1)).2
  have hlt := extraLoad ht hc hr
  change gain B r 1 w < gain B r 0 w ∨ _ at hlt
  by_cases he : run B r 0 w < r
  · rw [if_pos he]
    constructor
    · omega
    · intro h _
      omega
  · rw [if_neg he]
    exact ⟨by omega,fun _ h => (he h).elim⟩

end KneserProof.Carrier

namespace KneserProof.Pivot
open Carrier
variable {V : Type*} [LinearOrder V] {k : ℕ} {p i : V} {l : List V}
  {x y z b : Layer V k}

omit [LinearOrder V] in
theorem heightSum {A B C D : Finset V} {a b c d : ℕ}
    (h : Scan A B l a b) (g : Scan C D l c d)
    (he : ∀ t ∈ l, t ∈ B ↔ t ∈ C) (hc : ∀ t ∈ l, t ∈ C ∨ t ∈ D) : b+d ≤ a+c := by
  induction l generalizing a c with
  | nil => exact le_of_eq (congrArg₂ Nat.add (show a = b from h) (show c = d from g)).symm
  | cons t l ih =>
    obtain ⟨u,hu,ht⟩ := h
    obtain ⟨v,hv,gt⟩ := g
    apply le_trans (ih ht gt (fun z hz => he z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc z (List.mem_cons_of_mem _ hz)))
    have := he t List.mem_cons_self
    have := hc t List.mem_cons_self
    unfold Step at hu hv
    grind

theorem Last.rank (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hsize : 2*k ≤ (p :: l).length)
    (h : Last (p :: l) p x i z) (hx : Matched (p :: l) x y)
    (hy : Matched (p :: l) y b) (hp : p ∈ b.val) (r : ℕ) (hr : 0 < r) :
    energy x.val (p :: l) r ≤ energy z.val (p :: l) r ∧
    (∀ q : V, i < q → q ∉ x.val → q ∉ y.val →
      ∃ c : ℕ, 0 < c ∧ energy x.val (p :: l) c < energy z.val (p :: l) c) ∧
    (r = 1 → ∀ q : V, (∀ a, a ≤ q) → q ∉ y.val →
      energy x.val (p :: l) r < energy z.val (p :: l) r) := by
  rw [hx.energy]
  obtain ⟨hxp,y₀,d,h₀,hd,hm,hi⟩ := h.1
  cases hx.unique hl h₀
  have hip : i ≠ p := by rintro rfl; exact hm.1 hm.2.1
  obtain ⟨u,w,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp (hl i)).resolve_left hip)
  have hpi := (List.pairwise_cons.mp hs).1
  have ho := List.pairwise_append.mp (List.pairwise_cons.mp hs).2
  have hiw := (List.pairwise_cons.mp ho.2.1).1
  have hu (a : V) (ha : a ∈ u) : a ∈ y.val ↔ a ∈ z.val := by
    simp [hm.2.2,(hpi a (by simp [ha])).ne',(ho.2.2 a ha i List.mem_cons_self).ne]
  have hw (a : V) (ha : a ∈ w) : a ∈ y.val ↔ a ∈ z.val := by
    simp [hm.2.2,(hpi a (by simp [ha])).ne',(hiw a ha).ne']
  have hc (a : V) (ha : a ∈ w) : a ∈ z.val ∨ a ∈ d.val := by
    by_contra! hh
    exact (hiw a ha).not_ge (h.noLater hn hl hs hsize hx hy hp hd hh.1 hh.2)
  have hiz : i ∉ z.val := by simp [hm.2.2,hip]
  obtain ⟨j,a,ha,ht⟩ := hx
  have ha' : j = 0 ∧ a = 0 := by have := hm.1; unfold Step at ha; grind
  obtain ⟨rfl,rfl⟩ := ha'
  obtain ⟨_,hu',_,_,hxw⟩ := ht.split
  obtain ⟨t,ht⟩ := hd
  change Scan _ _ ((p :: u) ++ i :: w) _ _ at ht
  obtain ⟨a,hv,c,hc',ht⟩ := ht.split
  have he : a = 0 ∧ c = 0 := by unfold Step at hc'; grind
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨hle,hlt⟩ := pivotGain hm.1 hm.2.1 ((hm.2.2 p).mpr (.inl rfl)) hiz
    hu hw hu' (ht.append hv) ht hc hr
  have after (q : V) (hiq : i < q) : q ∈ w := by
    rcases List.mem_cons.mp (hl q) with rfl | hq'
    · exact ((hpi i (by simp)).asymm hiq).elim
    rcases List.mem_append.mp hq' with hq' | hq'
    · exact ((ho.2.2 q hq' i List.mem_cons_self).asymm hiq).elim
    exact (List.mem_cons.mp hq').resolve_left hiq.ne'
  refine ⟨hle,?_,?_⟩
  · intro q hiq hqx hqy
    have hqw := after q hiq
    have hqz := mt (hw q hqw).mpr hqy
    have hqd := (hc q hqw).resolve_left hqz
    refine ⟨t+1,Nat.succ_pos _,?_⟩
    apply (pivotGain hm.1 hm.2.1 ((hm.2.2 p).mpr (.inl rfl)) hiz
      hu hw hu' (ht.append hv) ht hc (Nat.succ_pos t)).2
    · obtain ⟨v,s,rfl⟩ := List.mem_iff_append.mp hqw
      obtain ⟨a,_,b,hb,hs⟩ := hxw.split
      obtain ⟨c,hv,d',hd',hs'⟩ := ht.split
      have hh := heightSum hs hs' (fun x hx => hw x (by simp [hx]))
        (fun x hx => hc x (by simp [hx]))
      have htc : t+1 ≤ c := by unfold Step at hb hd'; grind
      have hh' := (extraLoad hv (fun x hx => hc x (by simp [hx])) (Nat.succ_pos t)).resolve_right
        (fun h => htc.not_gt h.1)
      have htail := (compareRun z.val (q :: s)
        (compareRun (r := t+1) z.val v (Nat.zero_le 1)).1 (r := t+1)).2
      rw [gain_append,gain_append]
      exact Nat.add_lt_add_of_lt_of_le hh' htail
    · exact Nat.lt_succ_of_le (below ht le_rfl)
  rintro rfl q hq hqy
  have hiq : i < q := lt_of_le_of_ne (hq i) (by rintro rfl; exact hqy hm.2.1)
  have hqw := after q hiq
  apply hlt
  · cases w with
    | nil => simp at hqw
    | cons a w =>
      obtain ⟨_,ha,_⟩ := ht
      have haz := hc a List.mem_cons_self
      have h₁ : a ∈ z.val := by unfold Step at ha; grind
      simp [gain,load,step,h₁]
  · obtain ⟨v,s,rfl⟩ := List.mem_iff_append.mp hqw
    have he : s = [] := by
      by_contra hn'
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil s hn'
      have hs' := (List.pairwise_cons.mp (List.pairwise_append.mp
        (List.pairwise_cons.mp ho.2.1).2).2.1).1
      exact (hs' a ha).not_ge (hq a)
    subst s
    have hqz := mt (hw q hqw).mpr hqy
    have hb := bound z.val v (show 0 ≤ 1 by decide)
    simp [run_append,run,step,hqz]
    omega

end KneserProof.Pivot

namespace KneserProof.Pivot
open Carrier
variable {V : Type*} [DecidableEq V] {A B : Finset V} {l : List V} {i j : ℕ}

def bits (A : Finset V) (l : List V) := l.map fun x => decide (x ∈ A)

def expand : List Bool → List Bool
  | [] => []
  | false :: w => false :: expand w
  | true :: w => true :: false :: expand w

def shifted : List Bool → List Bool
  | [] => []
  | false :: w => false :: shifted w
  | true :: w => false :: true :: shifted w

theorem expand_append (u v : List Bool) : expand (u ++ v) = expand u ++ expand v := by
  induction u with
  | nil => rfl
  | cons a l ih => cases a <;> simp [expand,ih]

theorem expand_shifted (u : List Bool) : shifted u ++ [false] = false :: expand u := by
  induction u with
  | nil => rfl
  | cons a l ih => cases a <;> simp [expand,shifted,ih]

theorem shifted_append (u v : List Bool) : shifted (u ++ v) = shifted u ++ shifted v := by
  induction u with
  | nil => rfl
  | cons a l ih => cases a <;> simp [shifted,ih]

theorem bits_count (A : Finset V) (l : List V) : (bits A l).count true = tally A l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tallyCons,← ih]
    by_cases ha : a ∈ A <;> simp [bits,ha]

theorem expand_stats (w : List Bool) :
    (expand w).count true = w.count true ∧
    (expand w).length = 2 * w.count true + w.count false := by
  induction w with
  | nil => simp [expand]
  | cons a l ih => cases a <;> simp [expand,ih] <;> omega

theorem gain_le (A : Finset V) (l : List V) (v : ℕ) : gain A 1 v l ≤ tally A l := by
  induction l generalizing v with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [tallyCons,gain]
    have := ih (step A 1 v x)
    unfold load
    split_ifs <;> grind

theorem flatOfGain (h : Scan A B l 0 0) (he : gain A 1 0 l = tally A l) :
    ∃ w, bits A l = expand w := by
  induction l using byLength with
  | ind l ih =>
    cases l with
    | nil => exact ⟨[],rfl⟩
    | cons x l =>
      obtain ⟨t,hs,ht⟩ := h
      by_cases hx : x ∈ A
      · have h₁ : t = 1 := by unfold Step at hs; grind
        subst t
        cases l with
        | nil => exact (Nat.one_ne_zero ht).elim
        | cons y l =>
          obtain ⟨b,hb,hc⟩ := ht
          have hy : y ∉ A := by
            intro hy
            have := gain_le A l 1
            simp [gain,tallyCons,step,load,hx,hy] at he
            omega
          have h₀ : b = 0 := by unfold Step at hb; grind
          subst b
          simp [gain,tallyCons,step,load,hx,hy] at he
          obtain ⟨w,hw⟩ := ih l (by simp) hc (by omega)
          exact ⟨true :: w,by simp [bits,expand,hx,hy,← hw]⟩
      · have h₀ : t = 0 := by unfold Step at hs; grind
        subst t
        simp [gain,tallyCons,step,load,hx] at he
        obtain ⟨w,hw⟩ := ih l (by simp) ht he
        exact ⟨false :: w,by simp [bits,expand,hx,← hw]⟩

theorem flatScan (h : Scan A B l i j) {w : List Bool} (he : bits A l = expand w) :
    j ≤ i ∧ (i = j → bits B l = shifted w) := by
  induction w generalizing l i with
  | nil =>
    simp [bits,expand] at he
    subst l
    exact ⟨le_of_eq (show i = j from h).symm,fun _ => rfl⟩
  | cons a w ih =>
    cases l with
    | nil => cases a <;> simp [bits,expand] at he
    | cons x l =>
      obtain ⟨t,hs,ht⟩ := h
      cases a with
      | false =>
        simp only [bits,List.map_cons,expand,List.cons.injEq,decide_eq_false_iff_not] at he
        obtain ⟨h₁,h₂⟩ := ih ht he.2
        have hx := he.1
        unfold Step at hs
        refine ⟨by grind,fun hij => ?_⟩
        have hb : x ∉ B := by grind
        have hh := h₂ (by grind)
        simp only [bits,List.map_cons,shifted,decide_eq_false hb]
        exact congrArg (false :: ·) hh
      | true =>
        cases l with
        | nil => simp [bits,expand] at he
        | cons y l =>
          simp only [bits,List.map_cons,expand,List.cons.injEq,decide_eq_false_iff_not,
            decide_eq_true_eq] at he
          obtain ⟨b,hb,hc⟩ := ht
          obtain ⟨hx,hy,he⟩ := he
          have hh : b = i ∧ x ∉ B ∧ y ∈ B := by unfold Step at hs hb; grind
          obtain ⟨rfl,h₁,h₂⟩ := hh
          obtain ⟨hle,heq⟩ := ih hc he
          refine ⟨hle,fun hij => ?_⟩
          simp only [bits,List.map_cons,shifted,decide_eq_false h₁,decide_eq_true h₂]
          exact congrArg (fun l => false :: true :: l) (heq hij)

theorem flatMatched {k : ℕ} {x y : Layer V k} {w : List Bool}
    (hm : Matched l x y) (he : bits x.val l = expand w) : bits y.val l = shifted w := by
  obtain ⟨_,h⟩ := hm
  exact (flatScan h he).2 rfl

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q : V} {l : List V}
  {x y : Layer V k} {f : Perm (Layer V k)} {w : List Bool}

theorem bits_append (A : Finset V) (u v : List V) :
    bits A (u ++ v) = bits A u ++ bits A v := List.map_append

theorem bits_cons (A : Finset V) (x : V) (l : List V) :
    bits A (x :: l) = decide (x ∈ A) :: bits A l := rfl

theorem bits_length (A : Finset V) (l : List V) : (bits A l).length = l.length :=
  List.length_map _

theorem shiftHead (h : Matched (p :: l) x y) (he : bits x.val (p :: l) = expand w) :
    bits y.val (l ++ [p]) = expand w := by
  have hh := congrArg (· ++ [false]) (flatMatched h he)
  rw [expand_shifted,bits_cons,List.cons_append,List.cons.injEq] at hh
  rw [bits_append,← hh.2]
  simp [bits_cons,hh.1,show bits y.val [] = [] from rfl]

theorem rotateOne (hm : ∀ x, Matched l x (f x))
    {a : Bool} (he : bits x.val l = expand (w ++ [a])) :
    ∃ y, f.SameCycle x y ∧ bits y.val l = expand (a :: w) := by
  rw [expand_append] at he
  have hlen := congrArg List.length he
  rw [bits_length,List.length_append] at hlen
  cases l with
  | nil => cases a <;> simp [expand] at hlen
  | cons p l =>
    have h₁ := shiftHead (hm x) (w := w ++ [a]) (by rw [expand_append,he])
    rw [expand_append] at h₁
    cases a with
    | false =>
      refine ⟨f x,(Perm.SameCycle.refl _ _).apply_right,?_⟩
      rw [bits_append] at h₁
      obtain ⟨h₂,h₃⟩ := List.append_inj h₁ (by simp [bits_length]; simp [expand] at hlen; omega)
      simp [bits,expand] at h₃
      simp [bits_cons,h₃,h₂,expand]
    | true =>
      cases l with
      | nil => simp [expand] at hlen
      | cons q l =>
        have hrot : Matched (q :: (l ++ [p])) (f x) (f (f x)) :=
          Matched.rotate (l := [p]) (r := q :: l) (hm _)
        have h₂ := shiftHead hrot (w := w ++ [true]) (by rw [expand_append]; exact h₁)
        rw [expand_append,List.append_assoc,bits_append] at h₂
        obtain ⟨h₃,h₄⟩ := List.append_inj h₂ (by simp [bits_length]; simp [expand] at hlen; omega)
        refine ⟨_,(Perm.SameCycle.refl _ _).apply_right.apply_right,?_⟩
        simp [bits,expand] at h₄
        simp [bits_cons,h₃,h₄,expand]

theorem flatMove (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hm : ∀ x, Matched (p :: l) x (f x))
    (he : bits x.val (p :: l) = expand (false :: (w ++ [true]))) :
    ∃ z, Selected (p :: l) p x z ∧ p ∈ (f (f x)).val ∧ bits z.val (p :: l) = expand (true :: (w ++ [false])) := by
  have hy := flatMatched (hm x) he
  rw [bits_cons,shifted,shifted_append] at hy
  have hpy := of_decide_eq_false (List.cons.inj hy).1
  have hpx := of_decide_eq_false (List.cons.inj (show decide (p ∈ x.val) :: bits x.val l =
    false :: expand (w ++ [true]) from he)).1
  obtain ⟨v,t,rfl,hv,ht⟩ := List.map_eq_append_iff.mp (List.cons.inj hy).2
  obtain ⟨a,u,rfl,ha,hu⟩ := List.map_eq_cons_iff.mp
    (show bits (f x).val t = [false,true] from ht)
  obtain ⟨q,rfl,hq⟩ := List.map_eq_singleton_iff.mp hu
  have hqy := of_decide_eq_true hq
  have htop (i : V) : i ≤ q := by
    have ho := List.pairwise_cons.mp hs
    have ho' := List.pairwise_append.mp ho.2
    rcases List.mem_cons.mp (hl i) with rfl | hi
    · exact (ho.1 q (by simp)).le
    rcases List.mem_append.mp hi with hi | hi
    · exact (ho'.2.2 _ hi q (by simp)).le
    simp at hi
    exact hi.elim (fun e => e ▸ ((List.pairwise_cons.mp ho'.2.1).1 q (by simp)).le)
      (fun e => e.le)
  have hpq : p ≠ q := by rintro rfl; exact hpy hqy
  let z : Layer V k := ⟨insert p ((f x).val.erase q),by
    rw [Finset.card_insert_of_notMem (fun h => hpy (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hqy,(f x).property]
    have hpos := Finset.card_pos.mpr (show (f x).val.Nonempty from ⟨q,hqy⟩)
    rw [(f x).property] at hpos
    omega⟩
  have hvz : bits z.val v = shifted w := by
    refine Eq.trans (List.map_inj_left.mpr ?_) hv
    intro i hi
    have hip := ((List.pairwise_cons.mp hs).1 i (by simp [hi])).ne'
    have hiq := ((List.pairwise_append.mp (List.pairwise_cons.mp hs).2).2.2 i hi q (by simp)).ne
    simp [z,hip,hiq]
  have hap := ((List.pairwise_cons.mp hs).1 a (by simp)).ne'
  have haz : a ∉ z.val := by simp [z,hap,of_decide_eq_false ha]
  have hqz : q ∉ z.val := by simp [z,hpq.symm]
  have hpz : p ∈ z.val := Finset.mem_insert_self _ _
  have hz : bits z.val (p :: (v ++ [a,q])) = expand (true :: (w ++ [false])) := by
    rw [bits_cons,bits_append,hvz,expand,expand_append]
    have hh := congrArg (· ++ [false]) (expand_shifted w)
    simp [bits,haz,hqz,hpz,expand] at hh ⊢
    exact hh
  have hq' : q ∉ (f z).val := by
    have hh := flatMatched (hm z) hz
    rw [bits_cons,bits_append,shifted,shifted_append] at hh
    have ht := congrArg List.getLast? hh
    simp [bits,shifted,List.getLast?_cons] at ht
    exact ht
  have hr : p ∈ (f (f x)).val := by
    obtain ⟨r,t,hs,hw⟩ := hm (f x)
    obtain ⟨_,_,_,_,_,hs',hh⟩ := hw.split
    change _ = r at hh
    unfold Step at hs hs'
    grind
  exact ⟨z,Candidate.atTop ⟨hpx,f x,f z,hm x,hm z,⟨hpy,hqy,fun t => by
    simp [z,and_comm]⟩,hq'⟩ htop,hr,hz⟩

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv Carrier
variable {V : Type*} [LinearOrder V] {k : ℕ} {p : V} {l : List V}
  {f : Perm (Layer V k)} {P : Layer V k → Prop}

structure Closed (f : Perm (Layer V k)) (p : V) (l : List V) (P : Layer V k → Prop) : Prop where
  cycle : ∀ x y, f.SameCycle x y → P x → P y
  pivot : ∀ x z, Selected l p x z → p ∈ (f (f x)).val → P x → P z

def Reads (l : List V) (P : Layer V k → Prop) (w : List Bool) :=
  ∃ x, P x ∧ bits x.val l = expand w

theorem Closed.rotate (hc : Closed f p l P) (hm : ∀ x, Matched l x (f x))
    (u v : List Bool) (h : Reads l P (u ++ v)) : Reads l P (v ++ u) := by
  induction v using List.reverseRecOn generalizing u with
  | nil => simpa using h
  | append_singleton v a ih =>
    rw [← List.append_assoc] at h
    obtain ⟨x,hx,he⟩ := h
    obtain ⟨y,hy,hb⟩ := rotateOne hm he
    simpa using ih (a :: u) ⟨y,hc.cycle x y hy hx,hb⟩

theorem Closed.swap (hc : Closed f p (p :: l) P)
    (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hm : ∀ x, Matched (p :: l) x (f x))
    (u v : List Bool) (h : Reads (p :: l) P (u ++ true :: false :: v)) :
    Reads (p :: l) P (u ++ false :: true :: v) := by
  have h' := hc.rotate hm (u ++ [true]) (false :: v) (by simpa using h)
  simp only [List.cons_append,← List.append_assoc] at h'
  obtain ⟨x,hx,he⟩ := h'
  obtain ⟨z,hz,hr,hb⟩ := flatMove hn hl hs hm he
  have ht := hc.rotate hm (true :: v) (u ++ [false]) ⟨z,hc.pivot x z hz hr hx,by
    simpa using hb⟩
  simpa using ht

theorem sortTokens (Q : List Bool → Prop)
    (hs : ∀ u v, Q (u ++ true :: false :: v) → Q (u ++ false :: true :: v))
    (u w : List Bool) (h : Q (u ++ w)) :
    Q (u ++ (List.replicate (w.count false) false ++ List.replicate (w.count true) true)) := by
  have move (u v : List Bool) (n : ℕ) :
      Q (u ++ true :: (List.replicate n false ++ v)) →
      Q (u ++ (List.replicate n false ++ true :: v)) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ]
      intro h'
      simpa using ih (u ++ [false]) (by simpa using hs u _ h')
  induction w generalizing u with
  | nil => simpa using h
  | cons a w ih =>
    have hh := ih (u ++ [a]) (by simpa using h)
    cases a
    · simpa [List.replicate_succ] using hh
    · simpa [List.replicate_succ] using move u (List.replicate (w.count true) true)
        (w.count false) (by simpa using hh)

def target (n k : ℕ) :=
  List.replicate (n-2*k) false ++ List.replicate k true

theorem Closed.flat (hc : Closed f p (p :: l) P)
    (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hm : ∀ x, Matched (p :: l) x (f x))
    {x : Layer V k} (hx : P x) (h₁ : p ∉ x.val) (h₂ : p ∉ (f x).val)
    (he : energy x.val (p :: l) 1 = k) : Reads (p :: l) P (target (p :: l).length k) := by
  have hscan : Scan x.val (f x).val (p :: l) 0 0 := by
    obtain ⟨i,t,hi,ht⟩ := hm x
    have hi' : i = 0 := by unfold Step at hi; grind
    subst i
    exact ⟨t,hi,ht⟩
  have hcount := (tallyTotal x.val hn hl).trans x.property
  rw [energy_eq (Nat.eq_zero_of_le_zero (below hscan (r := 1) le_rfl))] at he
  obtain ⟨w,hw⟩ := flatOfGain hscan (he.trans hcount.symm)
  obtain ⟨ht,hlen⟩ := expand_stats w
  rw [← hw,bits_count,hcount] at ht
  rw [← hw,bits_length] at hlen
  have hfalse : (p :: l).length - 2*k = w.count false := by omega
  have hh := sortTokens (Reads (p :: l) P) (hc.swap hn hl hs hm) [] w ⟨x,hx,hw⟩
  rw [target,hfalse]
  rw [← ht] at hh
  exact hh

theorem bits_unique (hl : ∀ a, a ∈ l) {x y : Layer V k}
    (he : bits x.val l = bits y.val l) : x = y := by
  apply Subtype.ext
  ext a
  simpa using (List.map_inj_left.mp he a (hl a))

end KneserProof.Pivot

namespace KneserProof.Pivot
open Carrier Equiv
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q i : V} {l : List V}
  {A B C : Finset V} {x y z : Layer V k} {a b : ℕ}

theorem scanLength (h : Scan A B l a b) : tally A l + tally B l ≤ l.length := by
  induction l generalizing a with
  | nil => simp [tally]
  | cons x l ih =>
    obtain ⟨t,hs,ht⟩ := h
    have := ih ht
    rw [List.length_cons,tallyCons,tallyCons]
    unfold Step at hs
    grind

theorem doubleGain {r : ℕ} (h : Scan A B l a 0) (g : Scan B C l b 0)
    (hs : l.length ≤ tally A l + tally B l + r) :
    run A r a l = 0 ∧ gain A r a l = tally A l := by
  induction l generalizing a b with
  | nil => exact ⟨h,rfl⟩
  | cons x l ih =>
    have he := h.balance
    have he' := g.balance
    have hle := scanLength g
    obtain ⟨t,hx,ht⟩ := h
    obtain ⟨u,hy,hu⟩ := g
    have h₁ : a+b ≤ r := by omega
    rw [List.length_cons,tallyCons,tallyCons] at hs
    have hh : l.length ≤ tally A l + tally B l + r := by unfold Step at hx; grind
    obtain ⟨h₂,h₃⟩ := ih ht hu hh
    have h₄ := ht.balance
    have h₅ := hu.balance
    have h₆ := scanLength hu
    have h₇ : t+u ≤ r := by omega
    have heq : step A r a x = t ∧ load A r a x = if x ∈ A then 1 else 0 := by
      rcases hx with ⟨ha,_,_⟩ | ⟨ha,_,_⟩ | ⟨ha,_,_,_⟩ <;>
        simp [step,load,ha] <;> omega
    rw [run,gain,heq.1,heq.2,h₂,h₃,tallyCons,add_comm]
    exact ⟨rfl,rfl⟩

theorem consecutive {r : ℕ} (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).length = 2*k+r+1) (hx : Matched (p :: l) x y)
    (hy : Matched (p :: l) y z) (h₁ : p ∉ x.val) (h₂ : p ∉ y.val) (h₃ : p ∉ z.val) :
    energy x.val (p :: l) r = k := by
  obtain ⟨a,t,ha,ht⟩ := hx
  obtain ⟨b,u,hb,hu⟩ := hy
  have he : a = 0 ∧ t = 0 ∧ b = 0 ∧ u = 0 := by unfold Step at ha hb; grind
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  have hc := (tallyTotal x.val hn hl).trans x.property
  have hd := (tallyTotal y.val hn hl).trans y.property
  rw [tallyCons,if_neg h₁] at hc
  rw [tallyCons,if_neg h₂] at hd
  rw [List.length_cons] at hs
  obtain ⟨hr,hg⟩ := doubleGain (r := r) ht hu (by omega)
  have hf : run x.val r 0 (p :: l) = 0 := by simp [run,step,h₁,hr]
  rw [energy_eq hf]
  simp [gain,load,step,h₁,hg,← hc]

theorem earlierIdle (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hsize : 2*k+2 ≤ (p :: l).length)
    (h : Last (p :: l) p x i z) (hx : Matched (p :: l) x y)
    {b d : Layer V k} (hy : Matched (p :: l) y b) (hp : p ∈ b.val)
    (hz : Matched (p :: l) z d) :
    ∃ j, j < i ∧ j ∉ z.val ∧ j ∉ d.val := by
  by_contra! hh
  have he : (p :: l).toFinset ⊆ insert i (z.val ∪ d.val) := by
    intro j _
    by_cases ha : j ∈ z.val ∨ j ∈ d.val
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr ha)
    push Not at ha
    have hle := h.noLater hn hl hs (by omega) hx hy hp hz ha.1 ha.2
    exact Finset.mem_insert.mpr (.inl (hle.eq_of_not_lt (fun hlt => ha.2 (hh j hlt ha.1))))
  have hh₁ := Finset.card_le_card he
  rw [List.toFinset_card_of_nodup hn] at hh₁
  have hh₂ := Finset.card_insert_le i (z.val ∪ d.val)
  have hh₃ := Finset.card_union_le z.val d.val
  rw [z.property,d.property] at hh₃
  omega

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q : V} {l u v : List V}
  {x y z : Layer V k} {f : Perm (Layer V k)}

def Drive (f : Perm (Layer V k)) (p : V) (x z : Layer V k) :=
  p ∈ x.val ∨ p ∈ (f x).val → z = f x

def Advance (f : Perm (Layer V k)) (p : V) (x z : Layer V k) :=
  Drive f p x z ∧ (p ∈ x.val ∨ p ∈ z.val) ∧
  (z = f x ∨ ∃ i, Moved p i (f x) z ∧ ∃ j, j < i ∧ j ∉ z.val ∧ j ∉ (f z).val)

theorem Advance.apart (hl : ∀ a, a ∈ l) (hm : ∀ x, Matched l x (f x))
    (h : Advance f p x z) (t : V) : t ∈ x.val → t ∉ z.val := by
  intro ht hz
  have hh := Finset.disjoint_left.mp ((hm x).disjoint hl) ht
  rcases h.2.2 with rfl | ⟨i,hi,_⟩
  · exact hh hz
  rcases (hi.2.2 t).mp hz with rfl | ⟨hy,_⟩
  · exact hh (h.1 (.inl ht) ▸ hz)
  · exact hh hy

def Live (f : Perm (Layer V k)) (p : V) (u : List V) :=
  ∃ P : Layer V k → Prop, (∃ x, P x) ∧
    ∀ x, P x → ∃ z, P z ∧ Advance f p x z ∧ ∀ t ∈ u, t ∈ x.val ∨ t ∈ z.val

theorem Live.next {a : V} (hn : l = u ++ a :: q :: v)
    (hl : ∀ t, t ∈ l) (hs : l.Pairwise (· < ·))
    (hm : ∀ x, Matched l x (f x)) (h : Live f p (u ++ [a])) :
    Live f p ((u ++ [a]) ++ [q]) := by
  subst l
  obtain ⟨P,hne,hstep⟩ := h
  have localStep (x z : Layer V k) (hz : P z) (ha : Advance f p x z)
      (hx : a ∈ x.val) (hq : q ∉ x.val) : q ∈ z.val := by
    have hq' : q ∈ (f x).val := by
      obtain ⟨_,ht⟩ := hm x
      obtain ⟨_,_,_,h₁,_,h₂,_⟩ := ht.split
      unfold Step at h₁ h₂
      grind
    rcases ha.2.2 with rfl | ⟨i,hi,j,hji,hj,hj'⟩
    · exact hq'
    by_cases he : q = i
    · subst i
      obtain ⟨b,_,hb,hc⟩ := hstep z hz
      have hb' := hb.1 (.inl ((hi.2.2 p).mpr (.inl rfl)))
      have hjm : j ∈ u ++ [a] := by
        rcases List.mem_append.mp (hl j) with hu | ht
        · exact List.mem_append_left _ hu
        rcases List.mem_cons.mp ht with rfl | ht
        · simp
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (lt_irrefl _ hji).elim
        have ho := (List.pairwise_cons.mp (List.pairwise_cons.mp
          (List.pairwise_append.mp hs).2.1).2).1
        exact (hji.asymm (ho j ht)).elim
      exact (hj' (hb' ▸ (hc j hjm).resolve_left hj)).elim
    exact (hi.2.2 q).mpr (.inr ⟨hq',he⟩)
  by_cases he : ∃ x, P x ∧ (a ∈ x.val ↔ q ∉ x.val)
  · refine ⟨fun x => P x ∧ (a ∈ x.val ↔ q ∉ x.val),he,?_⟩
    rintro x ⟨hx,hax⟩
    obtain ⟨z,hz,ha,hc⟩ := hstep x hx
    have h₁ := ha.apart hl hm a
    have h₂ := ha.apart hl hm q
    have h₃ := hc a (by simp)
    have h₄ := localStep x z hz ha
    refine ⟨z,⟨hz,by grind⟩,ha,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hc _ ht
    obtain rfl := List.mem_singleton.mp ht
    grind
  · refine ⟨P,hne,?_⟩
    intro x hx
    obtain ⟨z,hz,ha,hc⟩ := hstep x hx
    refine ⟨z,hz,ha,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hc _ ht
    obtain rfl := List.mem_singleton.mp ht
    have hh := hc a (by simp)
    by_contra! hh'
    exact hh.elim (fun h => he ⟨x,hx,iff_of_true h hh'.1⟩)
      (fun h => he ⟨z,hz,iff_of_true h hh'.2⟩)

theorem Live.all {a : V} (hl : ∀ t, t ∈ u ++ a :: v)
    (hs : (u ++ a :: v).Pairwise (· < ·)) (hm : ∀ x, Matched (u ++ a :: v) x (f x))
    (h : Live f p (u ++ [a])) : Live f p (u ++ a :: v) := by
  induction v generalizing u a with
  | nil => exact h
  | cons q v ih =>
    have ht := h.next (q := q) (v := v) rfl hl hs hm
    simpa using ih (u := u ++ [a]) (a := q) (by simpa using hl) (by simpa using hs)
      (by simpa using hm) ht

theorem noDrive (hn : (p :: l).Nodup) (hl : ∀ t, t ∈ p :: l)
    (hs : (p :: l).Pairwise (· < ·)) (hm : ∀ x, Matched (p :: l) x (f x))
    (hsize : 2*k < (p :: l).length) (h : Live f p [p]) : False := by
  obtain ⟨P,⟨x,hx⟩,hstep⟩ := Live.all (u := []) (a := p) (v := l) hl hs hm h
  obtain ⟨z,_,_,hc⟩ := hstep x hx
  have he : (p :: l).toFinset ⊆ x.val ∪ z.val := fun t _ => Finset.mem_union.mpr (hc t (hl t))
  have hh := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup hn,x.property,z.property] at hh
  omega

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv Carrier OMA.S_oeis_a354568
variable {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ} {p q : V} {l : List V}
  {f : Perm (Layer V k)} {P : Layer V k → Prop}

theorem Closed.pause (hc : Closed f p (p :: q :: l) P) (hne : ∃ x, P x)
    (hn : (p :: q :: l).Nodup) (hl : ∀ a, a ∈ p :: q :: l)
    (hs : (p :: q :: l).Pairwise (· < ·)) (hk : 0 < k) (hlen : 2*k ≤ l.length)
    (hm : ∀ x, Matched (p :: q :: l) x (f x)) :
    ∃ x, P x ∧ p ∉ x.val ∧ p ∉ (f x).val ∧ p ∉ (f (f x)).val := by
  by_contra! hh
  refine noDrive hn hl hs hm (by simp; omega) ⟨P,hne,?_⟩
  intro x hx
  by_cases he : p ∈ x.val ∨ p ∈ (f x).val
  · exact ⟨f x,hc.cycle x _ (Perm.SameCycle.refl _ _).apply_right hx,
      ⟨fun _ => rfl,he,.inl rfl⟩,by simpa using he⟩
  push Not at he
  have hp := hh x hx he.1 he.2
  obtain ⟨_,_,ht⟩ := candidateExists hn hl hk hlen (hm x) he.1 he.2
  obtain ⟨i,z,hz⟩ := lastExists ht
  have hsel := hz.ready hn hl hs (by simp; omega) (hm x) (hm (f x)) hp
  have hj := earlierIdle hn hl hs (by simp; omega) hz (hm x) (hm (f x)) hp (hm z)
  obtain ⟨_,y,_,hy,_,hmove,_⟩ := hz.1
  cases (hm x).unique hl hy
  have hmark := hsel.mark.2
  exact ⟨z,hc.pivot _ _ hsel hp hx,⟨fun h => (h.elim he.1 he.2).elim,.inr hmark,
    .inr ⟨i,hmove,hj⟩⟩,by simp [hmark]⟩

inductive Route (l : List V) (p : V) (f : Perm (Layer V k)) (root : Layer V k) :
    Layer V k → ℕ → Prop
  | stop {a} : f.SameCycle a root → Route l p f root a 0
  | step {a x z b n} : f.SameCycle a x → Selected l p x z → f.SameCycle z b →
      p ∉ b.val → p ∉ (f b).val → Route l p f root b n → Route l p f root a (n+1)

omit [Fintype V] in
theorem Route.prepend {a x root : Layer V k} {n : ℕ} (hx : f.SameCycle a x)
    (hr : Route l p f root x n) : Route l p f root a n := by
  cases hr with
  | stop h => exact .stop (hx.trans h)
  | step h hs hb h₁ h₂ ht => exact .step (hx.trans h) hs hb h₁ h₂ ht

theorem ofClosed (hn : (p :: l).Nodup) (hl : ∀ a, a ∈ p :: l)
    (hlen : 2*k < (p :: l).length) (hm : ∀ x, Matched (p :: l) x (f x))
    (hne : Nonempty (Layer V k))
    (hc : ∀ P, Closed f p (p :: l) P → (∃ x, P x) →
      Reads (p :: l) P (target (p :: l).length k)) : Descent (p :: l) p f := by
  classical
  obtain ⟨root,_,he⟩ := hc (fun _ => True) ⟨by simp,by simp⟩ ⟨hne.some,trivial⟩
  let R := Route (p :: l) p f root
  have hex (a : Layer V k) : ∃ n, R a n := by
    by_contra ha
    let P := fun x => ¬ ∃ n, R x n
    have hp : Closed f p (p :: l) P := by
      constructor
      · rintro x y h hx ⟨n,hn⟩
        exact hx ⟨n,Route.prepend h hn⟩
      · rintro x z h _ hx ⟨n,ht⟩
        obtain ⟨b,hb,h₁,h₂⟩ := gapOrbit hn hl hlen hm z
        exact hx ⟨n+1,.step (.refl _ _) h hb h₁ h₂ (Route.prepend hb.symm ht)⟩
    obtain ⟨x,hx,he'⟩ := hc P hp ⟨a,ha⟩
    cases bits_unique hl (he'.trans he.symm)
    exact hx ⟨0,.stop (.refl _ _)⟩
  refine ⟨root,fun x => Nat.find (hex x),?_⟩
  intro a _ _
  have ht (n : ℕ) (hr : R a n) (he : n = Nat.find (hex a)) :
      f.SameCycle a root ∨ ∃ x z b, f.SameCycle a x ∧ Selected (p :: l) p x z ∧
        f.SameCycle z b ∧ p ∉ b.val ∧ p ∉ (f b).val ∧ Nat.find (hex b) < Nat.find (hex a) := by
    cases hr with
    | stop h => exact .inl h
    | step h hs hb h₁ h₂ hr =>
      exact .inr ⟨_,_,_,h,hs,hb,h₁,h₂,he ▸ Nat.lt_succ_of_le (Nat.find_min' (hex _) hr)⟩
  exact ht _ (Nat.find_spec (hex a)) rfl

theorem rankedTwo (k : ℕ) (hk : 1 ≤ k) : Ranked (2*k+2) k := by
  intro p l he f hm
  have hn := List.nodup_finRange (2*k+2)
  have hl : ∀ a, a ∈ List.finRange (2*k+2) := by simp
  have hs := List.pairwise_lt_finRange (2*k+2)
  have hlen : (List.finRange (2*k+2)).length = 2*k+2 := by simp
  rw [he] at hn hl hs hlen
  have hne : Nonempty (Vertex (2*k+2) k) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) (vertexLower hk (by omega)))
  apply ofClosed hn hl (by omega) hm hne
  intro P hc hP
  cases l with
  | nil => simp at hlen
  | cons q l =>
    obtain ⟨x,hx,h₁,h₂,h₃⟩ := hc.pause hP hn hl hs hk (by simp at hlen; omega) hm
    exact hc.flat hn hl hs hm hx h₁ h₂ (consecutive (r := 1) hn hl hlen (hm x) (hm (f x)) h₁ h₂ h₃)

theorem gapTwo (k : ℕ) (hk : 1 ≤ k) : (kneser (2*k+2) k).IsHamiltonian :=
  ofConnectors _ _ hk (by omega) ((rankedTwo k hk).hasConnectors hk (by omega))

end KneserProof.Pivot

/-!
The recursive paths in equation (8) of Mütze, Nummenpalo and Walczak,
Sparse Kneser graphs are Hamiltonian, arXiv:1711.01636.
-/

namespace KneserProof.Odd

abbrev Word := List Bool

def bar (x : Word) := x.map Bool.not
def mirror (x : Word) := (bar x).reverse

theorem bar_append (x y : Word) : bar (x ++ y) = bar x ++ bar y := List.map_append

theorem bar_bar (x : Word) : bar (bar x) = x := by
  simp [bar,List.map_map,Function.comp_def]

theorem mirror_bar (x : Word) : mirror (bar x) = bar (mirror x) := by
  simp [mirror,bar,List.map_reverse]

def Flip (x y : Word) :=
  ∃ u v : Word, ∃ b : Bool, x = u ++ b :: v ∧ y = u ++ (!b) :: v

theorem Flip.pad {x y : Word} (h : Flip x y) (a b : Word) :
    Flip (a ++ x ++ b) (a ++ y ++ b) := by
  obtain ⟨u,v,t,rfl,rfl⟩ := h
  exact ⟨a ++ u,v ++ b,t,by simp,by simp⟩

theorem Flip.reflect {x y : Word} (h : Flip x y) : Flip (mirror x) (mirror y) := by
  obtain ⟨u,v,t,rfl,rfl⟩ := h
  exact ⟨mirror v,mirror u,!t,by simp [mirror,bar],by simp [mirror,bar]⟩

inductive Path : Word → List Word → Word → Prop
  | one (x) : Path x [x] x
  | join {x y z t u v} : Path x u y → Flip y z → Path z v t → Path x (u ++ v) t

theorem Path.map {x y : Word} {w : List Word} (h : Path x w y) (f : Word → Word)
    (hf : ∀ a b, Flip a b → Flip (f a) (f b)) : Path (f x) (w.map f) (f y) := by
  induction h with
  | one a => exact .one _
  | join _ h _ ih ig => rw [List.map_append]; exact .join ih (hf _ _ h) ig

inductive Tree
  | leaf
  | node (a b : Tree)

namespace Tree

def word : Tree → Word
  | leaf => []
  | node a b => true :: (mirror a.word ++ false :: b.word)

def inside (v x : Word) := true :: (mirror x ++ true :: v)
def outside (u x : Word) := false :: (bar u ++ true :: x)

def path : Tree → List Word
  | leaf => [[]]
  | node a b => (node a b).word ::
      (a.path.map (inside b.word) ++ b.path.map (outside (mirror a.word)))

theorem chain (t : Tree) : Path t.word t.path (bar t.word) := by
  induction t with
  | leaf => exact .one []
  | node a b ha hb =>
    have hi := ha.map (inside b.word) (fun _ _ h => h.reflect.pad [true] (true :: b.word))
    have ho := hb.map (outside (mirror a.word)) (fun _ _ h => by
      simpa [outside] using h.pad (false :: (bar (mirror a.word) ++ [true])) [])
    have h₁ : Flip (node a b).word (inside b.word a.word) :=
      ⟨true :: mirror a.word,b.word,false,rfl,rfl⟩
    have h₂ : Flip (inside b.word (bar a.word)) (outside (mirror a.word) b.word) := by
      rw [inside,mirror_bar]
      exact ⟨[],bar (mirror a.word) ++ true :: b.word,true,rfl,rfl⟩
    have he : outside (mirror a.word) (bar b.word) = bar (node a b).word := by
      simp [outside,word,bar]
    rw [← he]
    exact Path.join (.one _) h₁ (hi.join h₂ ho)

theorem size (t : Tree) : t.path.length = t.word.length + 1 := by
  induction t with
  | leaf => rfl
  | node a b ha hb =>
    simp [path,word,mirror,bar,ha,hb]
    omega

def balance (x : Word) : ℤ := (x.count true : ℤ) - x.count false

theorem bal_append (x y : Word) : balance (x ++ y) = balance x + balance y := by
  simp [balance]
  omega

theorem bal_bar (x : Word) : balance (bar x) = -balance x := by
  induction x with
  | nil => simp [balance,bar]
  | cons b x ih =>
    cases b <;> simp [balance,bar] at * <;> omega

theorem bal_mirror (x : Word) : balance (mirror x) = -balance x := by
  rw [← bal_bar]
  simp [balance,mirror]

theorem bal_cons (a : Bool) (x : Word) :
    balance (a :: x) = balance x + (if a then 1 else -1) := by
  cases a <;> simp [balance] <;> omega

theorem balanced (t : Tree) : balance t.word = 0 := by
  induction t with
  | leaf => rfl
  | node a b ha hb => simp [word,bal_cons,bal_append,bal_mirror,ha,hb]

theorem layers (t : Tree) (x : Word) (hx : x ∈ t.path) :
    x.length = t.word.length ∧ (balance x = 0 ∨ balance x = 2) := by
  induction t generalizing x with
  | leaf =>
    simp [path] at hx
    subst x
    exact ⟨rfl,.inl rfl⟩
  | node a b ha hb =>
    simp only [path,List.mem_cons,List.mem_append,List.mem_map] at hx
    rcases hx with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · exact ⟨rfl,.inl (balanced _)⟩
    · obtain ⟨hl,hb'⟩ := ha u hu
      constructor
      · simp [inside,word,mirror,bar,hl]
      · simp [inside,bal_cons,bal_append,bal_mirror,balanced]
        omega
    · obtain ⟨hl,hb'⟩ := hb u hu
      constructor
      · simp [outside,word,mirror,bar,hl]
      · simp only [outside,bal_cons,bal_append,bal_bar,bal_mirror,balanced,if_true,
          Bool.false_eq_true,if_false]
        omega

end Tree
end KneserProof.Odd

namespace KneserProof.Odd
namespace Tree
variable {x y z w : Word} {a b c d : Tree}

def Dyck (x : Word) := balance x = 0 ∧ ∀ u v, x = u ++ v → 0 ≤ balance u

theorem mirror_twice (x : Word) : mirror (mirror x) = x := by
  simp [mirror,bar,List.map_reverse,List.map_map,Function.comp_def]

theorem mirror_append (x y : Word) : mirror (x ++ y) = mirror y ++ mirror x := by
  simp [mirror,bar]

theorem Dyck.reflect (h : Dyck x) : Dyck (mirror x) := by
  refine ⟨by rw [bal_mirror,h.1]; rfl,?_⟩
  intro u v he
  have hh := congrArg mirror he
  rw [mirror_twice,mirror_append] at hh
  have ht := h.2 _ _ hh
  have hb := h.1
  rw [hh,bal_append,bal_mirror u] at hb
  omega

theorem Dyck.wrap (h : Dyck x) (g : Dyck y) : Dyck (true :: (x ++ false :: y)) := by
  refine ⟨by simp [bal_cons,bal_append,h.1,g.1],?_⟩
  intro u v he
  rcases List.cons_eq_append_iff.mp he with ⟨rfl,_⟩ | ⟨u,rfl,hu⟩
  · decide
  rw [bal_cons,if_pos rfl]
  rcases List.append_eq_append_iff.mp hu with ⟨s,rfl,hs⟩ | ⟨s,hs,_⟩
  · rw [bal_append,h.1]
    rcases List.cons_eq_append_iff.mp hs with ⟨rfl,_⟩ | ⟨r,rfl,hr⟩
    · have h₀ : balance [] = 0 := rfl
      omega
    have := g.2 _ _ hr
    simp [bal_cons]
    omega
  · have := h.2 _ _ hs
    omega

theorem dyck (a : Tree) : Dyck a.word := by
  induction a with
  | leaf =>
    refine ⟨rfl,?_⟩
    intro u v he
    simp [word] at he
    rw [he.1]
    decide
  | node _ _ ha hb => exact ha.reflect.wrap hb

theorem Dyck.noDown (h : Dyck x) (g : Dyck y) (he : x = y ++ false :: z) : False := by
  have ht := h.2 (y ++ [false]) z (by simpa using he)
  rw [bal_append,g.1] at ht
  exact (by decide : ¬ (0 : ℤ) ≤ 0 + balance [false]) ht

theorem delimiter (h : Dyck x) (g : Dyck y) (he : x ++ false :: z = y ++ false :: w) :
    x = y ∧ z = w := by
  rcases List.append_eq_append_iff.mp he with ⟨s,hs,ht⟩ | ⟨s,hs,ht⟩
  · rcases List.cons_eq_append_iff.mp ht with ⟨rfl,ht⟩ | ⟨t,rfl,_⟩
    · simp at hs ht
      exact ⟨hs.symm,ht⟩
    · exact (g.noDown h hs).elim
  · rcases List.cons_eq_append_iff.mp ht with ⟨rfl,ht⟩ | ⟨t,rfl,_⟩
    · simp at hs ht
      exact ⟨hs,ht.symm⟩
    · exact (h.noDown g hs).elim

theorem word_injective : Function.Injective word := by
  intro a
  induction a with
  | leaf => intro b he; cases b <;> simp [word] at *
  | node a b ha hb =>
    intro c he
    cases c with
    | leaf => simp [word] at he
    | node c d =>
      have hh := delimiter (dyck a).reflect (dyck c).reflect (List.cons.inj he).2
      have ht := congrArg mirror hh.1
      rw [mirror_twice,mirror_twice] at ht
      rw [ha ht,hb hh.2]

theorem inside_mirror (x v : Word) :
    mirror (inside v x) = mirror v ++ false :: (x ++ [false]) := by
  have h : inside v x = [true] ++ mirror x ++ [true] ++ v := by simp [inside]
  rw [h,mirror_append,mirror_append,mirror_append,mirror_twice]
  simp [show mirror [true] = [false] from rfl]

theorem inside_ne (a b c : Tree) (x : Word) : (node a b).word ≠ inside c.word x := by
  intro he
  have hh := congrArg mirror he
  rw [inside_mirror] at hh
  exact (dyck (node a b)).reflect.noDown (dyck c).reflect hh

theorem inside_eq (he : inside b.word x = inside d.word y) : b = d ∧ x = y := by
  have hh := congrArg mirror he
  rw [inside_mirror,inside_mirror] at hh
  obtain ⟨ht,hu⟩ := delimiter (dyck b).reflect (dyck d).reflect hh
  have hv := congrArg mirror ht
  rw [mirror_twice,mirror_twice] at hv
  exact ⟨word_injective hv,List.append_cancel_right hu⟩

theorem outside_eq (he : outside (mirror a.word) x = outside (mirror c.word) y) :
    a = c ∧ x = y := by
  have hh := congrArg bar (List.cons.inj he).2
  rw [bar_append,bar_append,bar_bar,bar_bar] at hh
  obtain ⟨ht,hu⟩ := delimiter (z := bar x) (w := bar y) (dyck a).reflect (dyck c).reflect hh
  have hv := congrArg mirror ht
  rw [mirror_twice,mirror_twice] at hv
  have hw := congrArg bar hu
  rw [bar_bar,bar_bar] at hw
  exact ⟨word_injective hv,hw⟩

theorem node_ne_nil (a b : Tree) (hx : x ∈ (node a b).path) : x ≠ [] := by
  simp only [path,List.mem_cons,List.mem_append,List.mem_map] at hx
  rcases hx with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;> simp [inside,outside,word]

theorem unique {t : Tree} (hx : x ∈ a.path) (hy : x ∈ t.path) : a = t := by
  induction a generalizing t x with
  | leaf =>
    simp [path] at hx
    subst x
    cases t with
    | leaf => rfl
    | node c d => exact (node_ne_nil c d hy rfl).elim
  | node a b ha hb =>
    cases t with
    | leaf =>
      simp [path] at hy
      exact (node_ne_nil a b hx hy).elim
    | node c d =>
      simp only [path,List.mem_cons,List.mem_append,List.mem_map] at hx hy
      rcases hx with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;>
        rcases hy with he | ⟨v,hv,he⟩ | ⟨v,hv,he⟩
      · exact word_injective he
      · exact (inside_ne a b d v he.symm).elim
      · simp [outside,word] at he
      · exact (inside_ne c d b u he.symm).elim
      · obtain ⟨rfl,rfl⟩ := inside_eq he
        rw [ha hu hv]
      · simp [outside,inside] at he
      · simp [outside,word] at he
      · simp [outside,inside] at he
      · obtain ⟨rfl,rfl⟩ := outside_eq he
        rw [hb hu hv]

theorem map_distinct {s : List Word} (h : s.Nodup) (f : Word → Word)
    (hf : Function.Injective f) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih hs⟩
    intro he
    obtain ⟨y,hy,he⟩ := List.mem_map.mp he
    exact hx (hf he ▸ hy)

theorem distinct (a : Tree) : a.path.Nodup := by
  induction a with
  | leaf => simp [path]
  | node a b ha hb =>
    rw [path,List.nodup_cons,List.nodup_append]
    refine ⟨?_,map_distinct ha _ (fun _ _ he => (inside_eq he).2),
      map_distinct hb _ (fun _ _ he => (outside_eq he).2),?_⟩
    · simp only [List.mem_append,List.mem_map]
      rintro (⟨u,_,hu⟩ | ⟨v,_,hv⟩)
      · exact inside_ne a b b u hu.symm
      · simp [outside,word] at hv
    · intro u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      simp [inside,outside]

end Tree
end KneserProof.Odd

namespace KneserProof.Odd.Tree

theorem shorterWords {motive : Word → Prop} (w : Word)
    (h : ∀ x, (∀ y : Word, y.length < x.length → motive y) → motive x) : motive w :=
  (measure (List.length (α := Bool))).wf.induction w h

theorem cut (x : Word) (h : balance x ≤ 0) :
    Dyck x ∨ ∃ u v : Word, Dyck u ∧ x = u ++ false :: v := by
  induction x using shorterWords with
  | h x ih =>
    have hd : Dyck [] := dyck leaf
    match x with
    | [] => exact .inl hd
    | false :: l => exact .inr ⟨[],l,hd,rfl⟩
    | true :: l =>
      simp [bal_cons] at h
      obtain ⟨u,v,hu,he⟩ := (ih l (by simp) (by omega)).resolve_left
        (fun ht => by have := ht.1; omega)
      subst l
      rw [bal_append,bal_cons,hu.1] at h
      simp at h
      rcases ih v (by simp; omega) (by omega) with hv | ⟨a,b,ha,hb⟩
      · exact .inl (hu.wrap hv)
      · exact .inr ⟨_,b,hu.wrap ha,by simp [hb]⟩

theorem encode (x : Word) (hx : Dyck x) : ∃ a, word a = x := by
  induction x using shorterWords with
  | h x ih =>
    cases x with
    | nil => exact ⟨leaf,rfl⟩
    | cons b l =>
      cases b with
      | false => exact (hx.noDown (dyck leaf) (z := l) rfl).elim
      | true =>
        have ht := hx.1
        simp [bal_cons] at ht
        obtain ⟨u,v,hu,he⟩ := (cut l (by omega)).resolve_left
          (fun h => by have := h.1; omega)
        subst l
        have hv : Dyck v := by
          simp [bal_append,bal_cons,hu.1] at ht
          rcases cut v (by omega) with h | ⟨a,b,ha,hb⟩
          · exact h
          · exact (hx.noDown (hu.wrap ha) (z := b) (by simp [hb])).elim
        obtain ⟨a,ha⟩ := ih (mirror u) (by simp only [mirror,bar,List.length_reverse,List.length_map,List.length_cons,List.length_append]; omega) hu.reflect
        obtain ⟨b,hb⟩ := ih v (by simp; omega) hv
        exact ⟨node a b,by simp [word,ha,hb,mirror_twice]⟩

theorem cover (x : Word) (hx : balance x = 0 ∨ balance x = 2) : ∃ a, x ∈ path a := by
  induction x using shorterWords with
  | h x ih =>
    by_cases hd : Dyck x
    · obtain ⟨a,rfl⟩ := encode x hd
      exact ⟨a,by cases a <;> simp [path,word]⟩
    cases x with
    | nil => exact (hd (dyck leaf)).elim
    | cons t l =>
      cases t with
      | false =>
        simp [bal_cons] at hx
        obtain ⟨u,v,hu,he⟩ := (cut (bar l) (by rw [bal_bar]; omega)).resolve_left
          (fun h => by have := h.1; rw [bal_bar] at this; omega)
        have hl : l = bar u ++ true :: bar v := by
          simpa [bar, List.map_map,Function.comp_def] using congrArg bar he
        subst l
        obtain ⟨a,ha⟩ := encode (mirror u) hu.reflect
        simp [bal_append,bal_cons,bal_bar,hu.1] at hx
        obtain ⟨b,hb⟩ := ih (bar v) (by simp [bar]; omega) (by rw [bal_bar]; omega)
        refine ⟨node a b,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨bar v,hb,?_⟩))⟩
        simp [outside,ha,mirror_twice]
      | true =>
        obtain ⟨u,v,hu,he⟩ := (cut (mirror (true :: l)) (by rw [bal_mirror]; omega)).resolve_left
          (fun h => hd (by simpa [mirror_twice] using h.reflect))
        have hh : true :: l = mirror v ++ true :: mirror u := by
          have hh := congrArg mirror he
          rw [mirror_twice,mirror_append] at hh
          simpa [mirror,bar] using hh
        rcases List.cons_eq_append_iff.mp hh with ⟨hv,hl⟩ | ⟨y,hy,hyy⟩
        · have h₁ : mirror u = l := (List.cons.inj hl).2
          rw [← h₁,bal_cons,bal_mirror,hu.1] at hx
          simp at hx
        subst l
        obtain ⟨b,hb⟩ := encode (mirror u) hu.reflect
        simp [bal_cons,bal_append,bal_mirror,hu.1] at hx
        obtain ⟨a,ha⟩ := ih (mirror y) (by simp only [mirror,bar,List.length_reverse,List.length_map,List.length_cons,List.length_append]; omega) (by rw [bal_mirror]; omega)
        refine ⟨node a b,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨mirror y,ha,?_⟩))⟩
        simp [inside,hb,mirror_twice]

theorem partition (x : Word) (hx : balance x = 0 ∨ balance x = 2) :
    ∃! a, x ∈ path a := by
  obtain ⟨a,ha⟩ := cover x hx
  exact ⟨a,ha,fun _ hb => unique hb ha⟩

end KneserProof.Odd.Tree

namespace KneserProof.Odd
open KneserProof.Odd.Tree

def project (x : Word) := if balance x = 0 then x ++ [false] else bar x ++ [true]

def unproject (x : Word) := if x.getLast? = some true then bar x.dropLast else x.dropLast

def LayerWord (x : Word) := balance x = 0 ∨ balance x = 2

theorem leftInverse (x : Word) : unproject (project x) = x := by
  unfold project
  split <;> simp [unproject,bar_bar]

theorem injective : Function.Injective project :=
  Function.LeftInverse.injective leftInverse

theorem rightInverse (x : Word) (hx : balance x = -1) :
    project (unproject x) = x ∧ LayerWord (unproject x) := by
  cases x using List.reverseRecOn with
  | nil => exact (by decide : ¬ balance [] = -1) hx |>.elim
  | append_singleton x a =>
    cases a
    · rw [bal_append,show balance [false] = -1 from rfl] at hx
      have he : balance x = 0 := by omega
      simp [unproject,project,he,LayerWord]
    · rw [bal_append,show balance [true] = 1 from rfl] at hx
      have he : balance (bar x) = 2 := by rw [bal_bar]; omega
      simp [unproject,project,he,LayerWord,bar_bar]

theorem projected {x : Word} (hx : LayerWord x) :
    (project x).length = x.length + 1 ∧ balance (project x) = -1 := by
  rcases hx with hx | hx
  · simp [project,hx,bal_append,show balance [false] = -1 from rfl]
  · rw [project,if_neg (by omega),bal_append,bal_bar,hx]
    constructor
    · simp [bar]
    · decide

def Apart (x y : Word) := List.Forall₂ (fun a b => a = false ∨ b = false) x y

theorem Apart.append {x y z w : Word} (h : Apart x y) (g : Apart z w) :
    Apart (x ++ z) (y ++ w) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem Apart.symm {x y : Word} (h : Apart x y) : Apart y x := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.symm ih

theorem opposite (x : Word) : Apart x (bar x) := by
  induction x with
  | nil => exact .nil
  | cons x l ih => exact .cons (by cases x <;> simp) ih

theorem edge (u v : Word) (hx : LayerWord (u ++ false :: v))
    (hy : LayerWord (u ++ true :: v)) :
    Apart (project (u ++ false :: v)) (project (u ++ true :: v)) := by
  unfold LayerWord at hx hy
  simp only [bal_append,bal_cons,Bool.false_eq_true,if_false,if_true] at hx hy
  have h₁ : balance (u ++ false :: v) = 0 := by simp [bal_cons,bal_append]; omega
  have h₂ : balance (u ++ true :: v) ≠ 0 := by simp [bal_cons,bal_append]; omega
  rw [project,project,if_pos h₁,if_neg h₂,bar_append]
  exact ((opposite u).append (show Apart (false :: v) (bar (true :: v)) from
    .cons (.inl rfl) (opposite v))).append (.cons (.inl rfl) .nil)

theorem flip_edge {x y : Word} (hf : Flip x y) (hx : LayerWord x) (hy : LayerWord y) :
    Apart (project x) (project y) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := hf
  cases b
  · exact edge u v hx hy
  · exact (edge u v hy hx).symm

theorem closing_edge (t : Tree) : Apart (project (word t)) (project (bar (word t))) := by
  simp only [project,bal_bar,balanced,show -(0 : ℤ) = 0 from rfl,if_true]
  exact (opposite _).append (.cons (.inl rfl) .nil)

theorem oddPartition (x : Word) (hx : balance x = -1) :
    ∃! a, x ∈ (path a).map project := by
  obtain ⟨he,hb⟩ := rightInverse x hx
  obtain ⟨a,ha,hu⟩ := partition _ hb
  refine ⟨a,List.mem_map.mpr ⟨_,ha,he⟩,?_⟩
  intro b h
  obtain ⟨y,hy,he'⟩ := List.mem_map.mp h
  exact hu b (injective (he'.trans he.symm) ▸ hy)

end KneserProof.Odd

/-
An open path carries labels for the original path edges that survived earlier joins.
Each label gives a tree, a position and the two words at that position. Reversing
the path preserves the labels. Cutting a loop consumes just the chosen label.
-/

namespace KneserProof.Odd
open KneserProof.Odd.Tree

def Road (x y : Word) := Apart (project x) (project y)
abbrev Marks := Tree → ℕ → Word → Word → Prop

def both (p q : Marks) : Marks := fun a i x y => p a i x y ∨ q a i x y

inductive Run : Word → Word → List Word → Marks → Prop
  | one (x) : Run x x [x] (fun _ _ _ _ => False)
  | link {a b c d l m p q r} :
      Run a b l p → Run c d m q → Road b c →
      (∀ t i x y, r t i x y → (x = b ∧ y = c) ∨ (x = c ∧ y = b)) →
      (∀ t i x y u v, r t i x y → r u v b c → t = u ∧ i = v) →
      (∀ t i x y u v, r t i x y → r u v c b → t = u ∧ i = v) →
      Run a d (l ++ m) (both (both p q) r)

variable {a b c d x y : Word} {l m : List Word} {p q : Marks}

theorem Run.join (h : Run a b l p) (g : Run c d m q) (e : Road b c) :
    Run a d (l ++ m) (both p q) := by
  have r := h.link (r := fun _ _ _ _ => False) g e (by simp) (by simp) (by simp)
  rw [show both (both p q) (fun _ _ _ _ => False) = both p q by funext t i x y; simp [both]] at r
  exact r

theorem Run.rev (h : Run a b l p) : ∃ q, Run b a l.reverse q ∧
    ∀ t i x y, p t i x y → q t i x y := by
  induction h with
  | one => exact ⟨_,.one _,by simp⟩
  | @link a b c d l m p q r _ _ e f g k ih ig =>
    obtain ⟨s,hs,us⟩ := ih
    obtain ⟨v,hv,uv⟩ := ig
    rw [List.reverse_append]
    exact ⟨_,hv.link hs (Apart.symm e) (fun t i x y h => (f t i x y h).symm) k g,
      fun t i x y h => h.imp_left (fun h => h.symm.imp (uv t i x y) (us t i x y))⟩

def Keep (p q : Marks) (t : Tree) (i : ℕ) :=
  ∀ u j x y, p u j x y → (u = t → j ≠ i) → q u j x y

theorem Run.splitAtMark {t : Tree} {i : ℕ} (h : Run a b l p) (e : p t i x y) :
    ∃ u v s w f g, l = s ++ w ∧ Run a u s f ∧ Run v b w g ∧
      ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ Keep p (both f g) t i := by
  induction h with
  | one => contradiction
  | @link a b c d l m p q r h k z hr h₁ h₂ ih ik =>
    rcases e with (e | e) | e
    · obtain ⟨u,v,s,w,f,g,he,hs,hw,hxy,hk⟩ := ih e
      refine ⟨u,v,s,w ++ m,f,_,by rw [he,List.append_assoc],hs,
        hw.link k z hr h₁ h₂,hxy,?_⟩
      rintro t j x y ((h | h) | h) ne
      · exact (hk _ _ _ _ h ne).imp_right (fun a => .inl (.inl a))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr h)
    · obtain ⟨u,v,s,w,f,g,he,hs,hw,hxy,hk⟩ := ik e
      refine ⟨u,v,l ++ s,w,_,g,by rw [he,List.append_assoc],
        h.link hs z hr h₁ h₂,hw,hxy,?_⟩
      rintro t j x y ((h | h) | h) ne
      · exact .inl (.inl (.inl h))
      · exact (hk _ _ _ _ h ne).imp_left (fun a => .inl (.inr a))
      · exact .inl (.inr h)
    · refine ⟨b,c,l,m,p,q,rfl,h,k,hr _ _ _ _ e,?_⟩
      rintro u j x' y' (h | hm) ne
      · exact h
      rcases hr _ _ _ _ e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨hu,hj⟩ := h₁ _ _ _ _ _ _ hm e
        exact (ne hu hj).elim
      · obtain ⟨hu,hj⟩ := h₂ _ _ _ _ _ _ hm e
        exact (ne hu hj).elim

def Loop (l : List Word) (p : Marks) := ∃ a b, Run a b l p ∧ Road b a

theorem Loop.cut {t : Tree} {i : ℕ} (h : Loop l p) (e : p t i x y) :
    ∃ m q, m.Perm l ∧ Run x y m q ∧ Keep p q t i := by
  obtain ⟨a,b,h,z⟩ := h
  obtain ⟨u,v,s,w,f,g,rfl,hs,hw,hxy,hk⟩ := h.splitAtMark e
  have j := hw.join hs z
  rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨q,hq,hk'⟩ := j.rev
    exact ⟨_,_,(List.reverse_perm _).trans List.perm_append_comm,hq,
      fun t i a b h ne => hk' _ _ _ _ (hk _ _ _ _ h ne).symm⟩
  · exact ⟨_,_,List.perm_append_comm,j,fun t i a b h ne => (hk _ _ _ _ h ne).symm⟩

def Spot (l : List Word) (i : ℕ) (x y : Word) := l[i]? = some x ∧ l[i+1]? = some y

theorem Path.mark (h : Path a l b) (hl : ∀ x ∈ l, LayerWord x) (t : Tree) (n : ℕ) :
    ∃ p, Run a b l p ∧ ∀ i x y, Spot l i x y → p t (n+i) x y := by
  induction h generalizing n with
  | one =>
    refine ⟨_,.one _,?_⟩
    intro i x y z
    have := List.getElem?_eq_some_iff.mp z.2
    simp at this
  | @join a b c d l m h e g ih ig =>
    obtain ⟨p,hp,up⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx)) n
    obtain ⟨q,hq,uq⟩ := ig (fun x hx => hl x (List.mem_append_right _ hx)) (n+l.length)
    have ends {a b : Word} {l : List Word} (h : Path a l b) :
        (∃ u, l = a :: u) ∧ (∃ v, l = v ++ [b]) := by
      induction h with
      | one => exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
      | join _ _ _ ih ig =>
        obtain ⟨u,rfl⟩ := ih.1
        obtain ⟨v,rfl⟩ := ig.2
        exact ⟨⟨_,rfl⟩,⟨_,List.append_assoc _ _ _ |>.symm⟩⟩
    obtain ⟨s,hs⟩ := (ends h).2
    obtain ⟨w,hw⟩ := (ends g).1
    have z := flip_edge e (hl b (by simp [hs])) (hl c (by simp [hw]))
    let r : Marks := fun u j x y => u = t ∧ j = n+s.length ∧ x = b ∧ y = c
    refine ⟨_,hp.link (r := r) hq z (fun _ _ _ _ h => .inl h.2.2)
      (by simp [r]; grind) (by simp [r]; grind),?_⟩
    rintro i x y ⟨hx,hy⟩
    by_cases hi : i+1 < l.length
    · rw [List.getElem?_append_left (by omega : i < l.length)] at hx
      rw [List.getElem?_append_left hi] at hy
      exact .inl (.inl (up i x y ⟨hx,hy⟩))
    by_cases hj : l.length ≤ i
    · rw [List.getElem?_append_right hj] at hx
      rw [List.getElem?_append_right (by omega : l.length ≤ i+1),
        show i+1-l.length = i-l.length+1 by omega] at hy
      rw [show n+i = n+l.length+(i-l.length) by omega]
      exact .inl (.inr (uq _ x y ⟨hx,hy⟩))
    subst l m
    simp at hi hj
    have he : i = s.length := by omega
    subst i
    simp [List.append_assoc] at hx hy
    exact .inr ⟨rfl,rfl,hx.symm,hy.symm⟩

end KneserProof.Odd

/-
A family is built if it can be spliced into one cycle inside every larger tree
context. The context shifts path positions. The free marks specify which edges a
later splice can still use. This lets us lift a construction to either subtree.
-/

namespace KneserProof.Odd
open KneserProof.Odd.Tree

abbrev Family := Tree → Prop
abbrev Free := Tree → ℕ → Prop

structure Context where
  tree : Tree → Tree
  inj : Function.Injective tree
  wrap : Word → Word
  flip : ∀ {x y}, Flip x y → Flip (wrap x) (wrap y)
  shift : ℕ
  spot : ∀ {t i x y}, Spot t.path i x y →
    Spot (tree t).path (shift+i) (wrap x) (wrap y)

def idCtx : Context := ⟨id,Function.injective_id,id,id,0,by simp⟩

def Context.comp (c d : Context) : Context where
  tree := c.tree ∘ d.tree
  inj := c.inj.comp d.inj
  wrap := c.wrap ∘ d.wrap
  flip := fun h => c.flip (d.flip h)
  shift := c.shift + d.shift
  spot := fun h => by rw [Nat.add_assoc]; exact c.spot (d.spot h)

theorem Spot.extend {l : List Word} {i : ℕ} {x y : Word} (h : Spot l i x y)
    (f : Word → Word) (s w : List Word) :
    Spot (s ++ (l.map f ++ w)) (s.length+i) (f x) (f y) := by
  obtain ⟨hx,hy⟩ := h
  have hi := List.getElem?_eq_some_iff.mp hy
  obtain ⟨hi,_⟩ := hi
  unfold Spot
  rw [List.getElem?_append_right (by omega : s.length ≤ s.length+i),List.getElem?_append_right (by omega : s.length ≤ s.length+i+1),
      Nat.add_sub_cancel_left,show s.length+i+1-s.length = i+1 by omega,
      List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp; omega)]
  simp [hx,hy]

def innerCtx (v : Tree) : Context where
  tree t := node t v
  inj := fun _ _ h => (node.inj h).1
  wrap := inside v.word
  flip := fun h => h.reflect.pad [true] (true :: v.word)
  shift := 1
  spot := fun {t _ _ _} h => h.extend _ [(node t v).word] _

def outerCtx (u : Tree) : Context where
  tree t := node u t
  inj := fun _ _ h => (node.inj h).2
  wrap := outside (mirror u.word)
  flip := fun h => by simpa [outside] using h.pad (false :: (bar (mirror u.word) ++ [true])) []
  shift := 1 + u.path.length
  spot := fun {t i x y} h => by
    have z := h.extend (outside (mirror u.word))
      ((node u t).word :: u.path.map (inside t.word)) []
    simpa [path,Nat.add_comm 1] using z

def Contains (c : Context) (P : Family) (x : Word) :=
  ∃ t, P t ∧ x ∈ (c.tree t).path

structure Bundle (c : Context) (P : Family) (R : Free) (l : List Word) (p : Marks) : Prop where
  distinct : l.Nodup
  mem : ∀ x, x ∈ l ↔ Contains c P x
  free : ∀ t i x y, P t → (∀ j, i = c.shift+j → R t j) → Spot (c.tree t).path i x y →
    p (c.tree t) i x y

def Built (P : Family) (R : Free) := ∀ c, ∃ l p, Loop l p ∧ Bundle c P R l p

def Strand (P : Family) (R : Free) (x y : Word) := ∀ c, ∃ l p,
  Run (c.wrap x) (c.wrap y) l p ∧ Bundle c P R l p

variable {P Q : Family} {R S : Free} {x y u v : Word} {t : Tree} {i : ℕ}

def allFree : Free := fun _ _ => True
def removeMark (R : Free) (t : Tree) (i : ℕ) : Free := fun a j => R a j ∧ (a = t → j ≠ i)

theorem single (t : Tree) : Built (· = t) allFree := by
  intro c
  obtain ⟨p,h,hp⟩ := (chain (c.tree t)).mark (fun _ h => (layers _ _ h).2) (c.tree t) 0
  refine ⟨_,_,⟨_,_,h,Apart.symm (closing_edge _)⟩,distinct _,?_,?_⟩
  · simp [Contains]
  · rintro _ i x y rfl _ he
    simpa only [Nat.zero_add] using hp _ _ _ he

theorem Built.cut (h : Built P R) (ht : P t) (hi : R t i) (he : Spot t.path i x y) :
    Strand P (removeMark R t i) x y := by
  intro c
  obtain ⟨l,p,hl,b⟩ := h c
  obtain ⟨m,q,hm,g,k⟩ := hl.cut (b.free _ _ _ _ ht (fun _ e => Nat.add_left_cancel e ▸ hi) (c.spot he))
  refine ⟨m,q,g,hm.nodup_iff.mpr b.distinct,fun x => hm.mem_iff.trans (b.mem x),?_⟩
  rintro a j u v ha hr hz
  exact k _ _ _ _ (b.free _ _ _ _ ha (fun j h => (hr j h).1) hz) (fun h e => (hr i e).2 (c.inj h) rfl)

theorem Built.change (h : Built P R) (he : ∀ a, Q a ↔ P a)
    (hr : ∀ a i, Q a → S a i → R a i) : Built Q S := by
  intro c
  obtain ⟨l,p,g,b⟩ := h c
  exact ⟨l,p,g,b.distinct,fun x => by simp only [b.mem,Contains,he],
    fun t i x y ht hi => b.free t i x y ((he t).mp ht) (fun j e => hr t j ht (hi j e))⟩

theorem Spot.localLayers {t : Tree} (h : Spot t.path i x y) : LayerWord x ∧ LayerWord y :=
  ⟨(layers t _ (List.mem_of_getElem? h.1)).2,(layers t _ (List.mem_of_getElem? h.2)).2⟩

theorem Run.ends {l p} (h : Run x y l p) : x ∈ l ∧ y ∈ l := by
  induction h with
  | one => simp
  | link _ _ _ _ _ _ ih ig => exact ⟨List.mem_append_left _ ih.1,List.mem_append_right _ ig.2⟩

theorem Bundle.layer {c l p} (b : Bundle c P R l p) (hx : x ∈ l) : LayerWord x := by
  obtain ⟨t,_,ht⟩ := (b.mem x).mp hx
  exact (layers _ _ ht).2

theorem Strand.rev (h : Strand P R x y) : Strand P R y x := by
  intro c
  obtain ⟨l,p,g,b⟩ := h c
  obtain ⟨q,hq,k⟩ := g.rev
  exact ⟨_,_,hq,(List.reverse_perm _).nodup_iff.mpr b.distinct,fun x => by simp [b.mem],
    fun t i a d ht hi he => k _ _ _ _ (b.free _ _ _ _ ht hi he)⟩

def unionF (P Q : Family) : Family := fun a => P a ∨ Q a
def together (P : Family) (R : Free) (Q : Family) (S : Free) : Free :=
  fun a i => (P a → R a i) ∧ (Q a → S a i)

theorem Strand.join (h : Strand P R x y) (g : Strand Q S u v)
    (ne : ∀ a, P a → Q a → False) (e : Flip y u) :
    Strand (unionF P Q) (together P R Q S) x v := by
  intro c
  obtain ⟨l,p,hl,b⟩ := h c
  obtain ⟨m,q,hm,d⟩ := g c
  refine ⟨_,_,hl.join hm (flip_edge (c.flip e) (b.layer hl.ends.2) (d.layer hm.ends.1)),
    List.nodup_append.mpr ⟨b.distinct,d.distinct,?_⟩,?_,?_⟩
  · intro z h₁ w h₂ he; subst w
    obtain ⟨a,ha,ha'⟩ := (b.mem z).mp h₁
    obtain ⟨t,ht,ht'⟩ := (d.mem z).mp h₂
    exact ne t (c.inj (unique ha' ht') ▸ ha) ht
  · intro z
    simp only [List.mem_append,b.mem,d.mem,Contains,unionF,or_and_right,exists_or]
  · rintro t i a w (ht | ht) hr he
    · exact .inl (b.free _ _ _ _ ht (fun j h => (hr j h).1 ht) he)
    · exact .inr (d.free _ _ _ _ ht (fun j h => (hr j h).2 ht) he)

theorem Strand.close (h : Strand P R x y) (e : Flip y x) : Built P R := by
  intro c
  obtain ⟨l,p,g,b⟩ := h c
  exact ⟨_,_,⟨_,_,g,flip_edge (c.flip e) (b.layer g.ends.2) (b.layer g.ends.1)⟩,b⟩

def imageF (d : Context) (P : Family) : Family := fun a => ∃ t, P t ∧ a = d.tree t

def liftFree (d : Context) (R : Free) : Free :=
  fun a i => ∀ t j, a = d.tree t → i = d.shift + j → R t j

theorem Built.lift (h : Built P R) (d : Context)
    :
    Built (imageF d P) (liftFree d R) := by
  intro c
  obtain ⟨l,p,hp,b⟩ := h (c.comp d)
  refine ⟨l,p,hp,b.distinct,?_,?_⟩
  · intro x
    rw [b.mem]
    constructor
    · rintro ⟨a,ha,hx⟩
      exact ⟨_,⟨a,ha,rfl⟩,hx⟩
    · rintro ⟨a,⟨t,ht,rfl⟩,hx⟩
      exact ⟨t,ht,hx⟩
  rintro _ i x y ⟨t,ht,rfl⟩ hi he
  exact b.free t i x y ht (fun j e => hi (d.shift+j) (by rw [e]; exact Nat.add_assoc _ _ _)
    t j rfl rfl) he

end KneserProof.Odd

/-
The four alternating switches of Mütze, Nummenpalo and Walczak.
Indices here count steps along the path from zero. A switch opens each loop
at its indicated step and joins the resulting paths in cyclic order.
-/

namespace KneserProof.Odd
open KneserProof.Odd.Tree

def A : ℕ → Tree
  | 0 => leaf
  | n+1 => node leaf (A n)
def B (n : ℕ) := node (A 1) (A n)
def C (v : Tree) := node (B 0) v
def D (n : ℕ) (v : Tree) := node (A (n+1)) (node leaf v)

theorem path_head (t : Tree) : ∃ l, t.path = t.word :: l := by
  cases t <;> exact ⟨_,rfl⟩

theorem headSpot (a b : Tree) :
    Spot (node a b).path 0 (node a b).word (inside b.word a.word) := by
  obtain ⟨l,hl⟩ := path_head a
  rw [path,hl]
  exact ⟨rfl,rfl⟩

theorem nextSpot (a b v : Tree) :
    Spot (node (node a b) v).path 1 (inside v.word (node a b).word)
      (inside v.word (inside b.word a.word)) := by
  exact (innerCtx v).spot (headSpot a b)

theorem Bspot (n : ℕ) : Spot (B n).path 3
    (true :: false :: true :: true :: (A n).word)
    (false :: false :: true :: true :: (A n).word) := by
  obtain ⟨l,h⟩ := path_head (A n)
  rw [B,path,h]
  exact ⟨rfl,rfl⟩

theorem aMirror (n : ℕ) : mirror (A (n+1)).word = mirror (A n).word ++ [true,false] := by
  rw [A,word,show true :: (mirror leaf.word ++ false :: (A n).word) =
    [true,false] ++ (A n).word from rfl,mirror_append]
  rfl

theorem flipBack {x y : Word} (h : Flip x y) : Flip y x := by
  obtain ⟨u,v,b,rfl,rfl⟩ := h
  exact ⟨u,v,!b,rfl,by simp⟩

def splice3 (P Q H : Family) (R S U : Free) (a b c : Tree) (i j k : ℕ) :=
  together (unionF P Q) (together P (removeMark R a i) Q (removeMark S b j))
    H (removeMark U c k)

variable {P Q H J : Family} {R S U W : Free}

theorem alpha (n : ℕ) (v : Tree) (p : Built P R) (q : Built Q S) (h : Built H U)
    (p₁ : P (node (B n) v)) (p₂ : R (node (B n) v) 4)
    (q₁ : Q (D n v)) (q₂ : S (D n v) 1)
    (h₁ : H (node (A (n+2)) v)) (h₂ : U (node (A (n+2)) v) 0)
    (d : ∀ a, P a → Q a → False) (e : ∀ a, P a ∨ Q a → H a → False) :
    Built (unionF (unionF P Q) H)
      (splice3 P Q H R S U (node (B n) v) (D n v) (node (A (n+2)) v) 4 1 0) := by
  have a := p.cut p₁ p₂ ((innerCtx v).spot (Bspot n))
  have b := q.cut q₁ q₂ (nextSpot leaf (A n) (node leaf v))
  have c := h.cut h₁ h₂ (headSpot (A (n+2)) v)
  refine ((a.join b.rev d ?_).join c e ?_).close ?_
  all_goals
    simp only [innerCtx,inside,word,aMirror,List.append_assoc]
    simp [mirror,bar]
  · exact ⟨true :: (mirror (A n).word ++ [false,false,true,true]),v.word,true,
      by simp [mirror,bar],by simp [mirror,bar]⟩
  · exact ⟨true :: (mirror (A n).word ++ [true,false,true]),false :: v.word,true,
      by simp [mirror,bar],by simp [mirror,bar]⟩
  · exact ⟨true :: mirror (A n).word,false :: true :: false :: true :: v.word,true,rfl,rfl⟩

theorem beta (v : Tree) (p : Built P R) (q : Built Q S) (h : Built H U)
    (p₁ : P (C v)) (p₂ : R (C v) 0)
    (q₁ : Q (node leaf (node (A 1) v))) (q₂ : S (node leaf (node (A 1) v)) 4)
    (h₁ : H (node leaf (node leaf (node leaf v)))) (h₂ : U (node leaf (node leaf (node leaf v))) 1)
    (d : ∀ a, P a → Q a → False) (e : ∀ a, P a ∨ Q a → H a → False) :
    Built (unionF (unionF P Q) H) (splice3 P Q H R S U (C v)
      (node leaf (node (A 1) v)) (node leaf (node leaf (node leaf v))) 0 4 1) := by
  have a := p.cut p₁ p₂ (headSpot _ _)
  have b := q.cut q₁ q₂ (show Spot _ 4 (false::true::true::false::false::true::v.word)
      (false::true::true::false::true::true::v.word) from ⟨rfl,rfl⟩)
  have c := h.cut h₁ h₂ (show Spot _ 1 (true::true::true::false::true::false::v.word)
      (false::true::true::false::true::false::v.word) from ⟨rfl,rfl⟩)
  refine ((a.join b d ?_).join c.rev e ?_).close ?_
  · exact ⟨[],true::true::false::false::true::v.word,true,rfl,rfl⟩
  · exact ⟨[false,true,true,false,true],v.word,true,rfl,rfl⟩
  · exact ⟨[true,true,true,false],false::v.word,true,rfl,rfl⟩

theorem gamma (p : Built P R) (p₁ : P (node (A 1) (B 0))) (p₂ : R (node (A 1) (B 0)) 1)
(q : Built Q S) (q₁ : Q (node (node (A 2) leaf) leaf)) (q₂ : S (node (node (A 2) leaf) leaf) 4)
(h : Built H U) (h₁ : H (node (B 1) leaf)) (h₂ : U (node (B 1) leaf) 0)
    (d : ∀ a, P a → Q a → False) (e : ∀ a, P a ∨ Q a → H a → False)
    : Built (unionF (unionF P Q) H) (splice3 P Q H R S U (node (A 1) (B 0)) (node (node (A 2) leaf) leaf) (node (B 1) leaf) 1 4 0) := by
  have a0 := p.cut p₁ p₂ (show Spot (node (A 1) (B 0)).path 1 [true,true,false,true,true,true,false,false] [true,false,false,true,true,true,false,false] from ⟨rfl,rfl⟩)
  have a1 := q.cut q₁ q₂ (show Spot (node (node (A 2) leaf) leaf).path 4 [true,false,false,true,true,false,false,true] [true,false,false,true,true,true,false,true] from ⟨rfl,rfl⟩)
  have a2 := h.cut h₁ h₂ (show Spot (node (B 1) leaf).path 0 [true,true,false,true,true,false,false,false] [true,true,false,true,true,false,false,true] from ⟨rfl,rfl⟩)
  refine ((a0.join a1.rev d ?_).join a2.rev e ?_).close ?_
  · exact ⟨[true,false,false,true,true,true,false],[],false,rfl,rfl⟩
  · exact ⟨[true],[false,true,true,false,false,true],false,rfl,rfl⟩
  · exact ⟨[true,true,false,true,true],[false,false],false,rfl,rfl⟩
theorem delta (p : Built P R) (p₁ : P (node (B 0) leaf)) (p₂ : R (node (B 0) leaf) 0)
(q : Built Q S) (q₁ : Q (node (A 2) leaf)) (q₂ : S (node (A 2) leaf) 2)
(h : Built H U) (h₁ : H (node leaf (B 0))) (h₂ : U (node leaf (B 0)) 5)
(j : Built J W) (j₁ : J (A 3)) (j₂ : W (A 3) 1)
    (d : ∀ a, P a → Q a → False) (e : ∀ a, P a ∨ Q a → H a → False)
    (f : ∀ a, (P a ∨ Q a) ∨ H a → J a → False)
    : Built (unionF (unionF (unionF P Q) H) J) (together (unionF (unionF P Q) H) (splice3 P Q H R S U (node (B 0) leaf) (node (A 2) leaf) (node leaf (B 0)) 0 2 5) J (removeMark W (A 3) 1)) := by
  have a0 := p.cut p₁ p₂ (show Spot (node (B 0) leaf).path 0 [true,true,true,false,false,false] [true,true,true,false,false,true] from ⟨rfl,rfl⟩)
  have a1 := q.cut q₁ q₂ (show Spot (node (A 2) leaf).path 2 [true,true,false,false,false,true] [true,true,false,false,true,true] from ⟨rfl,rfl⟩)
  have a2 := h.cut h₁ h₂ (show Spot (node leaf (B 0)).path 5 [false,true,true,false,true,true] [false,true,false,false,true,true] from ⟨rfl,rfl⟩)
  have a3 := j.cut j₁ j₂ (show Spot (A 3).path 1 [true,true,true,false,true,false] [false,true,true,false,true,false] from ⟨rfl,rfl⟩)
  refine (((a0.join a1 d ?_).join a2.rev e ?_).join a3.rev f ?_).close ?_
  · exact ⟨[true,true],[false,false,true],true,rfl,rfl⟩
  · exact ⟨[],[true,false,false,true,true],true,rfl,rfl⟩
  · exact ⟨[false,true,true,false,true],[],true,rfl,rfl⟩
  · exact ⟨[true,true,true,false],[false],true,rfl,rfl⟩
end KneserProof.Odd

/-
The two families in equation (13) of Mütze, Nummenpalo and Walczak.
The small cases include the exceptional construction of the second family at
size four. The reserved steps are exactly the ones used in later joins or a
superset of them.
-/

namespace KneserProof.Odd
open KneserProof.Odd.Tree

def wt : Tree → ℕ
  | leaf => 0
  | node a b => wt a + wt b + 1

theorem wtA (n : ℕ) : wt (A n) = n := by
  induction n <;> simp_all [A,wt]

theorem wtB (n : ℕ) : wt (B n) = n+2 := by simp [B,wt,wtA]; omega

theorem wtZero (a : Tree) : wt a = 0 ↔ a = leaf := by cases a <;> simp [wt]

theorem wtOne (a : Tree) : wt a = 1 ↔ a = A 1 := by
  cases a <;> simp [wt,A,wtZero]

theorem wtTwo (a : Tree) : wt a = 2 ↔ a = A 2 ∨ a = B 0 := by
  cases a with
  | leaf => simp [wt,A,B]
  | node a b =>
    change wt a + wt b + 1 = 2 ↔ node a b = node leaf (A 1) ∨ node a b = node (A 1) leaf
    simp only [node.injEq,← wtZero,← wtOne]
    omega

theorem wtThree (a : Tree) : wt a = 3 ↔
    a = A 3 ∨ a = node leaf (B 0) ∨ a = B 1 ∨ a = node (A 2) leaf ∨ a = C leaf := by
  cases a with
  | leaf => simp [wt,A,B,C]
  | node a b =>
    change wt a + wt b + 1 = 3 ↔ node a b = node leaf (A 2) ∨ node a b = node leaf (B 0) ∨
      node a b = node (A 1) (A 1) ∨ node a b = node (A 2) leaf ∨ node a b = node (B 0) leaf
    simp only [node.injEq,← wtZero,← wtOne]
    have := wtTwo a
    have := wtTwo b
    grind

def Full (k : ℕ) : Family := fun a => wt a = k
def leftWt : Tree → ℕ
  | leaf => 0
  | node a _ => wt a

def E (k : ℕ) : Family := fun a => wt a = k ∧
  (if k = 3 then a ≠ B 1 else leftWt a = 0)
def F (k : ℕ) : Family := fun a => wt a = k ∧ ¬ E k a
def emptyR : Free := fun _ _ => False
def saveE (k : ℕ) : Free := fun a i => a = A k ∧ i = 0
def saveF : Free := fun a i => ((i = 2 ∨ i = 3) ∧ ∃ v, a = node (A 1) v) ∨
  (i = 0 ∧ ∃ v, a = C v)

theorem aE (n : ℕ) : E (n+2) (A (n+2)) := by
  refine ⟨wtA _,?_⟩
  split
  · simp [A,B]
  · simp [A,leftWt,wt]

theorem bF (n : ℕ) : F (n+2) (B n) := by
  refine ⟨wtB _,?_⟩
  simp only [E,wtB,true_and]
  split
  · have : n = 1 := by omega
    simp [this]
  · simp [B,leftWt,wtA]

theorem eTwo : Built (E 2) (saveE 2) := by
  apply (single (A 2)).change
  · simp [E,wtTwo,A,B]; grind [leftWt,wt]
  · exact fun _ _ _ _ => trivial

theorem fTwo : Built (F 2) saveF := by
  apply (single (B 0)).change
  · simp [F,E,wtTwo,A,B]; grind [leftWt,wt]
  · exact fun _ _ _ _ => trivial

theorem fThree : Built (F 3) saveF := by
  apply (single (B 1)).change
  · simp [F,E]; intro a; constructor
    · grind
    · rintro rfl; exact ⟨wtB _,by simp⟩
  · exact fun _ _ _ _ => trivial

theorem eThree : Built (E 3) (saveE 3) := by
  have h := delta (single _) rfl trivial (single _) rfl trivial
    (single _) rfl trivial (single _) rfl trivial
    (by simp [A,B]) (by simp [A,B]) (by simp [A,B]; grind)
  apply h.change
  · simp only [E,if_true,wtThree,unionF,C,A,B]; grind
  · rintro _ _ _ ⟨rfl,rfl⟩
    simp [splice3,together,unionF,removeMark,allFree,A,B]

theorem betaSmall : Built (fun a => (a = C leaf ∨ a = node leaf (B 0)) ∨ a = A 3) emptyR := by
  apply (beta leaf (single _) (single _) (single _) rfl trivial rfl trivial rfl trivial
    (by simp [A,B,C]) (by simp [A,B,C])).change
  · exact fun _ => Iff.rfl
  · exact fun _ _ _ h => False.elim h

theorem fullThree : Built (Full 3) emptyR := by
  have h := alpha 0 leaf (single _) (single _) (single _) rfl trivial rfl trivial rfl trivial
    (by simp [A,B,D]) (by simp [A,B,D])
  apply (beta leaf h (single _) (single _) (.inl (.inl rfl))
    (by simp [splice3,together,unionF,removeMark,allFree,A,B,C,D])
    rfl trivial rfl trivial (by simp [unionF,A,B,D]; grind) (by simp [unionF,A,B,D]; grind)).change
  · simp only [Full,wtThree,unionF,A,B,C,D]; grind
  · exact fun _ _ _ h => False.elim h

def part4 : Family := fun t => t = node (B 1) leaf ∨ t = D 1 leaf ∨
  t = node (C leaf) leaf ∨ t = node (node leaf (B 0)) leaf ∨ t = node (A 3) leaf

theorem first4 : Built part4 (fun t i => (t = node (B 1) leaf ∨ t = D 1 leaf) ∧ i = 0) := by
  have h := betaSmall.lift (innerCtx leaf)
  have g := alpha 1 leaf (single _) (single _) h rfl trivial rfl trivial
    ⟨_,.inr rfl,rfl⟩ (by simp [liftFree,innerCtx]; grind)
    (by simp [A,B,D]) (by simp only [imageF,innerCtx,A,B,C,D]; grind)
  apply g.change
  · simp only [unionF,part4,imageF,innerCtx]; grind
  · rintro a _ ha ⟨ha',rfl⟩
    rcases ha' with rfl | rfl <;> simp [splice3,together,removeMark,unionF,liftFree,innerCtx,allFree,A,B,D]; grind

def part4b : Family := fun t => t = node (A 1) (B 0) ∨
  t = node (node (A 2) leaf) leaf ∨ part4 t

theorem second4 : Built part4b (fun t i => (t = D 1 leaf ∧ i = 0) ∨ saveF t i) := by
  apply (gamma (single _) rfl trivial (single _) rfl trivial first4 (.inl rfl)
    ⟨.inl rfl,rfl⟩ (by simp [A,B]) (by simp only [part4,A,B,C,D]; grind)).change
  · simp only [part4b,unionF]; grind
  · simp only [splice3,together,removeMark,unionF,allFree,part4b,part4,saveF,A,B,C,D]
    grind

theorem fFour : Built (F 4) saveF := by
  apply (alpha 0 (A 1) (single _) (single _) second4 rfl trivial rfl trivial
    (.inr (.inr (.inr (.inl rfl)))) (.inl ⟨rfl,rfl⟩)
    (by simp [A,B,D]) (by simp only [part4b,part4,A,B,C,D]; grind)).change
  · intro a
    cases a with
    | leaf => simp [F,wt,unionF,part4b,part4,D]
    | node a b =>
      have z : wt (node a b) = 4 ∧ ¬ E 4 (node a b) ↔
          (wt a = 1 ∧ wt b = 2) ∨ (wt a = 2 ∧ wt b = 1) ∨ (wt a = 3 ∧ wt b = 0) := by
        simp [wt,E,leftWt]; omega
      unfold F
      rw [z]
      simp only [wtOne,wtTwo,wtThree,wtZero,unionF,part4b,part4,A,B,C,D,node.injEq]
      grind
  · simp only [splice3,together,removeMark,unionF,allFree,saveF,A,B,C,D]
    grind

end KneserProof.Odd

/-
Lemma 10 of Mütze, Nummenpalo and Walczak. At each stage, the new trees
have a fixed left subtree size. For each right subtree we attach the two
families on the left by one alpha switch. The list records the right subtrees
already attached at this stage.
-/

namespace KneserProof.Odd
open KneserProof.Odd.Tree

def stage (k n : ℕ) (l : List Tree) : Family
  | leaf => False
  | node a b => wt (node a b) = k ∧ 1 ≤ wt a ∧
    (wt a ≤ n+1 ∨ (wt a = n+2 ∧ b ∈ l))

def front (n : ℕ) (l : List Tree) : Free := fun t i =>
  saveF t i ∨ (i = 1 ∧ ((∃ b, t = node (A (n+2)) b) ∨
    ∃ b, t = D n b ∧ b ∉ l))

theorem insideF (n : ℕ) (v : Tree) (h : Built (F (n+2)) saveF) :
    Built (imageF (innerCtx v) (F (n+2))) (liftFree (innerCtx v) saveF) := h.lift _

theorem onInner (P : Family) (a b v : Tree) :
    imageF (innerCtx v) P (node a b) ↔ P a ∧ b = v := by
  simp [imageF,innerCtx]

theorem markInner (R : Free) (a b v : Tree) (i : ℕ) :
    liftFree (innerCtx v) R (node a b) i ↔ ∀ j, b = v → i = 1+j → R a j := by
  simp [liftFree,innerCtx]; grind

theorem guardNew {n : ℕ} {v a : Tree} {l : List Tree} {i : ℕ}
    (ha : wt a = n+2) (h : front n (v::l) (node a v) i) :
    (i = 0 ∧ a = B 0) ∨ (i = 1 ∧ a = A (n+2)) := by
  simp only [front,saveF,C,D,node.injEq] at h
  have := wtA 1
  have := wtA (n+1)
  grind

theorem grow {k n : ℕ} (e : Built (E (n+2)) (saveE (n+2)))
    (f : Built (F (n+2)) saveF) (start : Built (stage k n []) (front n []))
    (l : List Tree) (ok : ∀ v ∈ l, n+2 + wt v + 1 = k) :
    Built (stage k n l) (front n l) := by
  classical
  induction l with
  | nil => exact start
  | cons v l ih =>
    have hv := ok v (by simp)
    have old := ih (fun a h => ok a (by simp [h]))
    by_cases dup : v ∈ l
    · apply old.change
      · intro t; cases t <;> simp [stage]; grind
      · simp only [front]; grind
    have dis (a : Tree) (ha : wt a = n+2) : ¬stage k n l (node a v) := by
      simp [stage,ha,dup]
    have step := alpha n v (f.lift (innerCtx v)) old (e.lift (innerCtx v))
      ((onInner _ _ _ _).mpr ⟨bF n,rfl⟩)
      (by rw [markInner]; intro j _ hj; exact .inl ⟨.inr (by omega),A n,rfl⟩)
      (by simp [stage,D,wt,wtA]; omega)
      (.inr ⟨rfl,.inr ⟨v,rfl,dup⟩⟩)
      ((onInner _ _ _ _).mpr ⟨aE n,rfl⟩)
      (by rw [markInner]; intros; omega)
      (by rintro _ ⟨a,ha,rfl⟩; exact dis a ha.1)
      (by
        rintro _ h ⟨a,ha,rfl⟩
        change imageF (innerCtx v) _ (node a v) ∨ stage _ _ _ (node a v) at h
        exact h.elim (fun z => ((onInner _ _ _ _).mp z).1.2 ha) (dis a ha.1))
    apply step.change
    · intro t
      cases t with
      | leaf => simp [stage,unionF,imageF,innerCtx]
      | node a b =>
        simp only [unionF,onInner,stage,wt,List.mem_cons,F,E]
        grind
    intro t i ht hi
    refine ⟨fun _ => ⟨?_,?_⟩,?_⟩
    · rintro ⟨a,ha,rfl⟩
      have hn := guardNew ha.1 hi
      change removeMark _ _ _ (node a v) _
      rw [removeMark,markInner]
      refine ⟨?_,by grind⟩
      intro j _ hj
      have z := aE n; have := ha.2; grind
    · intro _
      refine ⟨?_,?_⟩
      · unfold front at hi ⊢
        grind
      · rintro rfl rfl
        simp [front,saveF,D] at hi; have := wtA (n+1); have := wtA (n+2); grind
    · rintro ⟨a,ha,rfl⟩
      have hn := guardNew ha.1 hi
      change removeMark _ _ _ (node a v) _
      rw [removeMark,markInner]
      constructor
      · unfold saveE; grind
      · simp only [node.injEq]; simp only [B,A] at hn ⊢; grind

theorem bounded (k : ℕ) : ∃ l : List Tree, ∀ t, wt t ≤ k → t ∈ l := by
  induction k with
  | zero => exact ⟨[leaf],by simp [wtZero]⟩
  | succ k ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨leaf :: l.flatMap (fun a => l.map (node a)),?_⟩
    rintro (_ | ⟨a,b⟩) h'
    · simp
    · rw [wt] at h'
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,h a (by omega),List.mem_map.mpr ⟨b,h b (by omega),rfl⟩⟩)

theorem firstStage {k : ℕ} (h : Built (Full (k-2)) emptyR) (hk : 5 ≤ k) :
    Built (stage k 0 []) (front 0 []) := by
  apply (h.lift (outerCtx (A 1))).change
  · intro t
    cases t with
    | leaf => simp [stage,imageF,outerCtx]
    | node a b =>
      simp [stage,imageF,outerCtx,Full,wt,← wtOne]
      omega
  · rintro t i _ hi a j rfl he
    have hs : (outerCtx (A 1)).shift = 4 := rfl
    rw [hs] at he
    unfold front saveF at hi
    grind

theorem stages {k : ℕ} (start : Built (stage k 0 []) (front 0 []))
    (prev : ∀ n, n+2 < k → Built (E (n+2)) (saveE (n+2)) ∧ Built (F (n+2)) saveF)
    (n : ℕ) (hn : n+2 ≤ k) : Built (stage k n []) (front n []) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    obtain ⟨e,f⟩ := prev n (by omega)
    obtain ⟨l,hl⟩ := bounded k
    let w := l.filter (fun v => decide (n+2+wt v+1 = k))
    have hw (v : Tree) : v ∈ w ↔ n+2+wt v+1 = k := by
      simp [w]; exact fun h => hl _ (by omega)
    apply (grow e f (ih (by omega)) w (fun v => (hw v).mp)).change
    · intro t
      cases t with
      | leaf => exact Iff.rfl
      | node a b => simp [stage,wt,hw]; omega
    · intro t i ht hi
      rcases hi with hi | ⟨rfl,(⟨b,rfl⟩ | ⟨b,rfl,_⟩)⟩
      · exact .inl hi
      · simp only [stage,wtA,List.not_mem_nil, and_false,or_false] at ht; omega
      · exact .inr ⟨rfl,.inl ⟨_,rfl⟩⟩

theorem bigF {k : ℕ} (hk : 5 ≤ k) (h : Built (Full (k-2)) emptyR)
    (prev : ∀ n, n+2 < k → Built (E (n+2)) (saveE (n+2)) ∧ Built (F (n+2)) saveF) :
    Built (F k) saveF := by
  apply (stages (firstStage h hk) prev (k-2) (by omega)).change
  · intro t
    cases t with
    | leaf => simp [F,stage,wt]; omega
    | node a b => simp [stage,F,E,leftWt,wt,show k ≠ 3 by omega]; omega
  · exact fun _ _ _ h => .inl h

end KneserProof.Odd

namespace KneserProof.Odd
open KneserProof.Odd.Tree

theorem bigE {k : ℕ} (hk : 3 ≤ k) (h : Built (Full k) emptyR) :
    Built (E (k+1)) (saveE (k+1)) := by
  apply (h.lift (outerCtx leaf)).change
  · intro t
    cases t with
    | leaf => simp [E,wt,imageF,outerCtx]
    | node a b =>
      simp [E,leftWt,wt,wtZero,imageF,outerCtx,Full,show k+1 ≠ 3 by omega]
      grind [wt]
  · rintro a i _ ⟨_,rfl⟩ t j _ hj
    change 0 = 2+j at hj
    omega

theorem fullNext (n : ℕ) (hn : 1 ≤ n) (p : Built (F (n+3)) saveF)
    (q : Built (F (n+2)) saveF) (h : Built (E (n+2)) (saveE (n+2))) :
    Built (Full (n+3)) emptyR := by
  have dis (a : Tree) : ¬F (n+3) (node leaf a) := by
    simp [F,E,leftWt,wt,show n ≠ 0 by omega]
  apply (beta (A n) p (q.lift (outerCtx leaf)) (h.lift (outerCtx leaf))
    (by simp [F,E,C,leftWt,wt,wtA,B,show n ≠ 0 by omega]; omega)
    (.inr ⟨rfl,_,rfl⟩)
    ⟨_,bF n,rfl⟩
    (by
      intro t j he hj
      change node leaf (B n) = node leaf t at he
      change 4 = 2+j at hj
      exact .inl ⟨.inl (by omega),A n,(node.inj he).2.symm⟩)
    ⟨_,aE n,rfl⟩
    (by intro t j _ hj; change 1 = 2+j at hj; omega)
    (by rintro _ ha ⟨a,_,rfl⟩; exact dis a ha)
    (by
      rintro _ (ha | ⟨a,ha,rfl⟩) ⟨b,hb,he⟩
      · subst_vars; exact dis _ ha
      · have : a = b := (node.inj he).2
        exact ha.2 (this.symm ▸ hb))).change
  · intro a
    cases a with
    | leaf => simp [Full,unionF,F,wt,imageF,outerCtx]
    | node a b =>
      simp only [Full,unionF,imageF,outerCtx,node.injEq,F,E,leftWt,wt,wtZero]
      have := wtZero a
      grind
  · exact fun _ _ _ h => False.elim h

theorem forest (k : ℕ) (hk : 2 ≤ k) :
    Built (E k) (saveE k) ∧ Built (F k) saveF ∧ (3 ≤ k → Built (Full k) emptyR) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h₂ : k = 2
    · subst k; exact ⟨eTwo,fTwo,by omega⟩
    by_cases h₃ : k = 3
    · subst k; exact ⟨eThree,fThree,fun _ => fullThree⟩
    obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3,by omega⟩
    obtain ⟨a,b,c⟩ := ih (n+2) (by omega) (by omega)
    have f : Built (F (n+3)) saveF := by
      by_cases hh : n+3 = 4
      · rw [hh]; exact fFour
      apply bigF (by omega) ((ih _ (by omega) (by omega)).2.2 (by omega))
      intro j hj
      exact ⟨(ih _ hj (by omega)).1,(ih _ hj (by omega)).2.1⟩
    exact ⟨bigE (k := n+2) (by omega) (c (by omega)),f,fun _ => fullNext n (by omega) f b a⟩

theorem spanning (k : ℕ) (hk : 3 ≤ k) : Built (Full k) emptyR :=
  (forest k (by omega)).2.2 hk

end KneserProof.Odd

namespace KneserProof.Odd
open KneserProof.Odd.Tree Pivot OMA.S_oeis_a354568

theorem wordLength (t : Tree) : t.word.length = 2 * wt t := by
  induction t with
  | leaf => rfl
  | node a b ha hb =>
    simp [word,mirror,bar,wt,ha,hb]
    omega

theorem counts (x : Word) : x.count true + x.count false = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp <;> omega

variable {k n : ℕ}

def readSet (a : Finset (Fin n)) := bits a (List.finRange n)
def readVertex (a : Vertex n k) := readSet a.val

theorem readCount (a : Finset (Fin n)) : (readSet a).count true = a.card :=
  (bits_count _ _).trans (tallyTotal a (List.nodup_finRange n) (by simp))

theorem readLength (a : Finset (Fin n)) : (readSet a).length = n := by
  simp [readSet,bits]

theorem readValid (a : Vertex (2*k+1) k) : balance (readVertex a) = -1 := by
  have h := counts (readSet a.val)
  rw [readLength,readCount,a.property] at h
  rw [readVertex,balance,readCount,a.property]
  omega

theorem represent {x : Word} (hl : x.length = 2*k+1) (hb : balance x = -1) :
    ∃ a : Vertex (2*k+1) k, readVertex a = x := by
  let a := Finset.univ.filter fun i : Fin (2*k+1) => x[i.val]? = some true
  have he : readSet a = x := by
    apply List.ext_getElem ((readLength a).trans hl.symm)
    intro i hi hj
    simp [readSet,bits,a,List.getElem?_eq_getElem hj]
  have hc := readCount a
  rw [he] at hc
  have := counts x
  unfold balance at hb
  exact ⟨⟨a,by omega⟩,he⟩

theorem readDisjoint {a b : Vertex n k} (h : Apart (readVertex a) (readVertex b)) :
    Disjoint a.val b.val := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have z := List.Forall₂.get h (i := i.val)
    (by rw [readVertex,readLength]; exact i.isLt)
    (by rw [readVertex,readLength]; exact i.isLt)
  simp [List.get_eq_getElem,readVertex,readSet,bits,hi,hj] at z

theorem Run.transport {V : Type} {G : SimpleGraph V} (f : Word → V) {a b l p}
    (h : Run a b l p) (hf : ∀ x ∈ l, ∀ y ∈ l, Road x y → G.Adj (f x) (f y)) :
    (l.map f).head? = some (f a) ∧ (l.map f).getLast? = some (f b) ∧
      (l.map f).IsChain G.Adj := by
  induction h with
  | one => simp
  | @link a b c d l m p q r h g e _ _ _ ih ig =>
    obtain ⟨ha,hb,hl⟩ := ih (fun x hx y hy => hf x (List.mem_append_left _ hx) y
      (List.mem_append_left _ hy))
    obtain ⟨hc,hd,hm⟩ := ig (fun x hx y hy => hf x (List.mem_append_right _ hx) y
      (List.mem_append_right _ hy))
    rw [List.map_append,List.head?_append,List.getLast?_append,ha,hd]
    refine ⟨rfl,rfl,List.isChain_append.mpr ⟨hl,hm,?_⟩⟩
    simpa [hb,hc] using hf b (List.mem_append_left _ h.ends.2)
      c (List.mem_append_right _ g.ends.1) e

theorem hamiltonian (k : ℕ) (hk : 3 ≤ k) : (kneser (2*k+1) k).IsHamiltonian := by
  classical
  obtain ⟨l,p,⟨a,b,g,e⟩,d⟩ := spanning k hk idCtx
  have hn : 3 ≤ Fintype.card (Vertex (2*k+1) k) := vertexLower (by omega) (by omega)
  let _ : Nonempty (Vertex (2*k+1) k) := Fintype.card_pos_iff.mp (by omega)
  let r := readVertex (n := 2*k+1) (k := k)
  let f := Function.invFun r ∘ project
  have inv : Function.LeftInverse (Function.invFun r) r :=
    Function.leftInverse_invFun (fun _ _ h => bits_unique (l := List.finRange (2*k+1)) (by simp) h)
  have hf (x : Word) (hx : x ∈ l) : readVertex (f x) = project x := by
    obtain ⟨t,ht,hm⟩ := (d.mem x).mp hx
    change x ∈ t.path at hm
    obtain ⟨hw,hb⟩ := layers t x hm
    obtain ⟨hl,hb'⟩ := projected hb
    rw [hw,wordLength,show wt t = k from ht] at hl
    obtain ⟨v,hv⟩ := represent hl hb'
    change r (Function.invFun r (project x)) = project x
    rw [← hv,inv v]
  have sur (v : Vertex (2*k+1) k) : v ∈ l.map f := by
    obtain ⟨t,ht,_⟩ := oddPartition _ (readValid v)
    obtain ⟨x,hx,he⟩ := List.mem_map.mp ht
    obtain ⟨hw,hb⟩ := layers t x hx
    have hl := (projected hb).1
    rw [he,readVertex,readLength,hw,wordLength] at hl
    exact List.mem_map.mpr ⟨x,(d.mem x).mpr ⟨t,show wt t = k by omega,hx⟩,
      by change Function.invFun r (project x) = v; rw [he]; exact inv v⟩
  have adj (x) (hx : x ∈ l) (y) (hy : y ∈ l) (h : Road x y) :
      (kneser (2*k+1) k).Adj (f x) (f y) := by
    apply (adjacent (by omega) _ _).mpr
    apply readDisjoint
    rw [hf x hx,hf y hy]
    exact h
  obtain ⟨hh,ht,hc⟩ := g.transport f adj
  have nd : (l.map f).Nodup := d.distinct.map_on (fun x hx y hy h =>
    injective (by rw [← hf x hx,← hf y hy,h]))
  have un : (l.map f).toFinset = Finset.univ := by ext v; simp [sur v]
  refine hamiltonOfChain (a := f b) (l := l.map f) ?_ ?_ nd ?_ hn
  · rw [List.isChain_cons,hh]
    exact ⟨by simpa using adj b g.ends.2 a g.ends.1 e,hc⟩
  · apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast]
    change ([f b] ++ l.map f).getLast? = _
    rw [List.getLast?_append,ht]
    rfl
  · rw [← List.toFinset_card_of_nodup nd,un,Finset.card_univ]

end KneserProof.Odd

namespace KneserProof.Pivot
open Equiv Carrier
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q r i : V} {l u v : List V}
  {x y z w b a : Layer V k} {A B C D : Finset V}

theorem newMove (hp : p ∉ y.val) (hi : i ∈ y.val) : ∃ z, Moved p i y z := by
  let z : Layer V k := ⟨insert p (y.val.erase i),by
    have h := Finset.card_pos.mpr (show y.val.Nonempty from ⟨i,hi⟩)
    rw [Finset.card_insert_of_notMem (fun h => hp (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi,y.property]
    rw [y.property] at h
    omega⟩
  exact ⟨z,hp,hi,fun t => by simp [z,and_comm]⟩

omit [LinearOrder V] in
theorem Moved.same (h : Moved p i y z) {t : V} (ht : t ≠ p) (hi : t ≠ i) :
    t ∈ y.val ↔ t ∈ z.val := by simp [h.2.2,ht,hi]

omit [LinearOrder V] in
theorem Moved.absent (h : Moved p i y z) : i ∉ z.val := by
  have : i ≠ p := by rintro rfl; exact h.1 h.2.1
  simp [h.2.2,this]

omit [LinearOrder V] in
theorem Moved.present (h : Moved p i y z) : p ∈ z.val := (h.2.2 p).mpr (.inl rfl)

theorem bridgeScan (hy : Scan A B v 0 0) (hu : Block A B u)
    (hv : ∀ t ∈ v, t ∈ A ↔ t ∈ C) (hw : ∀ t ∈ u, t ∈ A ↔ t ∈ C)
    (hr : r ∉ C) (hi : i ∉ C)
    (he : (p ∈ C ∧ q ∉ C) ∨ (p ∉ C ∧ q ∈ C))
    {s : ℕ} (hz : Scan C D (p :: r :: (v ++ i :: (u ++ [q]))) s s) :
    i ∉ D ∧ (q ∉ C → q ∉ D) ∧ (q ∈ C → p ∈ D) ∧
      ∀ t ∈ u, t ∈ C ∨ t ∈ D := by
  obtain ⟨a,ha,c,hc,hz⟩ := hz
  obtain ⟨d,hd,g,hg,hz⟩ := hz.split
  obtain ⟨j,hj,k,hk,hh⟩ := hz.split
  change k = s at hh
  have h₁ := hy.contract hd hv
  have h₂ := (hu 0).contract hj hw
  have h₃ := (hu g).contract hj hw
  have h₄ := hj.contract (hu g) (fun t ht => (hw _ ht).symm)
  unfold Step at ha hc hg hk
  have h₀ : g = 0 ∧ j = 0 ∧ i ∉ D ∧ (q ∉ C → q ∉ D) ∧ (q ∈ C → p ∈ D) := by
    grind
  refine ⟨h₀.2.2.1,h₀.2.2.2.1,h₀.2.2.2.2,?_⟩
  intro t ht
  by_contra! h
  obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp ht
  obtain ⟨a,hl,b,hb,hm⟩ := hj.split
  obtain ⟨d,hl',e,he',hm'⟩ := (hu 1).split
  have := hl.contract hl' (fun x hx => (hw x (by simp [hx])).symm)
  have := hm.contract hm' (fun x hx => (hw x (by simp [hx])).symm)
  have := hw t (by simp)
  unfold Step at hb he'
  grind

omit [LinearOrder V] in
theorem bridgeBack (hx : Scan x.val y.val (r :: (v ++ i :: (u ++ [q]))) 0 0)
    (hz : Matched (p :: r :: (v ++ i :: (u ++ [q]))) a z)
    (h : Moved q i y z) (hp : p ∉ z.val)
    (hv : ∀ t ∈ r :: v, t ∈ y.val ↔ t ∈ z.val)
    (hu : ∀ t ∈ u, t ∈ y.val ↔ t ∈ z.val) : p ∉ a.val := by
  obtain ⟨j,g,hg,ht⟩ := hz
  change Scan _ _ ((r :: v) ++ i :: (u ++ [q])) _ _ at ht hx
  obtain ⟨b,hb,c,hc,ht⟩ := ht.split
  obtain ⟨d,hd,e,he,he'⟩ := ht.split
  obtain ⟨b',hb',c',hc',ht'⟩ := hx.split
  obtain ⟨d',hd',e',he₁,he₂⟩ := ht'.split
  change e = j at he'
  change e' = 0 at he₂
  have := hd'.reverse.contract hd.reverse (fun t ht => hu t (List.mem_reverse.mp ht))
  have := hb'.reverse.contract hb.reverse (fun t ht => hv t (List.mem_reverse.mp ht))
  have := h.present
  have := h.absent
  have := h.1
  have := h.2.1
  unfold Step at hg hc hc' he he₁
  grind

omit [LinearOrder V] in
theorem lastBlock (h : Scan A B (l ++ [q]) 0 0) (hq : q ∈ B) :
    ∃ v i u, l = v ++ i :: u ∧ Scan A B v 0 0 ∧ i ∈ A ∧ Block A B u := by
  obtain ⟨a,ha,b,hb,hb'⟩ := h.split
  change b = 0 at hb'
  have hi : 0 < a := by unfold Step at hb; grind
  obtain ⟨u,i,v,he,hu,hi',hv⟩ := ha.reverse.pop hi
  have h₁ : a-1 = 0 := by unfold Step at hb; grind
  rw [h₁] at hv
  refine ⟨v.reverse,i,u.reverse,?_,hv.reverse,hi'.2,fun j => (hu j).reverse⟩
  simpa using congrArg List.reverse he

end KneserProof.Pivot

namespace KneserProof
open SimpleGraph Equiv
variable {V : Type*} {G : SimpleGraph V} {p f : Perm V} {a b c d x y : V}

def Port (p : Perm V) (a b : V) := p a = b ∨ p b = a

theorem Port.same (h : Port p a b) : p.SameCycle a b := by
  rcases h with rfl | rfl
  · exact (Perm.SameCycle.refl _ _).apply_right
  · exact (Perm.SameCycle.refl _ _).apply_right.symm

theorem Port.locate (h : Port p a b) : ∃ x, (x = a ∧ p x = b) ∨ (x = b ∧ p x = a) :=
  h.elim (fun e => ⟨a,.inl ⟨rfl,e⟩⟩) (fun e => ⟨b,.inr ⟨rfl,e⟩⟩)

variable [Fintype V]
set_option maxHeartbeats 800000 in
theorem crossJoin (hp : ∀ x, G.Adj x (p x))
    (hu : Port p a b) (hv : Port p c d) (hne : ¬p.SameCycle b d)
    (hac : G.Adj a c) (hbd : G.Adj b d) :
    ∃ r : Perm V, (∀ x, G.Adj x (r x)) ∧ (∀ x y, p.SameCycle x y → r.SameCycle x y) ∧
      r.SameCycle b d ∧ Port r b d ∧
      ∀ x y, Port p x y → y ≠ b → y ≠ d → (x = b → y ≠ a) → (x = d → y ≠ c) → Port r x y := by
  classical
  obtain ⟨u,h₁⟩ := hu.locate
  obtain ⟨v,h₂⟩ := hv.locate
  have ub : p.SameCycle u b := h₁.elim (fun h => h.1.symm ▸ hu.same)
    (fun h => h.1.symm ▸ Perm.SameCycle.rfl)
  have vd : p.SameCycle v d := h₂.elim (fun h => h.1.symm ▸ hv.same)
    (fun h => h.1.symm ▸ Perm.SameCycle.rfl)
  have hne' : ¬p.SameCycle u v := fun h => hne (ub.symm.trans (h.trans vd))
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (p.SameCycle x y ∨ (x = a ∧ y = c) ∨
      (x = c ∧ y = a) ∨ (x = b ∧ y = d) ∨ (x = d ∧ y = b))
    symm := by constructor; intro x y h; exact ⟨h.1.symm,by rcases h.2 with e | e; exact .inl e.symm; tauto⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hh (x) : H.Adj x (p x) := ⟨hp x,.inl (Perm.SameCycle.refl _ _).apply_right⟩
  have ac : H.Adj a c := ⟨hac,.inr (.inl ⟨rfl,rfl⟩)⟩
  have bd : H.Adj b d := ⟨hbd,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  have link : Link H p u v := by unfold Link; grind [SimpleGraph.Adj.symm]
  obtain ⟨q,g,gi,go,qa,pq,hneq,gu,gv⟩ := prepareLink hh hne' link
  let r := q * swap (g u) (g v)
  obtain ⟨hs,ht⟩ := joinOrbits q hneq
  have ru : r (g u) = q (g v) := by simp [r]
  have rv : r (g v) = q (g u) := by simp [r]
  have other (x) (hx : x ≠ g u) (hy : x ≠ g v) : r x = q x := by
    simp [r,swap_apply_of_ne_of_ne hx hy]
  have cross : Port r b d := by
    have h₃ := go u
    have h₄ := go v
    have hz := gu.2.resolve_left (fun e => hneq (pq _ _ e).of_apply_right)
    have hzr := gv.2.resolve_left (fun e => hneq (pq _ _ e).of_apply_right.symm)
    have ab := hu.same
    have cd := hv.same
    have nad : ¬p.SameCycle a d := fun h => hne (ab.symm.trans h)
    have nbc : ¬p.SameCycle b c := fun h => hne (h.trans cd)
    have ne : a ≠ b := by rintro rfl; have : p a = a := hu.elim id id; exact (hp a).ne this.symm
    have ne' : c ≠ d := by rintro rfl; have : p c = c := hv.elim id id; exact (hp c).ne this.symm
    have : a ≠ d := fun e => nad (e ▸ Perm.SameCycle.rfl)
    have : b ≠ c := fun e => nbc (e ▸ Perm.SameCycle.rfl)
    have ac' := hac.ne
    have bd' := hbd.ne
    unfold Port
    grind
  refine ⟨r,?_,fun x y h => ht _ _ (pq x y h),cross.same,cross,?_⟩
  · intro x
    by_cases h : x = g u
    · rw [h,ru]; exact gu.1
    by_cases h' : x = g v
    · rw [h',rv]; exact gv.1
    rw [other _ h h']; exact (qa _).1
  · intro x y h hy hy' h₁' h₂'
    obtain ⟨t,ht⟩ := h.locate
    have htu : t ≠ u := by clear * - ht h₁ hy h₁'; grind
    have htv : t ≠ v := by clear * - ht h₂ hy' h₂'; grind
    have he := other _ (gi.ne htu) (gi.ne htv)
    have := go t
    unfold Port
    grind

end KneserProof

/-
The switches form directed paths of factor edges. Process them in increasing
order of the source rank. A join at x, y leaves an edge from f x to f y.
If y has a successor z, this edge replaces the old edge at y. The extra
adjacency from f x to z makes the next join possible. A switch within a cycle
can simply be skipped.
-/

namespace KneserProof
open SimpleGraph Equiv
variable {V : Type*} {W : Type*} [LinearOrder W] {G : SimpleGraph V}
  {p f : Perm V} {x y z : V}

def FreePort (f p : Perm V) (es : Finset (V × V)) (x a : V) :=
  Port p a (f x) ∧ (a = x ∨ ∀ e ∈ es, a ≠ f e.1 ∧ a ≠ f e.2)

theorem FreePort.reserve {es : Finset (V × V)} {a b : V}
    (h : FreePort f p es x a) (g : FreePort f p es y b)
    (ht : ∀ x, f (f x) ≠ x) (hy : ∃ e ∈ es, y = e.1 ∨ y = e.2)
    (hx : ∃ e ∈ es, x = e.1 ∨ x = e.2) (he : b = f x) : f y ≠ a := by
  intro eq
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he',hy⟩ := hy
  have hb : b = y := g.2.resolve_right (fun h => by have := h d hd; grind)
  have ha : a = x := h.2.resolve_right (fun h => by have := h e he'; grind)
  exact ht x (by rw [← he,hb,eq,ha])

variable [Fintype V]
theorem zigTree [DecidableEq V] (G : SimpleGraph V) (f : Perm V) (ht : ∀ x, f (f x) ≠ x)
    (R : V → V → Prop) (rank : V → W)
    (rise : ∀ x y, R x y → rank x < rank y)
    (src : ∀ x y z, R x z → R y z → x = y)
    (dst : ∀ x y z, R x y → R x z → y = z)
    (pairs : ∀ x y, R x y → G.Adj x y ∧ G.Adj (f x) (f y))
    (skip : ∀ x y z, R x y → R y z → G.Adj (f x) z)
    (hn : 3 ≤ Fintype.card V) (es : Finset (V × V)) (rel : ∀ e ∈ es, R e.1 e.2)
    (p : Perm V) (hp : ∀ x, G.Adj x (p x)) (hf : ∀ x, p.SameCycle x (f x))
    (span : ∀ E : V → V → Prop, Equivalence E → (∀ x y, p.SameCycle x y → E x y) →
      (∀ e ∈ es, E e.1 e.2) → ∀ x y, E x y)
    (avail : ∀ e ∈ es, Port p e.2 (f e.2) ∧
      ∃ a, FreePort f p es e.1 a ∧ G.Adj a e.2) : G.IsHamiltonian := by
  classical
  induction es using Finset.strongInductionOn generalizing p with
  | _ es ih =>
    by_cases hem : es.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at span
      exact hamiltonOfOrbit p hp (span _ (Perm.SameCycle.equivalence p) (fun _ _ h => h)
        (by simp)) hn
    obtain ⟨⟨x,y⟩,he,hmin⟩ := Finset.exists_min_image es (fun e => rank e.1) hem
    have xy : R x y := rel _ he
    let s := es.erase (x,y)
    have small : s ⊂ es := Finset.erase_ssubset he
    have clean (e : V × V) (h : e ∈ s) : e.1 ≠ x ∧ e.2 ≠ x ∧ e.2 ≠ y := by
      have re := rel _ (small.1 h)
      have ne := (Finset.mem_erase.mp h).1
      refine ⟨fun eq => ne (Prod.ext eq (dst _ _ _ (eq ▸ re) xy)),?_,?_⟩
      · intro eq
        have hh : rank x ≤ rank e.1 := hmin e (small.1 h)
        exact (rise _ _ re).not_ge (eq.symm ▸ hh)
      · intro eq
        exact ne (Prod.ext (src _ _ _ (eq ▸ re) xy) eq)
    have next (r : Perm V) (pr : ∀ a b, p.SameCycle a b → r.SameCycle a b)
        (hxy : r.SameCycle x y) (ha : ∀ a, G.Adj a (r a))
        (hav : ∀ e ∈ s, Port r e.2 (f e.2) ∧
          ∃ a, FreePort f r s e.1 a ∧ G.Adj a e.2) : G.IsHamiltonian := by
      refine ih s small (fun e h => rel e (small.1 h)) r ha
        (fun a => pr _ _ (hf a)) ?_ hav
      intro E hE h1 h2
      apply span E hE (fun a b h => h1 _ _ (pr _ _ h))
      intro e h
      by_cases ee : e = (x,y)
      · subst e; exact h1 _ _ hxy
      · exact h2 _ (Finset.mem_erase.mpr ⟨ee,h⟩)
    by_cases h : p.SameCycle (f x) (f y)
    · apply next p (fun _ _ h => h) ((hf x).trans (h.trans (hf y).symm)) hp
      intro e h
      obtain ⟨hz,a,⟨ha,hb⟩,hc⟩ := avail e (small.1 h)
      exact ⟨hz,a,⟨ha,hb.imp_right (fun h d hd => h d (small.1 hd))⟩,hc⟩
    obtain ⟨hy,a,ha,hadj⟩ := avail _ he
    obtain ⟨r,hr,pr,hxy,new,keep⟩ := crossJoin hp ha.1 hy h hadj (pairs _ _ xy).2
    have old (z b) (hb : FreePort f p es z b) (hz : ∃ e ∈ es, z = e.1 ∨ z = e.2)
        (hx : z ≠ x) (hy' : z ≠ y) : FreePort f r s z b := by
      refine ⟨keep _ _ hb.1 (f.injective.ne hx) (f.injective.ne hy')
        (ha.reserve hb ht hz ⟨_,he,.inl rfl⟩) ?_,
        hb.2.imp_right (fun h d hd => h d (small.1 hd))⟩
      exact FreePort.reserve (a := y) ⟨hy,.inl rfl⟩ hb ht hz ⟨_,he,.inr rfl⟩
    apply next r pr ((pr _ _ (hf x)).trans (hxy.trans (pr _ _ (hf y)).symm)) hr
    intro e h
    have hel := small.1 h
    obtain ⟨h₁,h₂,h₃⟩ := clean _ h
    obtain ⟨hm,b,hb,hg⟩ := avail e hel
    refine ⟨(old _ _ ⟨hm,.inl rfl⟩ ⟨e,hel,.inr rfl⟩ h₂ h₃).1,?_⟩
    by_cases eq : e.1 = y
    · refine ⟨f x,⟨by rw [eq]; exact new,.inr ?_⟩,skip x y _ xy (eq ▸ rel e hel)⟩
      intro d hd
      have h := clean d hd
      exact ⟨f.injective.ne h.1.symm,f.injective.ne h.2.1.symm⟩
    exact ⟨b,old _ _ hb ⟨e,hel,.inl rfl⟩ h₁ eq,hg⟩

end KneserProof

namespace KneserProof.Pivot
open Carrier
variable {V : Type*} [LinearOrder V] {A B C D : Finset V} {l u v t : List V}
  {p q i j : V} {a b : ℕ}

def Blank (A : Finset V) (l : List V) := ∀ x ∈ l, x ∉ A

omit [LinearOrder V] in
theorem Blank.loss (h : Blank A l) (g : Scan A B l a b) : b ≤ a := by
  induction l generalizing a with
  | nil => exact le_of_eq (show a = b from g).symm
  | cons x l ih =>
    obtain ⟨c,hc,ht⟩ := g
    have := h x (by simp)
    exact le_trans (ih (fun y hy => h y (by simp [hy])) ht) (by unfold Step at hc; grind)

omit [LinearOrder V] in
theorem Blank.revZero (h : Blank B l) (g : Scan A B l a 0) : a = 0 ∧ Blank A l := by
  induction l generalizing a with
  | nil => exact ⟨g,by simp [Blank]⟩
  | cons x l ih =>
    obtain ⟨c,hc,ht⟩ := g
    obtain ⟨rfl,hh⟩ := ih (fun y hy => h y (by simp [hy])) ht
    have := h x (by simp)
    unfold Step at hc
    simp [Blank] at hh ⊢
    grind

theorem Blank.stats (h : Blank A l) :
    tally A l = 0 ∧ run A 1 0 l = 0 ∧ gain A 1 0 l = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x l ih =>
    have := h x (by simp)
    obtain ⟨ha,hb,hc⟩ := ih (fun y hy => h y (by simp [hy]))
    simp [run,gain,step,load,tallyCons,this,ha,hb,hc]

omit [LinearOrder V] in
theorem endBlock (g : Scan A B l 0 0) (ex : ∃ x ∈ l, x ∈ A) :
    ∃ v i u j t, l = v ++ i :: (u ++ j :: t) ∧ Scan A B v 0 0 ∧
      Up A B i ∧ Block A B u ∧ Down A B j ∧ Blank A t ∧ Blank B t := by
  induction l using List.reverseRecOn with
  | nil => simp at ex
  | append_singleton l x ih =>
    by_cases hx : x ∈ B
    · obtain ⟨v,i,u,he,hv,hi,hu⟩ := lastBlock g hx
      have hix := g.exclusive (x := i) (by simp [he]) hi
      have hxx : x ∉ A := fun h => g.exclusive (x := x) (by simp) h hx
      exact ⟨v,i,u,x,[],by simp [he],hv,⟨hi,hix⟩,hu,⟨hxx,hx⟩,by simp [Blank],by simp [Blank]⟩
    obtain ⟨a,ha,b,hb,hb'⟩ := g.split
    change b = 0 at hb'
    have hh : a = 0 ∧ x ∉ A := by unfold Step at hb; grind
    obtain ⟨rfl,hx'⟩ := hh
    obtain ⟨v,i,u,j,t,he,hv,hi,hu,hj,ht,ht'⟩ := ih ha (by simp at ex; grind)
    exact ⟨v,i,u,j,t ++ [x],by simp [he],hv,hi,hu,hj,by simp [Blank]; grind [Blank],
      by simp [Blank]; grind [Blank]⟩

theorem scanFull (h : Scan A B l a b) (hc : ∀ x ∈ l, x ∈ A ∨ x ∈ B) :
    l.length = tally A l + tally B l := by
  induction l generalizing a with
  | nil => simp [tally]
  | cons x l ih =>
    obtain ⟨d,hd,ht⟩ := h
    have := ih ht (fun y hy => hc y (by simp [hy]))
    have := hc x (by simp)
    rw [List.length_cons,tallyCons,tallyCons]
    unfold Step at hd
    grind

theorem fullBlock (h : Block A B u) (hc : Scan C D u 0 0)
    (he : ∀ x ∈ u, x ∈ A ↔ x ∈ C) : ∀ x ∈ u, x ∈ C ∨ x ∈ D := by
  intro x hx
  by_contra! hn
  obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨a,hl,b,hb,hm⟩ := hc.split
  obtain ⟨d,hl',e,he',hm'⟩ := (h 1).split
  have := hl.contract hl' (fun t ht => (he t (by simp [ht])).symm)
  have := hm.contract hm' (fun t ht => (he t (by simp [ht])).symm)
  have := he x (by simp)
  unfold Step at hb he'
  grind

theorem cutTail (hv : Scan A B v 0 0) (hu : Block A B u)
    (ev : ∀ a ∈ v, a ∈ A ↔ a ∈ C) (eu : ∀ a ∈ u, a ∈ A ↔ a ∈ C)
    (ht : Blank C t) (hq : q ∉ C) (hi : i ∉ C)
    (he : (p ∈ C ∧ j ∉ C) ∨ (p ∉ C ∧ j ∈ C))
    (hz : Scan C D (p :: q :: (v ++ i :: (u ++ j :: t))) a a) :
    i ∉ D ∧ (∀ x ∈ u, x ∈ C ∨ x ∈ D) ∧
      (j ∈ C → Scan C D t 1 a ∧ (t = [] → p ∈ D)) ∧
      (p ∈ C → Scan C D v 0 0) := by
  obtain ⟨s,ha,c,hc,hz⟩ := hz
  obtain ⟨d,hd,g,hg,hz⟩ := hz.split
  obtain ⟨b,hb,k,hk,hh⟩ := hz.split
  have := ht.loss hh
  have := hv.contract hd ev
  have := (hu 0).contract hb eu
  unfold Step at ha hc hg hk
  have h₀ : g = 0 ∧ b = 0 ∧ d = 0 ∧ i ∉ D ∧ (j ∈ C → k = 1) ∧ (p ∈ C → c = 0) := by grind
  obtain ⟨rfl,rfl,rfl,h₀,h₁,h₂⟩ := h₀
  refine ⟨h₀,fullBlock hu hb eu,?_,fun h => h₂ h ▸ hd⟩
  intro hj
  cases h₁ hj
  exact ⟨hh,by intro he'; subst t; change 1 = a at hh; grind⟩

end KneserProof.Pivot

/-
At a pause, read the last nonempty balanced block of the next word.
Move its opening bit i to its closing position j. The new word ends in a
single occupied position j followed by unused sites. One can recover j as
the greatest occupied site and i as the last idle site before j.
-/

namespace KneserProof.Pivot
open Equiv Carrier
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q i j : V} {l u v t : List V}
  {x y z w b : Layer V k} {f : Perm (Layer V k)}

def Piece (y b : Layer V k) (l : List V) (i j : V) :=
  ∃ v u t, l = v ++ i :: (u ++ j :: t) ∧ Scan y.val b.val v 0 0 ∧
    Up y.val b.val i ∧ Block y.val b.val u ∧ Down y.val b.val j ∧
    Blank y.val t ∧ Blank b.val t

def Rail (f : Perm (Layer V k)) (p : V) (l : List V) (x : Layer V k) (i : V)
    (z : Layer V k) :=
  p ∉ x.val ∧ p ∉ (f x).val ∧ p ∉ (f (f x)).val ∧ p ∉ z.val ∧
  Disjoint x.val z.val ∧ Disjoint (f x).val (f z).val ∧
  ∃ j, Piece (f x) (f (f x)) l i j ∧ Moved j i (f x) z ∧
    (∀ a ∈ (f x).val, a < j) ∧ (∀ a ∈ (f (f x)).val, a ≤ j) ∧
    i < j ∧ i ∉ (f z).val ∧ (∀ a, a < j → a ∉ z.val → a ∉ (f z).val → a ≤ i) ∧
    (p ∉ (f z).val → ∃ a ∈ (f z).val, j < a)

def Zig (f : Perm (Layer V k)) (p q : V) (l : List V) (x z : Layer V k) :=
  (Selected (p :: q :: l) p x z ∧ p ∈ (f (f x)).val) ∨
    ∃ i, Rail f p l x i z ∧ ∀ a w, Rail f p l x a w → a ≤ i

omit [LinearOrder V] in
theorem Blank.fromZero {A B : Finset V} (h : Blank A t) (g : Scan A B t 0 0) :
    Blank B t := by
  induction t with
  | nil => simp [Blank]
  | cons x t ih =>
    obtain ⟨d,hd,ht⟩ := g
    have := h x (by simp)
    have hz : d = 0 ∧ x ∉ B := by unfold Step at hd; grind
    obtain ⟨rfl,hx⟩ := hz
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx)
      (fun h' => ih (fun a ha => h a (by simp [ha])) ht y h')

omit [LinearOrder V] in
theorem Blank.afterOne {A B : Finset V} {s : ℕ} (h : Blank A (i :: t))
    (g : Scan A B (i :: t) 1 s) : s = 0 ∧ i ∈ B ∧ Blank B t := by
  obtain ⟨d,hd,ht⟩ := g
  have := h i (by simp)
  have hz : d = 0 ∧ i ∈ B := by unfold Step at hd; grind
  obtain ⟨rfl,hx⟩ := hz
  have hh : Blank A t := fun a ha => h a (by simp [ha])
  have : s = 0 := Nat.eq_zero_of_le_zero (hh.loss ht)
  subst s
  exact ⟨rfl,hx,hh.fromZero ht⟩

omit [LinearOrder V] in
theorem reverseMove (hx : Scan x.val y.val (v ++ i :: (u ++ j :: t)) 0 0)
    (hz : Matched (p :: (v ++ i :: (u ++ j :: t))) b z)
    (h : Moved j i y z) (hp : p ∉ z.val)
    (hv : ∀ a ∈ v, a ∈ y.val ↔ a ∈ z.val)
    (hu : ∀ a ∈ u, a ∈ y.val ↔ a ∈ z.val)
    (ht : ∀ a ∈ t, a ∈ y.val ↔ a ∈ z.val) : p ∉ b.val := by
  obtain ⟨n,g,hg,hs⟩ := hz
  obtain ⟨a,ha,c,hc,hs⟩ := hs.split
  obtain ⟨d,hd,e,he,hs⟩ := hs.split
  obtain ⟨a',ha',c',hc',hx⟩ := hx.split
  obtain ⟨d',hd',e',he',hx⟩ := hx.split
  have := hx.reverse.contract hs.reverse (fun a h => ht a (List.mem_reverse.mp h))
  have := hd'.reverse.contract hd.reverse (fun a h => hu a (List.mem_reverse.mp h))
  have := ha'.reverse.contract ha.reverse (fun a h => hv a (List.mem_reverse.mp h))
  have := h.present
  have := h.absent
  have := h.1
  have := h.2.1
  unfold Step at hg hc hc' he he'
  grind

theorem zigBack (hl : ∀ a, a ∈ p :: q :: l)
    (hs : (p :: q :: l).Pairwise (· < ·))
    (hm : ∀ a, Matched (p :: q :: l) a (f a))
    (hx : p ∉ x.val) (hy : p ∉ (f x).val) (hb : p ∉ (f (f x)).val)
    (pc : Piece (f x) (f (f x)) l i j) (hz : Moved j i (f x) z) :
    Rail f p l x i z ∧ p ∉ (f.symm z).val := by
  obtain ⟨v,u,t,rfl,hv,hi,hu,hj,ht,ht'⟩ := pc
  obtain ⟨s,g,hg,h⟩ := hm x
  have he : s = 0 ∧ g = 0 := by unfold Step at hg; grind
  obtain ⟨rfl,rfl⟩ := he
  have hq : q ∉ (f x).val := by obtain ⟨_,a,_⟩ := h; unfold Step at a; grind
  have hjx : j ∉ x.val := by
    obtain ⟨_,_,h'⟩ := h
    obtain ⟨_,_,_,_,h'⟩ := h'.split
    obtain ⟨_,_,_,a,h'⟩ := h'.split
    have := (ht.revZero h').1
    have := hj.1
    unfold Step at a
    grind
  have ord := List.pairwise_cons.mp hs
  have ord' := List.pairwise_cons.mp ord.2
  have ov := (List.pairwise_append.mp ord'.2).2
  have oi := List.pairwise_cons.mp ov.1
  have ou := (List.pairwise_append.mp oi.2).2
  have oj := (List.pairwise_cons.mp ou.1).1
  have hij := oi.1 j (by simp)
  have hpi := ord.1 i (by simp)
  have hpj := ord.1 j (by simp)
  have hqi := ord'.1 i (by simp)
  have hqj := ord'.1 j (by simp)
  have hpz := mt (hz.same hpj.ne hpi.ne).mpr hy
  have hqz := mt (hz.same hqj.ne hqi.ne).mpr hq
  have ev (a) (ha : a ∈ v) := hz.same (ov.2 a ha j (by simp)).ne (ov.2 a ha i (by simp)).ne
  have eu (a) (ha : a ∈ u) := hz.same (ou.2 a ha j (by simp)).ne (oi.1 a (by simp [ha])).ne'
  have et (a) (ha : a ∈ t) := hz.same (oj a ha).ne' (oi.1 a (by simp [ha])).ne'
  have bt : Blank z.val t := fun a ha => mt (et a ha).mpr (ht a ha)
  have ct := cutTail hv hu ev eu bt hqz hz.absent (.inr ⟨hpz,hz.present⟩) (hm z).choose_spec
  have dis : Disjoint x.val z.val ∧ Disjoint (f x).val (f z).val := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro a ha hg
      rcases (hz.2.2 a).mp hg with rfl | ⟨ha',_⟩
      · exact hjx ha
      · exact Finset.disjoint_left.mp ((hm x).disjoint hl) ha ha'
    · apply Finset.disjoint_left.mpr
      intro a ha hg
      by_cases hh : a = i
      · subst a; exact ct.1 hg
      exact Finset.disjoint_left.mp ((hm z).disjoint hl)
        ((hz.2.2 a).mpr (.inr ⟨ha,hh⟩)) hg
  constructor
  · refine ⟨hx,hy,hb,hpz,dis.1,dis.2,j,⟨v,u,t,rfl,hv,hi,hu,hj,ht,ht'⟩,hz,?_,?_,
      hij,ct.1,?_,?_⟩
    · intro a ha
      have h₀ := hl a
      simp only [List.mem_cons,List.mem_append] at h₀
      have := hj.1
      grind [Blank]
    · intro a ha
      have h₀ := hl a
      simp only [List.mem_cons,List.mem_append] at h₀
      grind [Blank]
    · intro a hlt ha ha'
      have h₀ := hl a
      simp only [List.mem_cons,List.mem_append] at h₀
      have : a ∉ u := fun h => (ct.2.1 a h).elim ha ha'
      grind
    · intro hp
      obtain ⟨hs,he⟩ := ct.2.2.1 hz.present
      cases t with
      | nil => exact (hp (he rfl)).elim
      | cons a t => exact ⟨a,(bt.afterOne hs).2.1,oj a (by simp)⟩
  · have hr := hm (f.symm z)
    rw [f.apply_symm_apply] at hr
    apply reverseMove (v := q :: v) h hr hz hpz _ eu et
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hz.same hqj.ne hqi.ne
    · exact ev a ha

end KneserProof.Pivot

/-
The replacement bit can move through the unused suffix one site at a time.
At each step take the inverse factor edge and use the singleton final block.
At the end the usual top pivot moves the bit to the first site.
-/

namespace KneserProof.Pivot
open Equiv Carrier
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q i j : V} {l u v t : List V}
  {x y z w b : Layer V k} {f : Perm (Layer V k)} {P : Layer V k → Prop}

theorem railTail (hs : (p :: q :: (v ++ i :: (u ++ j :: t))).Pairwise (· < ·))
    (hv : Scan y.val b.val v 0 0) (hu : Block y.val b.val u)
    (ht : Blank y.val t) (hz : Moved j i y z)
    (hp : p ∉ y.val) (hq : q ∉ y.val)
    (hm : Matched (p :: q :: (v ++ i :: (u ++ j :: t))) z w) :
    p ∉ z.val ∧ q ∉ z.val ∧ Blank z.val t ∧ Scan z.val w.val (v ++ i :: u) 0 0 ∧
      (t = [] → p ∈ w.val) ∧
      (∀ a s, t = a :: s → p ∉ w.val ∧ a ∈ w.val ∧ Blank w.val s) := by
  have ord := List.pairwise_cons.mp hs
  have ord' := List.pairwise_cons.mp ord.2
  have ov := (List.pairwise_append.mp ord'.2).2
  have oi := List.pairwise_cons.mp ov.1
  have ou := (List.pairwise_append.mp oi.2).2
  have oj := (List.pairwise_cons.mp ou.1).1
  have hpz := mt (hz.same (ord.1 j (by simp)).ne (ord.1 i (by simp)).ne).mpr hp
  have hqz := mt (hz.same (ord'.1 j (by simp)).ne (ord'.1 i (by simp)).ne).mpr hq
  have ev (a) (ha : a ∈ v) := hz.same (ov.2 a ha j (by simp)).ne (ov.2 a ha i (by simp)).ne
  have eu (a) (ha : a ∈ u) := hz.same (ou.2 a ha j (by simp)).ne (oi.1 a (by simp [ha])).ne'
  have et (a) (ha : a ∈ t) := hz.same (oj a ha).ne' (oi.1 a (by simp [ha])).ne'
  have bt : Blank z.val t := fun a ha => mt (et a ha).mpr (ht a ha)
  obtain ⟨a,h⟩ := hm
  obtain ⟨htail,hend⟩ := (cutTail hv hu ev eu bt hqz hz.absent
    (.inr ⟨hpz,hz.present⟩) h).2.2.1 hz.present
  obtain ⟨c,hc,d,hd,he⟩ := h
  have ha := bt.loss htail
  have hd' : d = 0 := by unfold Step at hc hd; grind
  subst d
  rw [← List.cons_append,← List.append_assoc] at he
  obtain ⟨e,he,g,hg,hg'⟩ := he.split
  have := htail.reverse.contract hg'.reverse (fun _ _ => Iff.rfl)
  have := hz.present
  have he' : e = 0 := by unfold Step at hg; grind
  subst e
  refine ⟨hpz,hqz,bt,he,hend,?_⟩
  rintro a s rfl
  obtain ⟨h₀,h₁,h₂⟩ := bt.afterOne htail
  exact ⟨by unfold Step at hc; grind,h₁,h₂⟩

theorem jumpAlong (hc : Closed f p (p :: q :: l) P)
    (plus : ∀ x z, Zig f p q l x z → P x → P z)
    (hl : ∀ a, a ∈ p :: q :: l) (hs : (p :: q :: l).Pairwise (· < ·))
    (hm : ∀ a, Matched (p :: q :: l) a (f a))
    (he : l = v ++ j :: t)
    (hx : P x) (ha : p ∉ x.val) (hp : p ∉ (f x).val) (hq : q ∉ (f x).val)
    (hj : j ∈ (f x).val) (ht : Blank (f x).val t)
    (hv : Scan (f x).val (f (f x)).val v 0 0)
    (hend : t = [] → p ∈ (f (f x)).val)
    (hstep : ∀ a s, t = a :: s → p ∉ (f (f x)).val ∧ a ∈ (f (f x)).val ∧
      Blank (f (f x)).val s)
    (hw : Moved p j (f x) w) : P w := by
  induction t generalizing x v j with
  | nil =>
    have top (a) : a ≤ j := by
      have h₁ : (p :: q :: v ++ [j]).Pairwise (· < ·) := by simpa [he] using hs
      have h₂ : a ∈ p :: q :: v ++ [j] := by simpa [he] using hl a
      rcases List.mem_append.mp h₂ with h | h
      · exact ((List.pairwise_append.mp h₁).2.2 a h j (by simp)).le
      · exact (List.mem_singleton.mp h).le
    have miss : j ∉ (f w).val := by
      have h := hm w
      rw [he] at h hs
      obtain ⟨s,a,ha,b,hb,ht⟩ := h
      obtain ⟨d,hd,e,he',hh⟩ := ht.split
      change e = s at hh
      obtain ⟨h₁,hs⟩ := List.pairwise_cons.mp hs
      obtain ⟨h₂,hs⟩ := List.pairwise_cons.mp hs
      have := hv.contract hd (fun a h => hw.same (h₁ a (by simp [h])).ne'
        ((List.pairwise_append.mp hs).2.2 a h j (by simp)).ne)
      have := hw.present
      have := hw.absent
      have := mt (hw.same (h₁ q (by simp)).ne' (h₂ j (by simp)).ne).mpr hq
      unfold Step at ha hb he'
      grind
    exact hc.pivot _ _ (Candidate.atTop ⟨ha,f x,f w,hm x,hm w,hw,miss⟩ top) (hend rfl) hx
  | cons a t ih =>
    obtain ⟨hb,hab,htb⟩ := hstep a t rfl
    have hay := ht a (by simp)
    obtain ⟨z,hz⟩ := newMove hay hj
    have pc : Piece (f x) (f (f x)) l j a :=
      ⟨v,[],t,he,hv,⟨hj,Finset.disjoint_left.mp ((hm (f x)).disjoint hl) hj⟩,
        Block.empty _ _,⟨hay,hab⟩,fun u hu => ht u (by simp [hu]),htb⟩
    obtain ⟨hr,hprev⟩ := zigBack hl hs hm ha hp hb pc hz
    have hmax (i) (hi : i ∈ (f x).val) : i ≤ j := by
      have h := hl i
      rw [he] at h
      have hs' := hs
      rw [he] at hs'
      have ho := (List.pairwise_append.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hs').2).2).2.2
      simp only [List.mem_cons,List.mem_append] at h
      by_cases hh : i ∈ v
      · exact (ho i hh j (by simp)).le
      have : i ∉ a :: t := fun h => ht i h hi
      grind
    have hzP := plus x z (.inr ⟨j,hr,by
      rintro i b ⟨_,_,_,_,_,_,_,_,h,_⟩; exact hmax i h.2.1⟩) hx
    have prev := hc.cycle _ _ (Perm.SameCycle.refl f z).symm_apply_right hzP
    have hs' := hs
    have hm' := hm z
    rw [he] at hs' hm'
    obtain ⟨hpz,hqz,htz,hvz,hend',hstep'⟩ := railTail (u := []) (j := a) hs'
      hv (Block.empty _ _) (fun u hu => ht u (by simp [hu])) hz hp hq hm'
    have hap : a ≠ p := by rintro rfl; exact hb hab
    have haj : a ≠ j := by rintro rfl; exact hay hj
    have hw' : Moved p a z w := by
      refine ⟨hpz,hz.present,fun u => ?_⟩
      rw [hw.2.2,hz.2.2]; grind
    apply ih (x := f.symm z) (v := v ++ j :: []) (j := a) (by simp [he]) prev hprev
    all_goals simp only [f.apply_symm_apply]
    all_goals first | assumption | exact hz.present

end KneserProof.Pivot

/-
The preceding sequence simulates a move directly to the first site. The
forcing argument needs an earlier idle site in the resulting word. If none
exists, removing the unused suffix leaves two scans with just one idle site
each, so the capacity-one carrier already handles every bit.
-/

namespace KneserProof.Pivot
open Equiv Carrier
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q i j : V} {l u v t : List V}
  {x y z w b : Layer V k} {f : Perm (Layer V k)} {P : Layer V k → Prop}

theorem flatPrefix (hn : (p :: q :: (v ++ i :: (u ++ j :: t))).Nodup)
    (hl : ∀ a, a ∈ p :: q :: (v ++ i :: (u ++ j :: t)))
    (hs : (p :: q :: (v ++ i :: (u ++ j :: t))).Pairwise (· < ·))
    (hx : Scan x.val y.val (q :: (v ++ i :: (u ++ j :: t))) 0 0)
    (hp : p ∉ x.val) (hq : q ∉ y.val)
    (hv : Scan y.val b.val v 0 0) (hi : Up y.val b.val i) (hu : Block y.val b.val u)
    (hj : Down y.val b.val j) (ht : Blank y.val t)
    (hw : Moved p i y w) (hz : Matched (p :: q :: (v ++ i :: (u ++ j :: t))) w z)
    (no : ∀ a, a < i → a ∉ w.val → a ∈ z.val) :
    energy x.val (p :: q :: (v ++ i :: (u ++ j :: t))) 1 = k := by
  have ord := List.pairwise_cons.mp hs
  have ord' := List.pairwise_cons.mp ord.2
  have ov := (List.pairwise_append.mp ord'.2).2
  have oi := List.pairwise_cons.mp ov.1
  have ev (a) (ha : a ∈ v) := hw.same (ord.1 a (by simp [ha])).ne' (ov.2 a ha i (by simp)).ne
  have eu (a) (ha : a ∈ u) := hw.same (ord.1 a (by simp [ha])).ne' (oi.1 a (by simp [ha])).ne'
  have et (a) (ha : a ∈ t) := hw.same (ord.1 a (by simp [ha])).ne' (oi.1 a (by simp [ha])).ne'
  have bt : Blank w.val t := fun a ha => mt (et a ha).mpr (ht a ha)
  have hjw := mt (hw.same (ord.1 j (by simp)).ne' (oi.1 j (by simp)).ne').mpr hj.1
  have hqw := mt (hw.same (ord.1 q (by simp)).ne' (ord'.1 i (by simp)).ne).mpr hq
  have hwv := (cutTail hv hu ev eu bt hqw hw.absent
    (.inl ⟨hw.present,hjw⟩) hz.choose_spec).2.2.2 hw.present
  have len := scanFull hwv (fun a ha => or_iff_not_imp_left.mpr (no a (ov.2 a ha i (by simp))))
  have bal := hwv.balance
  have eq : tally y.val v = tally w.val v := by
    unfold tally
    exact List.countP_congr (fun a ha => by simp [ev a ha])
  let m := q :: (v ++ i :: (u ++ [j]))
  have lm : m.length = 2 * tally y.val m + 1 := by
    have := hu.size
    simp [m,tallyCons,tallyAppend,hq,hi.1,hj.1,show tally y.val [] = 0 from rfl]
    omega
  have he : (p :: q :: (v ++ i :: (u ++ j :: t))) = p :: (m ++ t) := by simp [m]
  rw [he] at hn hl ⊢
  rw [show q :: (v ++ i :: (u ++ j :: t)) = m ++ t by simp [m]] at hx
  obtain ⟨s,hm,hs⟩ := hx.split
  obtain ⟨rfl,hxt⟩ := ht.revZero hs
  have hyy : Scan y.val (b.val.erase q) m 0 0 := by
    have hnot : q ∉ (v ++ i :: (u ++ [j])) ++ t := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    refine ⟨0,.inr (.inr ⟨hq,by simp,rfl,rfl⟩),?_⟩
    apply (hv.append (hu.wrap hi hj 0)).congrRight
    intro a ha
    have ne : a ≠ q := by rintro rfl; exact hnot (List.mem_append_left _ ha)
    simp [ne]
  have htally := hm.balance
  obtain ⟨hr,hg⟩ := doubleGain (r := 1) hm hyy (by omega)
  have count := (tallyTotal x.val hn hl).trans x.property
  rw [tallyCons,tallyAppend,if_neg hp,hxt.stats.1] at count
  have hrun : run x.val 1 0 (p :: (m ++ t)) = 0 := by
    simp [run,run_append,step,hp,hr,hxt.stats.2.1]
  rw [energy_eq hrun]
  simp [gain,gain_append,step,load,hp,hr,hg,hxt.stats.2.2]
  omega

theorem railAdvance (hc : Closed f p (p :: q :: l) P)
    (plus : ∀ x z, Zig f p q l x z → P x → P z)
    (hn : (p :: q :: l).Nodup) (hl : ∀ a, a ∈ p :: q :: l)
    (hs : (p :: q :: l).Pairwise (· < ·)) (hm : ∀ a, Matched (p :: q :: l) a (f a))
    (hz : P z) (h : Rail f p l x i z)
    (nonflat : energy x.val (p :: q :: l) 1 ≠ k) :
    ∃ w, P w ∧ Advance f p x w ∧ ∀ a ∈ [p], a ∈ x.val ∨ a ∈ w.val := by
  obtain ⟨ha,hp,hb,_,_,_,j,pc,hz',_⟩ := h
  have hp' := (zigBack hl hs hm ha hp hb pc hz').2
  obtain ⟨v,u,t,rfl,hv,hi,hu,hj,ht,_⟩ := pc
  obtain ⟨s,g,hg,h⟩ := hm x
  have he : s = 0 ∧ g = 0 := by unfold Step at hg; grind
  obtain ⟨rfl,rfl⟩ := he
  have hq : q ∉ (f x).val := by obtain ⟨_,a,_⟩ := h; unfold Step at a; grind
  obtain ⟨w,hw⟩ := newMove hp hi.1
  have before : ∃ a, a < i ∧ a ∉ w.val ∧ a ∉ (f w).val := by
    by_contra! h'
    exact nonflat (flatPrefix hn hl hs h ha hq hv hi hu hj ht hw (hm w) h')
  obtain ⟨hpz,hqz,htz,hvz,hend,hstep⟩ := railTail hs hv hu ht hz' hp hq (hm z)
  have hw' : Moved p j z w := by
    refine ⟨hpz,hz'.present,fun a => ?_⟩
    have := hz'.1
    rw [hw.2.2,hz'.2.2]; grind
  have hwP : P w := by
    apply jumpAlong (v := v ++ i :: u) (j := j) (t := t) hc plus hl hs hm (by simp)
      (hc.cycle _ _ (Perm.SameCycle.refl f z).symm_apply_right hz) hp'
    all_goals simp only [f.apply_symm_apply]
    all_goals first | assumption | exact hz'.present
  exact ⟨w,hwP,⟨fun h => (h.elim ha hp).elim,.inr hw.present,.inr ⟨i,hw,before⟩⟩,
    by simp [hw.present]⟩

end KneserProof.Pivot

/-
Run the forcing argument inside one connected component. Every occupied or
covered first site permits a factor step. At an idle site use a ready pivot
or the sequence through the unused suffix. Unless the component contains a
flat word these steps force alternation at every site, contradicting the gap.
The adjacent token swaps then give a common representative for all components.
-/

namespace KneserProof.Pivot
open Equiv Carrier
variable {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ} {p q i : V} {l : List V}
  {x z : Layer V k} {f : Perm (Layer V k)} {P : Layer V k → Prop}

theorem railExists (hl : ∀ a, a ∈ p :: q :: l) (hs : (p :: q :: l).Pairwise (· < ·))
    (hm : ∀ a, Matched (p :: q :: l) a (f a)) (hk : 0 < k)
    (hx : p ∉ x.val) (hy : p ∉ (f x).val) (hb : p ∉ (f (f x)).val) :
    ∃ z i, Rail f p l x i z ∧ Zig f p q l x z := by
  classical
  have hq : q ∉ (f x).val := by
    obtain ⟨_,_,a,_,b,_⟩ := hm x
    unfold Step at a b; grind
  obtain ⟨s,d,hd,e,he,h⟩ := hm (f x)
  have hh : s = 0 ∧ e = 0 := by unfold Step at hd he; grind
  obtain ⟨rfl,rfl⟩ := hh
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (f x).val.card by rw [(f x).property]; exact hk)
  have hil : i ∈ l := by have := hl i; simp at this; grind
  obtain ⟨v,j,u,a,t,he,hv,hj,hu,ha,ht,ht'⟩ := endBlock h ⟨i,hil,hi⟩
  obtain ⟨z,hz⟩ := newMove ha.1 hj.1
  have rail := (zigBack hl hs hm hx hy hb ⟨v,u,t,he,hv,hj,hu,ha,ht,ht'⟩ hz).1
  let s := Finset.univ.filter (fun i => ∃ w, Rail f p l x i w)
  have pos : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,rail⟩⟩
  obtain ⟨w,hw⟩ := (Finset.mem_filter.mp (s.max'_mem pos)).2
  exact ⟨w,_,hw,.inr ⟨_,hw,fun a b h => s.le_max' a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,h⟩)⟩⟩

theorem zigFlat (hc : Closed f p (p :: q :: l) P) (hne : ∃ x, P x)
    (plus : ∀ x z, Zig f p q l x z → P x → P z)
    (hn : (p :: q :: l).Nodup) (hl : ∀ a, a ∈ p :: q :: l)
    (hs : (p :: q :: l).Pairwise (· < ·)) (hk : 0 < k) (hlen : 2*k ≤ l.length)
    (hm : ∀ x, Matched (p :: q :: l) x (f x)) :
    ∃ x, P x ∧ p ∉ x.val ∧ p ∉ (f x).val ∧ energy x.val (p :: q :: l) 1 = k := by
  by_contra! hh
  refine noDrive hn hl hs hm (by simp; omega) ⟨P,hne,?_⟩
  intro x hx
  by_cases he : p ∈ x.val ∨ p ∈ (f x).val
  · exact ⟨f x,hc.cycle x _ (Perm.SameCycle.refl _ _).apply_right hx,
      ⟨fun _ => rfl,he,.inl rfl⟩,by simpa using he⟩
  push Not at he
  by_cases hp : p ∈ (f (f x)).val
  · obtain ⟨_,_,ht⟩ := candidateExists hn hl hk hlen (hm x) he.1 he.2
    obtain ⟨i,z,hz⟩ := lastExists ht
    have hsel := hz.ready hn hl hs (by simp; omega) (hm x) (hm (f x)) hp
    have hj := earlierIdle hn hl hs (by simp; omega) hz (hm x) (hm (f x)) hp (hm z)
    obtain ⟨_,y,_,hy,_,hmove,_⟩ := hz.1
    cases (hm x).unique hl hy
    have hmark := hsel.mark.2
    exact ⟨z,hc.pivot _ _ hsel hp hx,⟨fun h => (h.elim he.1 he.2).elim,.inr hmark,
      .inr ⟨i,hmove,hj⟩⟩,by simp [hmark]⟩
  obtain ⟨z,i,hz,h⟩ := railExists hl hs hm hk he.1 he.2 hp
  exact railAdvance hc plus hn hl hs hm (plus x z h hx) hz (hh x hx he.1 he.2)

theorem zigSpan (hn : (p :: q :: l).Nodup) (hl : ∀ a, a ∈ p :: q :: l)
    (hs : (p :: q :: l).Pairwise (· < ·)) (hk : 0 < k) (hlen : 2*k ≤ l.length)
    (hm : ∀ x, Matched (p :: q :: l) x (f x)) (R : Layer V k → Layer V k → Prop)
    (hr : Equivalence R) (hf : ∀ x y, f.SameCycle x y → R x y)
    (he : ∀ x y, Zig f p q l x y → R x y) : ∀ x y, R x y := by
  have read (a) : Reads (p :: q :: l) (R a) (target (p :: q :: l).length k) := by
    have c : Closed f p (p :: q :: l) (R a) :=
      ⟨fun x y h h' => hr.trans h' (hf x y h),
        fun x z h g hx => hr.trans hx (he x z (.inl ⟨h,g⟩))⟩
    obtain ⟨x,hx,h₁,h₂,h₃⟩ := zigFlat c ⟨a,hr.refl _⟩
      (fun x z h hx => hr.trans hx (he x z h)) hn hl hs hk hlen hm
    exact c.flat hn hl hs hm hx h₁ h₂ h₃
  intro a b
  obtain ⟨x,hx,he⟩ := read a
  obtain ⟨y,hy,hf⟩ := read b
  cases bits_unique hl (he.trans hf.symm)
  exact hr.trans hx (hr.symm hy)

end KneserProof.Pivot

namespace KneserProof.Pivot
open Equiv
variable {V : Type*} [LinearOrder V] {k : ℕ} {p q i j : V} {l : List V}
  {x y z w b : Layer V k} {f : Perm (Layer V k)}

theorem Zig.start (h : Zig f p q l x z) (hl : ∀ a, a ∈ p :: q :: l)
    (hm : ∀ a, Matched (p :: q :: l) a (f a)) : p ∉ x.val ∧ p ∉ (f x).val := by
  rcases h with ⟨⟨_,⟨⟨ha,_,_,h,_,m,_⟩,_⟩,_⟩,_⟩ | ⟨_,h,_⟩
  · cases (hm x).unique hl h
    exact ⟨ha,m.1⟩
  · exact ⟨h.1,h.2.1⟩

theorem Zig.source (hl : ∀ a, a ∈ p :: q :: l)
    (h : Zig f p q l x z) (g : Zig f p q l y z) : x = y := by
  rcases h with ⟨h,_⟩ | ⟨i,h,_⟩ <;> rcases g with ⟨g,_⟩ | ⟨m,g,_⟩
  · exact h.source hl g
  · exact (g.2.2.2.1 h.mark.2).elim
  · exact (h.2.2.2.1 g.mark.2).elim
  obtain ⟨_,_,_,_,_,_,j,_,a,ha,_,hi,hi',hmax,_⟩ := h
  obtain ⟨_,_,_,_,_,_,n,_,b,hb,_,hm,hm',gmax,_⟩ := g
  have le (t) (ht : t ∈ z.val) : t ≤ j := by
    rcases (a.2.2 t).mp ht with rfl | ⟨h,_⟩
    · exact le_rfl
    · exact (ha _ h).le
  have ge (t) (ht : t ∈ z.val) : t ≤ n := by
    rcases (b.2.2 t).mp ht with rfl | ⟨h,_⟩
    · exact le_rfl
    · exact (hb _ h).le
  have := le_antisymm (le _ b.present) (ge _ a.present)
  subst n
  have := le_antisymm (hmax m hm b.absent hm') (gmax i hi a.absent hi')
  subst m
  exact f.injective (a.source b)

theorem Zig.target (hl : ∀ a, a ∈ p :: q :: l)
    (h : Zig f p q l x y) (g : Zig f p q l x z) : y = z := by
  rcases h with ⟨h,hp⟩ | ⟨i,h,hi⟩ <;> rcases g with ⟨g,gp⟩ | ⟨m,g,gm⟩
  · exact h.target hl g
  · exact (g.2.2.1 hp).elim
  · exact (h.2.2.1 gp).elim
  have := le_antisymm (hi _ _ g) (gm _ _ h)
  subst m
  obtain ⟨_,_,_,_,_,_,j,⟨_,_,_,_,_,_,_,hj,_⟩,a,_,ha,_⟩ := h
  obtain ⟨_,_,_,_,_,_,n,⟨_,_,_,_,_,_,_,hn,_⟩,b,_,hb,_⟩ := g
  have := le_antisymm (ha _ hn.2) (hb _ hj.2)
  subst n
  exact a.target b

theorem Zig.pair (hl : ∀ a, a ∈ p :: q :: l)
    (hm : ∀ a, Matched (p :: q :: l) a (f a)) (h : Zig f p q l x y) :
    Disjoint x.val y.val ∧ Disjoint (f x).val (f y).val := by
  rcases h with ⟨⟨i,⟨⟨hp,a,b,ha,hb,m,hi⟩,_⟩,_⟩,_⟩ | ⟨_,h,_⟩
  · cases (hm x).unique hl ha
    cases (hm y).unique hl hb
    constructor
    · apply Finset.disjoint_left.mpr
      intro t ht hy
      rcases (m.2.2 t).mp hy with rfl | ⟨h,_⟩
      · exact hp ht
      · exact Finset.disjoint_left.mp (ha.disjoint hl) ht h
    · apply Finset.disjoint_left.mpr
      intro t ht hy
      by_cases he : t = i
      · exact hi (he ▸ hy)
      exact Finset.disjoint_left.mp (hb.disjoint hl) ((m.2.2 t).mpr (.inr ⟨ht,he⟩)) hy
  · exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem Zig.skip (hl : ∀ a, a ∈ p :: q :: l)
    (hm : ∀ a, Matched (p :: q :: l) a (f a)) (h : Zig f p q l x y)
    (g : Zig f p q l y z) : Disjoint (f x).val z.val := by
  have hp := g.start hl hm
  have dis := (h.pair hl hm).2
  have hx := (h.start hl hm).2
  rcases h with ⟨h,_⟩ | ⟨_,⟨_,_,_,_,_,_,j,_,_,hj,_,_,_,_,next⟩,_⟩
  · exact (hp.1 h.mark.2).elim
  obtain ⟨a,ha,hle⟩ := next hp.2
  apply Finset.disjoint_left.mpr
  intro t ht hz
  have hh := Finset.disjoint_left.mp dis ht
  rcases g with ⟨⟨_,⟨⟨_,_,_,h,_,m,_⟩,_⟩,_⟩,_⟩ | ⟨_,⟨_,_,_,_,_,_,i,_,m,hi,_⟩,_⟩
  · cases (hm y).unique hl h
    exact hh (((m.2.2 t).mp hz).resolve_left (by rintro rfl; exact hx ht)).1
  · have ne := ((hj t ht).trans (hle.trans (hi a ha))).ne
    exact hh (((m.2.2 t).mp hz).resolve_left ne).1

def level {n : ℕ} (f : Perm (Layer (Fin n) k)) (p : Fin n) (hk : 0 < k)
    (x : Layer (Fin n) k) : ℕ :=
  if p ∈ x.val ∨ p ∈ (f x).val then n
  else ((f x).val.max' (Finset.card_pos.mp (by rw [(f x).property]; exact hk))).val

theorem Zig.rise {n : ℕ} {f : Perm (Layer (Fin n) k)} {p q : Fin n} {l : List (Fin n)}
    (hl : ∀ a, a ∈ p :: q :: l) (hm : ∀ a, Matched (p :: q :: l) a (f a))
    (hk : 0 < k) {x z} (h : Zig f p q l x z) : level f p hk x < level f p hk z := by
  obtain ⟨ha,hb⟩ := h.start hl hm
  rw [level,if_neg (not_or.mpr ⟨ha,hb⟩),level]
  split
  · exact Fin.isLt _
  next hh =>
    push Not at hh
    rcases h with ⟨h,_⟩ | ⟨_,⟨_,_,_,_,_,_,j,_,_,hj,_,_,_,_,next⟩,_⟩
    · exact (hh.1 h.mark.2).elim
    obtain ⟨a,ha',hlt⟩ := next hh.2
    exact Fin.lt_def.mp (((hj _ ((f x).val.max'_mem _)).trans hlt).trans_le
      ((f z).val.le_max' a ha'))

end KneserProof.Pivot

namespace KneserProof.Pivot
open SimpleGraph Equiv

theorem zigHamilton {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k+2 ≤ n)
    (G : SimpleGraph (Layer (Fin n) k)) (card : 3 ≤ Fintype.card (Layer (Fin n) k))
    (adj : ∀ x y, Disjoint x.val y.val → G.Adj x y) : G.IsHamiltonian := by
  classical
  have nd := List.nodup_finRange n
  have hl : ∀ a, a ∈ List.finRange n := by simp
  have hs := List.pairwise_lt_finRange n
  have len : (List.finRange n).length = n := by simp
  obtain ⟨f,hm,hd,ht⟩ := factorExists nd hl hk (by omega)
  match he : List.finRange n with
  | [] => simp [he] at len; omega
  | [_] => simp [he] at len; omega
  | p :: q :: l =>
    rw [he] at nd hl hs len hm
    let R := Zig f p q l
    let es := Finset.univ.filter fun e : Layer (Fin n) k × Layer (Fin n) k => R e.1 e.2
    have mem (e : Layer (Fin n) k × Layer (Fin n) k) : e ∈ es ↔ R e.1 e.2 := by simp [es]
    have pairs (x y) (h : R x y) : G.Adj x y ∧ G.Adj (f x) (f y) :=
      ⟨adj _ _ (Zig.pair hl hm h).1,adj _ _ (Zig.pair hl hm h).2⟩
    refine zigTree G f ht R (level f p hk) (fun _ _ h => Zig.rise hl hm hk h)
      (fun _ _ _ => Zig.source hl) (fun _ _ _ => Zig.target hl) pairs
      (fun _ _ _ h g => adj _ _ (Zig.skip hl hm h g)) card es
      (fun e h => (mem e).mp h) f (fun x => adj _ _ (hd x))
      (fun _ => (Perm.SameCycle.refl _ _).apply_right) ?_ ?_
    · intro E hE hf he'
      apply zigSpan nd hl hs hk (by simp at len; omega) hm E hE hf
      exact fun x y h => he' (x,y) ((mem _).mpr h)
    · intro e h
      exact ⟨.inl rfl,e.1,⟨.inl rfl,.inl rfl⟩,(pairs _ _ ((mem _).mp h)).1⟩

end KneserProof.Pivot

theorem OMA.solution : type_of% @OMA.S_oeis_a354568.main := by
  intro n k hk hn he
  by_cases h : k ≤ 2
  · exact KneserProof.smallOrDense n k hk hn he (.inl h)
  by_cases ho : n = 2*k+1
  · subst n
    exact KneserProof.Odd.hamiltonian k (by omega)
  exact KneserProof.Pivot.zigHamilton hk (by omega) _
    (KneserProof.vertexLower hk hn) (fun a b => (KneserProof.adjacent hk a b).mpr)
