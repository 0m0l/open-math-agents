import OMAStatements.S_mo_123918

/-!
# Regular completion and the 13-vertex fractional-coloring obstruction
Credit: @Oceanswave

Finite weighted families of independent sets push forward to fractional
colorings, even when several indices give the same set. This permits both
restriction along graph homomorphisms and a cyclic orbit construction.
-/
namespace OMA.R_mo_123918_R1

open OMA.S_mo_123918
open scoped BigOperators

private lemma pool {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (t : ℝ) (G : SimpleGraph V) (A : I → Finset V) (u : I → ℝ)
    (pos : ∀ i, 0 ≤ u i) (ind : ∀ i, u i ≠ 0 → G.IsIndepSet (A i))
    (cov : ∀ v, t ≤ ∑ i ∈ Finset.univ.filter (fun i => v ∈ A i), u i) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S = ∑ i, u i) ∧
      (∀ S, w S ≠ 0 → G.IsIndepSet S) ∧
      ∀ v, t ≤ ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), w S := by
  classical
  let w (S : Finset V) := ∑ i, if A i = S then u i else 0
  have eval (P : Finset V → Prop) [DecidablePred P] :
      ∑ S ∈ Finset.univ.filter P, w S = ∑ i ∈ Finset.univ.filter (fun i => P (A i)), u i := by
    unfold w
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp
  refine ⟨w,fun S => Finset.sum_nonneg (fun i _ => ?_),?_,?_,fun v =>
    (cov v).trans_eq (eval (fun S => v ∈ S)).symm⟩
  · split <;> simp [pos]
  · simpa using eval (fun _ => True)
  · intro S hs
    by_contra h
    apply hs
    apply Finset.sum_eq_zero
    intro i _
    split
    next hi =>
      by_contra hu
      exact h (hi ▸ ind i hu)
    next => rfl

private lemma family {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) (A : I → Finset V) (u : I → ℝ)
    (pos : ∀ i, 0 ≤ u i) (ind : ∀ i, u i ≠ 0 → G.IsIndepSet (A i))
    (cov : ∀ v, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => v ∈ A i), u i) :
    ∃ w, IsFractionalColoring G w ∧ ∑ S, w S = ∑ i, u i := by
  obtain ⟨w,hp,hs,hi,hc⟩ := pool 1 G A u pos ind cov
  exact ⟨w,⟨hp,hi,hc⟩,hs⟩

private lemma totalLower {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ)
    (alpha : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ a)
    (w : Finset (Fin n) → ℝ) (hw : IsFractionalColoring G w) :
    (n : ℝ) ≤ a * ∑ S, w S := by
  classical
  calc
    (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ v, ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), w S :=
      Finset.sum_le_sum fun v _ => hw.cover v
    _ = ∑ S, (S.card : ℝ) * w S := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      simp
    _ ≤ ∑ S, (a : ℝ) * w S := by
      apply Finset.sum_le_sum
      intro S _
      by_cases h : w S = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast alpha S (hw.indep S h)) (hw.nonneg S)
    _ = _ := (Finset.mul_sum ..).symm

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private lemma example13 : ∃ (G : SimpleGraph (Fin 13)) (_ : DecidableRel G.Adj),
    G.CliqueFree 3 ∧ G.maxDegree ≤ 4 ∧ fractionalChromaticNumber G = 13 / 4 := by
  let jump (a b : Fin 13) := b.val = a.val+1 ∨ b.val = a.val+5 ∨ b.val = a.val+8 ∨ b.val = a.val+12
  let G := SimpleGraph.fromRel jump
  let dj : DecidableRel jump := fun x y => by dsimp [jump]; infer_instance
  let dg : DecidableRel G.Adj := inferInstanceAs (DecidableRel (SimpleGraph.fromRel jump).Adj)
  have tri : ∀ a b c : Fin 13, G.Adj a b → G.Adj a c → ¬G.Adj b c := by decide
  have deg : ∀ a : Fin 13, (Finset.univ.filter (G.Adj a)).card = 4 := by decide
  let A (i : Fin 13) : Finset (Fin 13) := {i,i+2,i+4,i+6}
  have ai : ∀ i x y : Fin 13, x ∈ A i → y ∈ A i → ¬G.Adj x y := by decide
  have ac : ∀ x : Fin 13, (Finset.univ.filter (fun i => x ∈ A i)).card = 4 := by decide
  refine ⟨G,inferInstance,?_,?_,?_⟩
  · intro S hS
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact tri a b c ab ac bc
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    exact (show G.degree v = 4 by simpa [← G.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter] using deg v).le
  · have alpha (S : Finset (Fin 13)) (hi : G.IsIndepSet S) : S.card ≤ 4 := by
      by_contra! h
      obtain ⟨T,ts,tc⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
      let e := T.orderEmbOfFin tc
      have separated (i j : Fin 5) (hij : i < j) :
          (e i).val < (e j).val ∧ ¬jump (e i) (e j) := by
        have lt := e.strictMono hij
        refine ⟨lt,fun hj => ?_⟩
        have mem (k : Fin 5) : e k ∈ S := ts (T.orderEmbOfFin_mem tc k)
        exact (G.isIndepSet_iff.mp hi) (mem i) (mem j) lt.ne ⟨lt.ne,Or.inl hj⟩
      have p01 := separated 0 1 (by decide)
      have p02 := separated 0 2 (by decide)
      have p03 := separated 0 3 (by decide)
      have p04 := separated 0 4 (by decide)
      have p12 := separated 1 2 (by decide)
      have p13 := separated 1 3 (by decide)
      have p14 := separated 1 4 (by decide)
      have p23 := separated 2 3 (by decide)
      have p24 := separated 2 4 (by decide)
      have p34 := separated 3 4 (by decide)
      have top := (e 4).isLt
      dsimp only [jump] at p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
      omega
    obtain ⟨w,hw,sum⟩ := family G A (fun _ => 1/4) (by norm_num) (fun i _ =>
      G.isIndepSet_iff.mpr fun x hx y hy _ => ai i x y hx hy) (fun v => by simp [ac])
    let C : Set ℝ := {t | ∃ w, IsFractionalColoring G w ∧ ∑ S, w S = t}
    change sInf C = 13 / 4
    have wt : ∑ S, w S = 13/4 := by rw [sum]; norm_num
    apply le_antisymm
    · apply csInf_le (s := C) _ ⟨w,hw,wt⟩
      exact ⟨0,fun _ ⟨v,hv,h⟩ => h ▸ Finset.sum_nonneg (fun S _ => hv.nonneg S)⟩
    · apply le_csInf (s := C) ⟨_,w,hw,rfl⟩
      rintro t ⟨v,hv,rfl⟩
      have := totalLower G 4 alpha v hv
      norm_num at this ⊢
      linarith



private lemma bump {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) :
    ∃ (H : SimpleGraph (V × Bool)) (_ : DecidableRel H.Adj),
      H.CliqueFree 3 ∧ (∀ p, H.degree p = if G.degree p.1 < 4 then G.degree p.1 + 1 else G.degree p.1) ∧
      Nonempty (G →g H) := by
  let H : SimpleGraph (V × Bool) := {
    Adj := fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < 4)
    symm := by
      constructor
      rintro x y (⟨h,e⟩ | ⟨h,e,d⟩)
      · exact Or.inl ⟨h.symm,e.symm⟩
      · exact Or.inr ⟨h.symm,e.symm,h ▸ d⟩
    loopless := ⟨by simp⟩ }
  let _ : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable
    ((x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < 4)))
  refine ⟨H,inferInstance,?_,?_,⟨⟨fun x => (x,false),fun h => Or.inl ⟨rfl,h⟩⟩⟩⟩
  · intro S h
    obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    have tri (a b c : V) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
      ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    cases i <;> cases j <;> cases k <;> simp [H] at ab ac bc <;> grind [SimpleGraph.irrefl]
  · rintro ⟨v,b⟩
    let N := (G.neighborFinset v).image (fun u => (u,b))
    have cardN : N.card = G.degree v :=
      (Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)).trans (G.card_neighborFinset_eq_degree v)
    have absent : (v,!b) ∉ N := by simp [N]
    have neigh : H.neighborFinset (v,b) =
        if G.degree v < 4 then insert (v,!b) N else N := by
      ext ⟨u,c⟩
      by_cases small : G.degree v < 4 <;> cases b <;> cases c <;>
        simp [H,N,small,eq_comm]
    rw [← H.card_neighborFinset_eq_degree,neigh]
    split <;> simp [cardN,absent]

private lemma completeRegular (r : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 4) → (∀ v, 4 ≤ G.degree v + r) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.CliqueFree 3 ∧ (∀ w, H.degree w = 4) ∧ Nonempty (G →g H) := by
  induction r with
  | zero =>
    intro V _ _ G _ ht hi lo
    exact ⟨V,inferInstance,inferInstance,G,inferInstance,ht,
      fun v => le_antisymm (hi v) (by simpa using lo v),⟨SimpleGraph.Hom.id⟩⟩
  | succ r ih =>
    intro V _ _ G _ ht hi lo
    obtain ⟨H,dH,hH,degs,⟨f⟩⟩ := bump G ht
    let _ := dH
    obtain ⟨W,fw,dw,K,dk,tk,degk,⟨g⟩⟩ := ih _ H hH (fun p => by
      rw [degs]; have := hi p.1; split <;> omega) (fun p => by
      rw [degs]; have := lo p.1; split <;> omega)
    exact ⟨W,fw,dw,K,dk,tk,degk,⟨g.comp f⟩⟩




private lemma total_product {I : Type} [Fintype I] [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    (p : ∀ i, K i → ℝ) :
    (∑ f : (i : I) → K i, ∏ i, p i (f i)) = ∏ i, ∑ a, p i a := by
  classical
  simpa using (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (K i))) p).symm

private lemma marginal {I : Type} [Fintype I] [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    (p : ∀ i, K i → ℝ) (unit : ∀ i, ∑ a, p i a = 1) (c : I)
    (P : K c → Prop) [DecidablePred P] :
    ∑ f : (i : I) → K i, (if P (f c) then ∏ i, p i (f i) else 0) =
      ∑ a ∈ Finset.univ.filter P, p c a := by
  classical
  let q := Function.update p c (fun a => if P a then p c a else 0)
  have same {i : I} (h : i ≠ c) : q i = p i := Function.update_of_ne h ..
  have rest (f : (i : I) → K i) : ∏ i ∈ Finset.univ.erase c, q i (f i) =
      ∏ i ∈ Finset.univ.erase c, p i (f i) :=
    Finset.prod_congr rfl fun i hi => congrFun (same (Finset.mem_erase.mp hi).1) _
  calc
    _ = ∑ f : (i : I) → K i, ∏ i, q i (f i) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p i (f i)) (Finset.mem_univ c),
        ← Finset.mul_prod_erase Finset.univ (fun i => q i (f i)) (Finset.mem_univ c),rest]
      by_cases h : P (f c) <;> simp [q,h]
    _ = _ := by
      rw [total_product,← Finset.mul_prod_erase Finset.univ (fun i => ∑ a, q i a) (Finset.mem_univ c)]
      have hrest : ∏ i ∈ Finset.univ.erase c, (∑ a, q i a) = 1 :=
        Finset.prod_eq_one fun i hi => by rw [same (Finset.mem_erase.mp hi).1,unit]
      simp [hrest,q,Finset.sum_filter]

private lemma component_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj]
    (v : c) : c.toSimpleGraph.degree v = G.degree v.val := by
  classical
  let e : {w : c // c.toSimpleGraph.Adj v w} ≃ {w : V // G.Adj v.val w} :=
    { toFun := fun w => ⟨w.val.val,w.property⟩
      invFun := fun w => ⟨⟨w.val,(c.mem_supp_congr_adj w.property).mp v.property⟩,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← c.toSimpleGraph.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

private lemma component_laws {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tri : G.CliqueFree 3) (reg : ∀ v, G.degree v = 4)
    (connectedLaw : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → H.CliqueFree 3 → (∀ w, H.degree w = 4) →
      ∃ p : Finset W → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S = 1) ∧
        (∀ S, p S ≠ 0 → H.IsIndepSet S) ∧
        ∀ w, 4/13 ≤ ∑ S ∈ Finset.univ.filter (fun S => w ∈ S), p S) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Finset V) (u : I → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ (∀ i, u i ≠ 0 → G.IsIndepSet (A i)) ∧
      ∀ v, 4/13 ≤ ∑ i ∈ Finset.univ.filter (fun i => v ∈ A i), u i := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  have laws (c : G.ConnectedComponent) := connectedLaw c c.toSimpleGraph c.connected_toSimpleGraph
    (by intro S hs
        obtain ⟨a,b,d,ab,ad,bd,_⟩ := SimpleGraph.is3Clique_iff.mp hs
        exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr
          (show G.Adj a.val b.val ∧ G.Adj a.val d.val ∧ G.Adj b.val d.val from ⟨ab,ad,bd⟩)))
    (fun v => (component_degree G c v).trans (reg _))
  choose p pos unit ind cov using laws
  let I := (c : G.ConnectedComponent) → Finset c
  let A (f : I) := Finset.univ.filter (fun v : V =>
    ∃ (c : G.ConnectedComponent) (h : v ∈ c.supp), (⟨v,h⟩ : c) ∈ f c)
  let u (f : I) := ∏ c, p c (f c)
  have mem (f : I) (c : G.ConnectedComponent) (v : V) (hv : v ∈ c.supp) :
      v ∈ A f ↔ (⟨v,hv⟩ : c) ∈ f c := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_,fun h => ⟨c,hv,h⟩⟩
    rintro ⟨d,hd,h⟩
    have : d = c := ((d.mem_supp_iff v).mp hd).symm.trans ((c.mem_supp_iff v).mp hv)
    cases this
    exact h
  refine ⟨I,inferInstance,A,u,fun f => Finset.prod_nonneg (fun c _ => pos c _),?_,?_,?_⟩
  · change (∑ f : I, ∏ c, p c (f c)) = 1
    rw [total_product]
    simp [unit]
  · intro f hf a ha b hb _ ab
    let c := G.connectedComponentMk a
    have ac : a ∈ c.supp := rfl
    have bc : b ∈ c.supp := (c.mem_supp_congr_adj ab).mp ac
    have pc : p c (f c) ≠ 0 := fun h => hf (Finset.prod_eq_zero (Finset.mem_univ c) h)
    exact (ind c (f c) pc) ((mem f c a ac).mp ha) ((mem f c b bc).mp hb)
      (fun h => ab.ne (congrArg Subtype.val h)) ab
  · intro v
    let c := G.connectedComponentMk v
    have vc : v ∈ c.supp := rfl
    apply (cov c ⟨v,vc⟩).trans_eq
    rw [← marginal p unit c (fun S => (⟨v,vc⟩ : c) ∈ S), Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ => by simp only [mem f c v vc,u]

/-- The square-free case. The weights describe a random independent set with
marginal probability at least four thirteenths at each vertex. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.Connected → G.CliqueFree 3 → (∀ v, G.degree v = 4) → ¬G.Colorable 3 →
  (¬∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S = 1) ∧
    (∀ S, p S ≠ 0 → G.IsIndepSet S) ∧
    ∀ v, 4/13 ≤ ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), p S

/-- Delete a square and sample an exterior independent set together with a
choice of one of its two opposite pairs. Each exterior vertex must be sampled
sufficiently often. Each corner must be on the chosen side with all its
exterior neighbors absent sufficiently often. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.CliqueFree 3 → (∀ v, G.degree v = 4) → ¬G.Colorable 3 →
    ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    let corners : Finset V := {a,b,c,d}
    let side (choice : Bool) : Finset V := if choice then {a,c} else {b,d}
    ∃ p : Bool × Finset V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, p i ≠ 0 → Disjoint i.2 corners ∧ G.IsIndepSet i.2) ∧
      (∀ v ∉ corners, 4/13 ≤ ∑ i ∈ Finset.univ.filter (fun i : Bool × Finset V => v ∈ i.2), p i) ∧
      ∀ v ∈ corners, 4/13 ≤ ∑ i ∈ Finset.univ.filter (fun i : Bool × Finset V =>
        v ∈ side i.1 ∧ ∀ u ∈ i.2, ¬G.Adj v u), p i

theorem main : H1 → H2 → type_of% @OMA.S_mo_123918.main := by
  classical
  intro base squares
  have connected_law (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (con : G.Connected) (tri : G.CliqueFree 3)
      (reg : ∀ v, G.degree v = 4) :
      ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S = 1) ∧
        (∀ S, p S ≠ 0 → G.IsIndepSet S) ∧
        ∀ v, 4/13 ≤ ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), p S := by
    classical
    by_cases col : G.Colorable 3
    · obtain ⟨f⟩ := col
      let cls (i : Fin 3) := Finset.univ.filter (fun v => f v = i)
      obtain ⟨p,hp,hs,hi,hc⟩ := pool (4/13) G cls (fun _ => 1/3) (by norm_num) (fun i _ =>
        G.isIndepSet_iff.mpr (by
          intro v hv w hw _ vw
          exact f.valid vw ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm))) (fun v => by
            have h : Finset.univ.filter (fun i => v ∈ cls i) = {f v} := by ext; simp [cls,eq_comm]
            rw [h]; norm_num)
      exact ⟨p,hp,by rw [hs]; norm_num,hi,hc⟩
    by_cases square : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    swap
    · exact base V G con tri reg col square
    obtain ⟨a,b,c,d,ac,bd,ab,bc,cd,da⟩ := square
    let side (j : Bool) : Finset V := if j then {a,c} else {b,d}
    let corners : Finset V := {a,b,c,d}
    obtain ⟨p,pos,unit,ind,outside,inside⟩ := squares V G con tri reg col a b c d ac bd ab bc cd da
    let add (i : Bool × Finset V) := (side i.1).filter (fun v => ∀ u ∈ i.2, ¬G.Adj v u)
    let A (i : Bool × Finset V) := i.2 ∪ add i
    have nac : ¬G.Adj a c := fun e => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,e,bc⟩)
    have nbd : ¬G.Adj b d := fun e => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨bc,e,cd⟩)
    have sideInd (j : Bool) : G.IsIndepSet (side j) := by
      intro x hx y hy _ e
      cases j <;> simp [side] at hx hy <;> rcases hx with rfl|rfl <;>
        rcases hy with rfl|rfl <;> grind [SimpleGraph.adj_symm]
    have independent (i) (nz : p i ≠ 0) : G.IsIndepSet (A i) := by
      intro x hx y hy xy e
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · exact (ind i nz).2 hx hy xy e
      · exact (Finset.mem_filter.mp hy).2 x hx e.symm
      · exact (Finset.mem_filter.mp hx).2 y hy e
      · exact sideInd i.1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 xy e
    have cover (v : V) : 4/13 ≤ ∑ i ∈ Finset.univ.filter (fun i => v ∈ A i), p i := by
      by_cases h : v ∈ corners
      · apply (inside v h).trans
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => pos i)
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_union_right _ (Finset.mem_filter.mpr (Finset.mem_filter.mp hi).2)⟩
      · apply (outside v h).trans
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => pos i)
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_filter.mp hi).2⟩
    obtain ⟨w,hp,hs,hi,hc⟩ := pool (4/13) G A p pos independent cover
    exact ⟨w,hp,hs.trans unit,hi,hc⟩
  have upper (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
      (maxDeg : G.maxDegree ≤ 4) : fractionalChromaticNumber G ≤ 13/4 := by
    obtain ⟨W,fw,dw,H,dh,ht,reg,⟨f⟩⟩ := completeRegular 4 _ G tri
      (fun v => (G.degree_le_maxDegree v).trans maxDeg) (fun v => by omega)
    obtain ⟨I,fi,A,u,pos,unit,ind,cov⟩ :=
      component_laws H ht reg connected_law
    let B (i : I) := Finset.univ.filter (fun v => f v ∈ A i)
    obtain ⟨w,hw,sum⟩ := family G B (fun i => 13/4 * u i) (fun i => by positivity [pos i])
      (fun i nz => G.isIndepSet_iff.mpr (by
        intro x hx y hy _ e
        have h := f.map_adj e
        exact ind i (fun z => nz (by simp [z])) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h.ne h))
      (fun v => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Finset.mul_sum]
        linarith [cov (f v)])
    have wt : ∑ S, w S = 13/4 := by rw [sum,← Finset.mul_sum,unit,mul_one]
    let C : Set ℝ := {t | ∃ w, IsFractionalColoring G w ∧ ∑ S, w S = t}
    change sInf C ≤ _
    apply csInf_le (s := C) _ ⟨w,hw,wt⟩
    exact ⟨0,fun _ ⟨u,hu,h⟩ => h ▸ Finset.sum_nonneg (fun S _ => hu.nonneg S)⟩
  let C : Set ℝ := {r | ∃ n, ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
    G.CliqueFree 3 ∧ G.maxDegree ≤ 4 ∧ fractionalChromaticNumber G = r}
  have bound : ∀ t ∈ C, t ≤ 13/4 := by
    rintro _ ⟨n,G,d,tri,deg,rfl⟩
    exact upper n G tri deg
  obtain ⟨G,d,tri,deg,he⟩ := example13
  have mem : 13/4 ∈ C := ⟨13,G,d,tri,deg,he⟩
  exact le_antisymm (csSup_le (s := C) ⟨_,mem⟩ bound) (le_csSup (s := C) ⟨_,bound⟩ mem)
end OMA.R_mo_123918_R1
