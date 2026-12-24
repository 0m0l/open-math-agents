import OMAStatements.S_mo_394205
import Mathlib

open OMA.S_mo_394205
namespace TraceProof

variable {S T R : RelSig} {M : RelStruct S} {N : RelStruct T} {P : RelStruct R}

lemma weakParam (h : WeaklyTraceInterprets M N) : WeaklyTraceInterpretsParam M N := by
  obtain ⟨n, hn, f, hf, H⟩ := h
  refine ⟨n, hn, f, hf, fun r => ?_⟩
  obtain ⟨φ, hφ⟩ := H r
  refine ⟨0, Fin.elim0, φ, fun t => (hφ t).trans ?_⟩
  apply iff_of_eq
  congr 1
  funext i
  simp [appendVal, i.isLt]

lemma traceParam (h : TraceDefines M N) : WeaklyTraceInterpretsParam M N := by
  obtain ⟨n, hn, f, hf, H⟩ := h
  refine ⟨n, hn, f, hf, fun r => ?_⟩
  obtain ⟨p, c, φ, e⟩ := H (T.arity r) 0 Fin.elim0 (.rel r id)
  refine ⟨p, c, φ, fun t => Iff.trans ?_ (e t)⟩
  simp [evalForm, appendVal]

lemma flat {A : Type} {k n : ℕ} (h : 0 < n) (t : Fin k → Fin n → A)
    (i : Fin k) (j : Fin n) :
    flattenTuple h t (finProdFinEquiv (i,j)) = t i j := by
  dsimp only [flattenTuple]
  congr 2 <;>
    simp [finProdFinEquiv, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt j.isLt]

def Represents (M : RelStruct S) (P : RelStruct R) {J : Type} (ar : J → ℕ)
    (Q : ∀ j, (Fin (ar j) → P.Carrier) → Prop) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (b : P.Carrier → Fin n → M.Carrier),
    (∀ x y, b x = b y → x = y) ∧ ∀ j, ∃ (q : ℕ) (d : Fin q → M.Carrier)
      (θ : Form S (ar j*n+q)), ∀ t, Q j t ↔
        evalForm M θ (appendVal (flattenTuple hn (fun i => b (t i))) d)

lemma liftRep {J : Type} (ar : J → ℕ) (Q : ∀ j, (Fin (ar j) → P.Carrier) → Prop)
    (h : TraceDefines M N) (g : Represents N P ar Q) : Represents M P ar Q := by
  obtain ⟨m, hm, f, hf, F⟩ := h
  obtain ⟨n, hn, b, hb, B⟩ := g
  refine ⟨n*m, Nat.mul_pos hn hm, fun x => flattenTuple hm (fun i => f (b x i)),
    fun x y e => hb x y ?_, fun j => ?_⟩
  · funext i
    apply hf
    funext j
    simpa only [flat] using congrFun e (finProdFinEquiv (i,j))
  let k := ar j
  obtain ⟨q,d,θ,u⟩ := B j
  obtain ⟨l,a,φ,v⟩ := F (k*n) q d θ
  let L (t : Fin k → P.Carrier) :=
    flattenTuple hm (fun i => f (flattenTuple hn (fun j => b (t j)) i))
  let D (t : Fin k → P.Carrier) :=
    flattenTuple (Nat.mul_pos hn hm) (fun i => flattenTuple hm (fun j => f (b (t i) j)))
  have eq : ∀ t i, L t i = D t (Fin.cast (Nat.mul_assoc k n m) i) := by
    intro t i
    obtain ⟨⟨z,w⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective z
    have e : Fin.cast (Nat.mul_assoc k n m) (finProdFinEquiv (finProdFinEquiv (x,y),w)) =
        finProdFinEquiv (x,finProdFinEquiv (y,w)) := by
      apply Fin.ext
      simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
      ring
    simp only [L, D, e, flat]
  have move {s r : ℕ} (e : s = r) (A : (Fin k → P.Carrier) → Fin s → M.Carrier)
      (C : (Fin k → P.Carrier) → Fin r → M.Carrier)
      (he : ∀ t i, A t i = C t (Fin.cast e i)) (χ : Form S (s+l)) :
      ∃ ξ : Form S (r+l), ∀ t, evalForm M χ (appendVal (A t) a) ↔
        evalForm M ξ (appendVal (C t) a) := by
    subst r
    have : A = C := funext fun t => funext (he t)
    subst C
    exact ⟨χ, fun _ => Iff.rfl⟩
  obtain ⟨ξ, hξ⟩ := move _ L D eq φ
  exact ⟨l,a,ξ,fun t => (u t).trans ((v _).trans (hξ t))⟩

lemma comp (h : TraceDefines M N) (g : TraceDefines N P) : TraceDefines M P := by
  let J := Σ k p : ℕ, (Fin p → P.Carrier) × Form R (k+p)
  let ar (j : J) := j.1
  let Q (j : J) (t : Fin (ar j) → P.Carrier) :=
    evalForm P j.2.2.2 (appendVal t j.2.2.1)
  obtain ⟨n,hn,b,hb,B⟩ := g
  obtain ⟨m,hm,f,hf,F⟩ := liftRep (P := P) ar Q h
    ⟨n,hn,b,hb,fun ⟨k,p,c,ψ⟩ => B k p c ψ⟩
  exact ⟨m,hm,f,hf,fun k p c ψ => F ⟨k,p,c,ψ⟩⟩

lemma isoEval {U : RelStruct S} (e : StructIso M U) {n} (φ : Form S n)
    (v : Fin n → M.Carrier) :
    evalForm M φ v ↔ evalForm U φ (fun i => e.toFun (v i)) := by
  induction φ with
  | eq i j => exact (Function.LeftInverse.injective e.left_inv).eq_iff.symm
  | rel r a => exact e.map_rel r _
  | bot => exact Iff.rfl
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | ex φ ih =>
    simp only [evalForm]
    have aux (x : M.Carrier) :
        (fun i => e.toFun (snocVal v x i)) = snocVal (fun i => e.toFun (v i)) (e.toFun x) := by
      funext i
      unfold snocVal
      split <;> rfl
    constructor
    · rintro ⟨x,h⟩
      exact ⟨_, aux x ▸ (ih _).mp h⟩
    · rintro ⟨y,h⟩
      refine ⟨e.invFun y, (ih _).mpr ?_⟩
      rwa [aux, e.right_inv]

lemma iso {U : RelStruct S} (e : StructIso M U) :
    TraceDefines M U ∧ WeaklyTraceInterprets M U := by
  let f (x : U.Carrier) (_ : Fin 1) := e.invFun x
  have inj : Function.Injective f := fun _ _ h =>
    Function.LeftInverse.injective e.right_inv (congrFun h 0)
  have one (k : ℕ) (t : Fin k → U.Carrier) (i : Fin (k*1)) :
      flattenTuple (by decide : 0 < 1) (fun j => f (t j)) i =
        e.invFun (t (Fin.cast (Nat.mul_one k) i)) := by
    simp [flattenTuple, f, Fin.cast]
  constructor
  · refine ⟨1,by decide,f,fun _ _ h => inj h, fun k p c φ => ?_⟩
    refine ⟨p,fun i => e.invFun (c i), ?_⟩
    suffices ∀ (l : ℕ) (h : l = k) (a : (Fin k → U.Carrier) → Fin l → M.Carrier),
        (∀ t i, a t i = e.invFun (t (Fin.cast h i))) →
        ∃ ψ : Form S (l+p), ∀ t, evalForm U φ (appendVal t c) ↔
          evalForm M ψ (appendVal (a t) (fun i => e.invFun (c i))) from
      this _ (Nat.mul_one k) _ (one k)
    rintro _ rfl a ha
    refine ⟨φ, fun t => ?_⟩
    rw [isoEval e]
    apply iff_of_eq
    congr 1
    funext i
    unfold appendVal
    split <;> simp [ha, e.right_inv]
  · refine ⟨1,by decide,f,fun _ _ h => inj h, fun r =>
      ⟨.rel r (fun i => finProdFinEquiv (i, (0 : Fin 1))), fun t => ?_⟩⟩
    rw [isoEval e]
    simp [evalForm, flat, f, e.right_inv]

lemma order (M : RelStruct S) :
    HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct := by
  constructor
  · rintro ⟨n, hn, p, c, φ, a, h⟩
    refine ⟨n, hn, a, ?_, fun _ => ⟨p,c,φ,?_⟩⟩
    · intro i j e
      change ℕ at i j
      have aux (k : ℕ) : i < k ↔ j < k := by
        rw [h, h j, e]
      have ei := aux i
      have ej := aux j
      change i = j
      omega
    · intro t
      change Fin 2 → ℕ at t
      have E : (fun k : Fin 2 => if k.val = 0 then a (t 0) else a (t 1)) =
          (fun k => a (t k)) := by
        funext k
        fin_cases k <;> rfl
      exact E ▸ h (t 0) (t 1)
  · rintro ⟨n,hn,a,_,H⟩
    obtain ⟨p,c,φ,h⟩ := H ()
    refine ⟨n,hn,p,c,φ,a,fun i j => ?_⟩
    have e := h (fun k => if k.val = 0 then i else j)
    have E : (fun k : Fin 2 => a (if k.val = 0 then i else j)) =
        (fun k => if k.val = 0 then a i else a j) := by
      funext k
      fin_cases k <;> rfl
    rw [← E]
    exact e

lemma stableTransfer (h : TraceDefines M N) (s : IsStable M) : IsStable N := by
  intro op
  apply s
  apply (order M).mpr
  exact liftRep (P := NatOrderStruct) BinRelSig.arity NatOrderStruct.interp h ((order N).mp op)

def Same {n : ℕ} (u v : Fin n → ℕ) := ∀ i j, u i = u j ↔ v i = v j

lemma extend {n} {u v : Fin n → ℕ} (h : Same u v) (x : ℕ) :
    ∃ y, Same (snocVal u x) (snocVal v y) := by
  have E : ∃ y : ℕ, ∀ i, u i = x ↔ v i = y := by
    by_cases H : ∃ i, u i = x
    · obtain ⟨i,rfl⟩ := H
      exact ⟨_, fun j => h j i⟩
    · obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (Finset.univ.image v)
      exact ⟨y, fun i => iff_of_false (fun e => H ⟨i,e⟩)
        (fun e => hy (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩))⟩
  obtain ⟨y,hy⟩ := E
  refine ⟨y,fun i j => ?_⟩
  unfold snocVal
  split <;> split
  · apply h
  · apply hy
  · rw [eq_comm, eq_comm (a := y)]
    apply hy
  · simp

lemma invariant {n} (φ : Form EmptySig n) {u v : Fin n → ℕ} (h : Same u v) :
    evalForm PureInfSet φ u ↔ evalForm PureInfSet φ v := by
  induction φ with
  | eq i j => exact h i j
  | rel r _ => exact Empty.elim r
  | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih h) (jh h)
  | ex φ ih =>
    simp only [evalForm]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := extend h x
      exact ⟨y,(ih hy).mp hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := extend (u := v) (v := u) (fun i j => (h i j).symm) x
      exact ⟨y,(ih hy).mp hx⟩

lemma tree {n} (φ : Form EmptySig n) (l : List (Fin n × Fin n))
    (D : (Fin n → ℕ) → Prop)
    (H : ∀ u v, D u → D v → (∀ z ∈ l, u z.1 = u z.2 ↔ v z.1 = v z.2) → Same u v) :
    ∃ ψ : Form EmptySig n, IsQF ψ ∧ ∀ v, D v →
      (evalForm PureInfSet φ v ↔ evalForm PureInfSet ψ v) := by
  classical
  induction l generalizing D with
  | nil =>
    by_cases e : ∃ u, D u ∧ evalForm PureInfSet φ u
    · obtain ⟨u,hu,eu⟩ := e
      refine ⟨.imp .bot .bot, by simp [IsQF], fun v hv => ?_⟩
      exact iff_of_true ((invariant φ (H u v hu hv (by simp))).mp eu) (fun x => x)
    · exact ⟨.bot, trivial, fun v hv => iff_of_false (fun a => e ⟨v,hv,a⟩) id⟩
  | cons z l ih =>
    obtain ⟨a,ha,ea⟩ := ih (fun v => D v ∧ v z.1 = v z.2) (by
      intro u v hu hv h
      apply H u v hu.1 hv.1
      simpa only [List.forall_mem_cons] using And.intro (iff_of_true hu.2 hv.2) h)
    obtain ⟨b,hb,eb⟩ := ih (fun v => D v ∧ v z.1 ≠ v z.2) (by
      intro u v hu hv h
      apply H u v hu.1 hv.1
      simpa only [List.forall_mem_cons] using And.intro (iff_of_false hu.2 hv.2) h)
    let t : Form EmptySig n := .eq z.1 z.2
    refine ⟨.imp (.imp (.imp t a) (.imp (.imp (.imp t .bot) b) .bot)) .bot,
      by simp [IsQF,t,ha,hb], fun v hv => ?_⟩
    by_cases e : v z.1 = v z.2
    · have et : evalForm PureInfSet t v := e
      simpa [evalForm,et] using ea v ⟨hv,e⟩
    · have et : ¬evalForm PureInfSet t v := e
      simpa [evalForm,et] using eb v ⟨hv,e⟩

lemma qe (n) (φ : Form EmptySig n) :
    ∃ ψ : Form EmptySig n, IsQF ψ ∧ ∀ v,
      evalForm PureInfSet φ v ↔ evalForm PureInfSet ψ v := by
  obtain ⟨ψ,h,e⟩ := tree φ Finset.univ.toList (fun _ => True)
    (fun _ _ _ _ H i j => H (i,j) (by simp))
  exact ⟨ψ,h,fun v => e v trivial⟩

lemma minimal : IsStronglyMinimal PureInfSet := by
  refine ⟨⟨(0 : ℕ)⟩, ?_, ?_⟩
  · intro l
    change List ℕ at l
    obtain ⟨x,h⟩ := Infinite.exists_notMem_finset l.toFinset
    exact ⟨x, fun e => h (List.mem_toFinset.mpr e)⟩
  intro p c φ
  change Fin p → ℕ at c
  let l := (Finset.univ.image c).toList
  have ne (x : ℕ) (hx : x ∉ l) (i : Fin p) : x ≠ c i := by
    rintro rfl
    exact hx (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  refine ⟨l,?_⟩
  by_cases H : ∃ x : ℕ, x ∉ l ∧ evalForm PureInfSet φ (appendVal (fun _ => x) c)
  · obtain ⟨x,hx,e⟩ := H
    right
    intro y hy
    change ℕ at y
    refine (invariant φ (u := appendVal (fun _ => x) c)
      (v := appendVal (fun _ => y) c) ?_).mp e
    intro i j
    unfold appendVal
    split <;> split <;> simp [ne x hx,ne y hy, Ne.symm (ne x hx _), Ne.symm (ne y hy _)]
  · exact Or.inl fun x e => Classical.byContradiction fun hx => H ⟨x,hx,e⟩

open Filter

def Commutes (Q : ℕ → ℕ → Prop) :=
  (∀ᶠ i in hyperfilter ℕ, ∀ᶠ j in hyperfilter ℕ, Q i j) ↔
  (∀ᶠ j in hyperfilter ℕ, ∀ᶠ i in hyperfilter ℕ, Q i j)

lemma cross (f g : ℕ → ℕ)
    (h : ∀ᶠ i in hyperfilter ℕ, ∀ᶠ j in hyperfilter ℕ, f i = g j) :
    ∀ᶠ j in hyperfilter ℕ, ∀ᶠ i in hyperfilter ℕ, f i = g j := by
  obtain ⟨k,hk⟩ := h.exists
  refine hk.mono fun j hj => h.mono fun i hi => ?_
  obtain ⟨l,hl,el⟩ := (hi.and hk).exists
  exact hl.trans (el.symm.trans hj)

lemma commuteQF {n} (φ : Form EmptySig n) (h : IsQF φ)
    (v : ℕ → ℕ → Fin n → ℕ)
    (hv : ∀ k, (∃ f : ℕ → ℕ, ∀ i j, v i j k = f i) ∨ (∃ g : ℕ → ℕ, ∀ i j, v i j k = g j)) :
    Commutes (fun i j => evalForm PureInfSet φ (v i j)) := by
  induction φ with
  | eq k l =>
    change Commutes (fun i j => v i j k = v i j l)
    unfold Commutes
    rcases hv k with ⟨f,hf⟩ | ⟨f,hf⟩ <;> rcases hv l with ⟨g,hg⟩ | ⟨g,hg⟩ <;>
      simp only [hf,hg,eventually_const]
    · exact ⟨cross f g, by simpa only [eq_comm] using cross g f⟩
    · exact ⟨by simpa only [eq_comm] using cross g f, cross f g⟩
  | rel r _ => exact Empty.elim r
  | bot => rfl
  | imp φ ψ ih jh =>
    simp only [IsQF] at h
    have a := ih h.1 v hv
    have b := jh h.2 v hv
    unfold Commutes at *
    simp only [evalForm, Ultrafilter.eventually_imp]
    exact imp_congr a b
  | ex => exact False.elim h

lemma stable : IsStable PureInfSet := by
  rintro ⟨n,hn,p,c,φ,a,h⟩
  change ℕ → Fin n → ℕ at a
  change Fin p → ℕ at c
  let v (i j : ℕ) := appendVal
    (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then a i else a j)) c
  obtain ⟨ψ,q,e⟩ := qe _ φ
  have C : Commutes (fun i j => i < j) := by
    have E : (fun i j => i < j) = (fun i j => evalForm PureInfSet ψ (v i j)) :=
      funext fun i => funext fun j => propext ((h i j).trans (e _))
    rw [E]
    apply commuteQF ψ q
    intro k
    dsimp only [v,appendVal,flattenTuple]
    by_cases hk : k.val < 2*n
    · simp only [dif_pos hk]
      by_cases hl : k.val / n = 0
      · simp only [if_pos hl]
        exact .inl ⟨_, fun _ _ => rfl⟩
      · simp only [if_neg hl]
        exact .inr ⟨_, fun _ _ => rfl⟩
    · simp only [dif_neg hk]
      exact .inl ⟨_, fun _ _ => rfl⟩
  have late (i : ℕ) : ∀ᶠ j in hyperfilter ℕ, i < j :=
    (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨j,hj⟩ := (C.mp (Eventually.of_forall late)).exists
  obtain ⟨i,hi,ji⟩ := (hj.and (late j)).exists
  exact Nat.lt_asymm hi ji

lemma pureGraph : WeaklyTraceInterprets PureInfSet PairOrderGraph := by
  let f (x : PairOrderGraph.Carrier) (i : Fin 2) : ℕ :=
    if i.val = 0 then x.val.1 else x.val.2
  refine ⟨2,by decide,f,?_,fun _ => ⟨.eq (1 : Fin 4) (2 : Fin 4),fun t => ?_⟩⟩
  · intro x y e
    exact Subtype.ext (Prod.ext (congrFun e 0) (congrFun e 1))
  · norm_num [evalForm,PairOrderGraph,BinRelSig,flattenTuple,f,PureInfSet]
    rfl

lemma graphOrder : WeaklyTraceInterprets PairOrderGraph NatOrderStruct := by
  let f (i : ℕ) (k : Fin 2) : PairOrderGraph.Carrier :=
    if k.val = 0 then ⟨(0,i+1),Nat.zero_lt_succ i⟩
    else ⟨(i+1,i+2),Nat.lt_succ_self _⟩
  let edge (i j : Fin 5) : Form BinRelSig 5 :=
    .rel () (fun k => if k.val = 0 then i else j)
  let φ : Form BinRelSig 4 :=
    .ex (.imp (.imp (edge 0 4) (.imp (edge 4 3) .bot)) .bot)
  refine ⟨2,by decide,f,?_,fun _ => ⟨φ,fun t => ?_⟩⟩
  · intro x y e
    apply Nat.succ.inj
    exact congrArg (fun z : PairOrderGraph.Carrier => z.val.2) (congrFun e 0)
  · change Fin 2 → ℕ at t
    simp only [φ,edge,evalForm]
    unfold PairOrderGraph NatOrderStruct BinRelSig
    dsimp only
    dsimp [snocVal,flattenTuple,f]
    change t 0 < t 1 ↔ ∃ z : PairOrderGraph.Carrier,
      ((t 0 + 1 = z.val.1 → z.val.2 = t 1 + 1 → False) → False)
    constructor
    · intro h
      exact ⟨⟨(t 0 + 1,t 1 + 1), Nat.succ_lt_succ h⟩,fun e => e rfl rfl⟩
    · rintro ⟨z,h⟩
      by_contra e
      exact h fun a b => e (Nat.lt_of_succ_lt_succ (a.trans_lt (z.property.trans_eq b)))

end TraceProof

open TraceProof

theorem OMA.solution : type_of% @OMA.S_mo_394205.main := by
  have op := (order PairOrderGraph).mpr (weakParam graphOrder)
  have nt : ¬TraceDefines PureInfSet PairOrderGraph :=
    fun h => stableTransfer h stable op
  exact ⟨⟨fun _ _ h => traceParam h, fun _ _ h => weakParam h,
    fun M => iso (M := M) (U := M) ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩,
    fun _ _ _ h g => comp h g, fun ⟨e⟩ => iso e⟩,
    ⟨fun _ _ h => stableTransfer h, order⟩,
    ⟨qe,minimal,stable⟩,
    pureGraph,op,nt,graphOrder,fun h => stable ((order PureInfSet).mpr h),
    EmptySig,BinRelSig,PureInfSet,PairOrderGraph,minimal,stable,pureGraph,fun h => h op,nt⟩
