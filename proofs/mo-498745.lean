import OMAStatements.S_mo_498745
import Mathlib

-- Problem: mo-498745
-- Upstream: https://mathoverflow.net/questions/498745
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_498745
open OMA.S_mo_498745

variable {A B : AbGroupData}

lemma inj (f : AbIso A B) : Function.Injective f.toHom.toFun :=
  Function.LeftInverse.injective f.left_inv

lemma hz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have e := f.map_add A.zero A.zero
  rw [A.zero_add] at e
  have h := congrArg (B.add (B.neg (f.toFun A.zero))) e
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
  exact h.symm

lemma hn (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have e := congrArg (fun t => B.add t (B.neg (f.toFun a))) (f.map_add (A.neg a) a)
  rw [A.add_left_neg, hz, B.zero_add, B.add_assoc, B.add_comm (f.toFun a),
    B.add_left_neg, B.add_comm _ B.zero, B.zero_add] at e
  exact e.symm

variable (D : AbDirSys)

lemma reflMap (m : Nat) (x : (D.grp m).carrier) : D.map m m (Nat.le_refl _) x = x := by
  cases m with
  | zero => rfl
  | succ k => simp only [AbDirSys.map, ↓reduceDIte]

lemma succMap {m n : Nat} (h : m ≤ n) (x : (D.grp m).carrier) :
    D.map m (n+1) (by omega) x = (D.step n).toFun (D.map m n h x) := by
  have hne : m ≠ n + 1 := by omega
  simp only [AbDirSys.map, hne, ↓reduceDIte]

lemma transMap {m n p : Nat} (h : m ≤ n) (k : n ≤ p) (x : (D.grp m).carrier) :
    D.map n p k (D.map m n h x) = D.map m p (Nat.le_trans h k) x := by
  induction k with
  | refl => exact reflMap D _ _
  | step k ih => rw [succMap D k, ih, succMap D (Nat.le_trans h k)]

lemma exactMap {m n : Nat} {x : (D.grp m).carrier} {y : (D.grp n).carrier}
    (h : D.toColim m x = D.toColim n y) :
    ∃ (p : Nat) (i : m ≤ p) (j : n ≤ p), D.map m p i x = D.map n p j y := by
  let s : Setoid (Sigma fun k => (D.grp k).carrier) :=
    { r := D.Rel
      iseqv := by
        constructor
        · intro a
          exact ⟨a.1, (Nat.le_refl _), (Nat.le_refl _), rfl⟩
        · rintro a b ⟨p,i,j,e⟩
          exact ⟨p,j,i,e.symm⟩
        · rintro a b c ⟨p,i,j,e⟩ ⟨q,k,l,f⟩
          have u := congrArg (D.map p (max p q) (Nat.le_max_left _ _)) e
          have v := congrArg (D.map q (max p q) (Nat.le_max_right _ _)) f
          rw [transMap, transMap] at u v
          exact ⟨max p q, by omega, by omega, u.trans v⟩ }
  exact @Quotient.exact _ s ⟨m,x⟩ ⟨n,y⟩ h

lemma rep (z : D.colim.carrier) : ∃ n a, D.toColim n a = z := by
  induction z using Quot.ind with
  | _ a => exact ⟨a.1,a.2,rfl⟩

lemma advance {m n : Nat} (h : m ≤ n) (x : (D.grp m).carrier) :
    D.toColim n (D.map m n h x) = D.toColim m x := by
  apply Quot.sound
  exact ⟨n, (Nat.le_refl _), h, reflMap D n _⟩

variable (T : StableCohomotopyTheory) (M : T.Obj)

lemma stable (n : Nat) (h : InStableRange T M n) : IsBijective (toStable T M n).toFun := by
  let E := T.cohomSys M
  have bij : ∀ p (i : n ≤ p), IsBijective (E.map n p i) := by
    intro p i
    induction i with
    | refl =>
      simp only [IsBijective, reflMap]
      exact ⟨fun _ _ e => e, fun y => ⟨y,rfl⟩⟩
    | @step p i ih =>
      constructor
      · intro x y e
        rw [succMap E i, succMap E i] at e
        exact ih.1 _ _ ((h p i).1 _ _ e)
      · intro y
        obtain ⟨z,hz'⟩ := (h p i).2 y
        obtain ⟨x,hx⟩ := ih.2 z
        exact ⟨x, by rw [succMap E i, hx]; exact hz'⟩
  constructor
  · intro x y e
    obtain ⟨p,i,_,eq⟩ := exactMap E (m := n) (n := n) (x := x) (y := y) e
    exact (bij p i).1 _ _ eq
  · intro z
    obtain ⟨m,a,rfl⟩ := rep E z
    obtain ⟨x,hx⟩ := (bij (max n m) (Nat.le_max_left _ _)).2
      (E.map m _ (Nat.le_max_right _ _) a)
    refine ⟨x, ?_⟩
    apply Quot.sound
    exact ⟨max n m, Nat.le_max_left _ _, Nat.le_max_right _ _, hx⟩

lemma naturalQ {m n : Nat} (i : m ≤ n) (x : ((T.cohomSys M).grp m).carrier) :
    (T.cohomSys (T.addBasepoint M)).map m n i ((T.qStar m M).toFun x) =
    (T.qStar n M).toFun ((T.cohomSys M).map m n i x) := by
  induction i with
  | refl => rw [reflMap, reflMap]
  | step i ih => rw [succMap _ i, ih, T.qStar_stab, succMap _ i]

lemma isoRep {E : AbDirSys} (f : AbIso E.colim A) (a : A.carrier) :
    ∃ n x, f.toHom.toFun (E.toColim n x) = a := by
  obtain ⟨n,x,e⟩ := rep E (f.invHom.toFun a)
  exact ⟨n,x,by rw [e, f.right_inv]⟩

lemma forgetBij (hM : T.IsConnected M) : IsBijective (forgetToComp0 T M hM) := by
  constructor
  · intro x y
    obtain ⟨m,a,rfl⟩ := isoRep (T.adjIso M) x
    obtain ⟨n,b,rfl⟩ := isoRep (T.adjIso M) y
    intro e
    have eq := congrArg Subtype.val e
    simp only [forgetToComp0, ← T.plusIso_qStar] at eq
    have ee := inj (T.adjIso _) (inj (T.plusIso M) eq)
    obtain ⟨p,i,j,he⟩ := exactMap _ ee
    rw [naturalQ, naturalQ] at he
    rw [← advance _ i a, ← advance _ j b, T.qStar_inj p M _ _ he]
  · intro z
    obtain ⟨n,r,e⟩ := isoRep (T.adjIso (T.addBasepoint M)) ((T.plusIso M).invHom.toFun z.val)
    have eq := congrArg (T.plusIso M).toHom.toFun e
    rw [(T.plusIso M).right_inv] at eq
    have ev := T.evalPt_plusIso n M r
    rw [eq, T.inComp_evalPt M 0 _ z.property] at ev
    have ker := inj (T.degIso n) (ev.symm.trans (hz (T.degIso n).toHom).symm)
    obtain ⟨a,ha⟩ := T.exact_at_plus n M r ker
    refine ⟨(T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n a), Subtype.ext ?_⟩
    simp only [forgetToComp0, ← T.plusIso_qStar, ha, eq]

lemma cancel (d : Int) (x : (T.freeQS0 M).carrier) :
    (T.freeQS0 M).add ((T.constDeg M).toFun (-d))
      ((T.freeQS0 M).add ((T.constDeg M).toFun d) x) = x := by
  rw [← (T.freeQS0 M).add_assoc, ← (T.constDeg M).map_add (-d) d]
  change (T.freeQS0 M).add ((T.constDeg M).toFun (-d + d)) x = x
  rw [Int.add_left_neg]
  exact (congrArg (fun y => (T.freeQS0 M).add y x) (hz (T.constDeg M))).trans
    ((T.freeQS0 M).zero_add x)

lemma translateBij (d : Int) : IsBijective (translateComp T M d) := by
  have inv : ∀ x, untranslateComp T M d (translateComp T M d x) = x :=
    fun x => Subtype.ext (cancel T M d x.val)
  constructor
  · intro x y e
    rw [← inv x, ← inv y, e]
  · intro y
    have e := cancel T M (-d) y.val
    rw [Int.neg_neg] at e
    exact ⟨untranslateComp T M d y, Subtype.ext e⟩

lemma wedge (hM : T.IsConnected M) (n : Nat) (a : ((T.cohomSys M).grp n).carrier) (d : Int) :
    ∃ hd : T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M a d)),
      pipelineToComp0 T n M d (wedgeMap T n M a d) hd =
        forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun a)) := by
  let x := forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun a))
  have e : pipelineToFreeQS0 T n M (wedgeMap T n M a d) =
      (T.freeQS0 M).add ((T.constDeg M).toFun d) x.val := by
    unfold pipelineToFreeQS0 wedgeMap
    rw [(toStable T _ n).map_add]
    unfold stableCohomotopy
    rw [(T.adjIso _).toHom.map_add, (T.plusIso M).toHom.map_add,
      (T.freeQS0 M).add_comm]
    exact congrArg₂ (T.freeQS0 M).add (T.plusIso_pStar n M d) (T.plusIso_qStar n M a)
  refine ⟨by rw [e]; exact (translateComp T M d x).property, Subtype.ext ?_⟩
  simp only [pipelineToComp0, untranslateComp, e]
  exact cancel T M d x.val

lemma negSum (G : AbGroupData) (x y : G.carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have e : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
    rw [G.add_assoc, G.add_comm x y, ← G.add_assoc (G.neg y), G.add_left_neg,
      G.zero_add, G.add_left_neg]
  have u := congrArg (G.add (G.neg (G.add x y))) e
  rw [G.add_comm (G.neg _) G.zero, G.zero_add, G.add_comm (G.add (G.neg x) _),
    ← G.add_assoc, G.add_left_neg, G.zero_add] at u
  exact u.symm

lemma negWedge (n : Nat) (a : ((T.cohomSys M).grp n).carrier) :
    ((T.cohomSys (T.addBasepoint M)).grp n).neg (wedgeMap T n M a (-1)) =
    wedgeMap T n M (((T.cohomSys M).grp n).neg a) 1 := by
  unfold wedgeMap
  rw [negSum, hn, ← hn (T.pStar n M), ← hn (T.degIso n).invHom (-1 : Int)]
  rfl

end OMA.Aux_mo_498745

open OMA.S_mo_498745 OMA.Aux_mo_498745

theorem OMA.solution : type_of% @OMA.S_mo_498745.main := by
  refine ⟨?_, ?_, forgetBij, ⟨fun k n a => wedge sphereTheory (.sphere k) trivial n a 1, ?_⟩, ?_⟩
  · intro T M hM n a d
    refine ⟨translateBij T M d, wedge T M hM n a d, fun h => ⟨stable T M n h, ?_⟩⟩
    intro b e
    exact (stable T M n h).1 _ _ (inj (T.adjIso M) ((forgetBij T M hM).1 _ _ e))
  · intro T M hM n a
    dsimp only
    have w := wedge T M hM n a (-1)
    refine ⟨?_, w, ?_⟩
    · intro h
      obtain ⟨hm,_⟩ := w
      have e : (1 : Int) = -1 :=
        (T.inComp_evalPt M _ _ h).symm.trans (T.inComp_evalPt M _ _ hm)
      contradiction
    · rw [negWedge, ← hn (toStable T M n)]
      exact wedge T M hM n _ 1
  · dsimp only
    refine ⟨rfl, rfl, fun e => ?_⟩
    have h := congrArg (fun z : CompClasses sphereTheory (.sphere 2) 0 => z.val.1.val) e
    change (1 : Nat) = 23 at h
    contradiction
  · exact ⟨rfl, fun h => absurd h.2 (by decide : (1 : Int) ≠ 0)⟩
