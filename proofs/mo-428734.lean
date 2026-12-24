import OMAStatements.S_mo_428734
import Mathlib

-- Problem: mo-428734
-- Upstream: https://mathoverflow.net/questions/428734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_428734
namespace OMA.Aux_mo_428734

variable {A Q B : Type} {x : ℝ} {f : ℝ → A} {a b : A}

lemma leftEq (h : HasLeftGerm f x a) (k : HasLeftGerm f x b) : a = b := by
  obtain ⟨l, hl, H⟩ := h
  obtain ⟨m, hm, K⟩ := k
  obtain ⟨t, ht, tx⟩ := exists_between (max_lt hl hm)
  exact (H t (max_lt_iff.mp ht).1 tx).symm.trans (K t (max_lt_iff.mp ht).2 tx)

lemma rightEq (h : HasRightGerm f x a) (k : HasRightGerm f x b) : a = b := by
  obtain ⟨l, hl, H⟩ := h
  obtain ⟨m, hm, K⟩ := k
  obtain ⟨t, xt, ht⟩ := exists_between (lt_min hl hm)
  exact (H t xt (lt_min_iff.mp ht).1).symm.trans (K t xt (lt_min_iff.mp ht).2)

lemma mapL (g : A → B) (h : HasLeftGerm f x a) : HasLeftGerm (g ∘ f) x (g a) := by
  obtain ⟨l, hl, H⟩ := h
  exact ⟨l, hl, fun t u v => congrArg g (H t u v)⟩

lemma mapR (g : A → B) (h : HasRightGerm f x a) : HasRightGerm (g ∘ f) x (g a) := by
  obtain ⟨l, hl, H⟩ := h
  exact ⟨l, hl, fun t u v => congrArg g (H t u v)⟩

lemma reparam {d : Q → A → A → A → Q → Q → Prop} {r : ℝ → Q}
    (e : ℝ ≃o ℝ) (h : IsGermRun d f r) : IsGermRun d (f ∘ e) (r ∘ e) := by
  intro t
  obtain ⟨p,q,c,z,⟨l,hl,L⟩,⟨u,hu,U⟩,⟨m,hm,M⟩,⟨v,hv,V⟩,D⟩ := h (e t)
  exact ⟨p,q,c,z,
    ⟨e.symm l, by simpa using e.symm.strictMono hl,
      fun s i j => L _ (by simpa using e.strictMono i) (e.strictMono j)⟩,
    ⟨e.symm u, by simpa using e.symm.strictMono hu,
      fun s i j => U _ (e.strictMono i) (by simpa using e.strictMono j)⟩,
    ⟨e.symm m, by simpa using e.symm.strictMono hm,
      fun s i j => M _ (by simpa using e.strictMono i) (e.strictMono j)⟩,
    ⟨e.symm v, by simpa using e.symm.strictMono hv,
      fun s i j => V _ (e.strictMono i) (by simpa using e.strictMono j)⟩, D⟩

lemma propagate (P : ℝ → Prop) (b : ℝ) (start : ∃ m, ∀ t, t < m → P t)
    (advance : ∀ x ≤ b, (∀ t, t < x → P t) → ∃ u > x, ∀ t, x ≤ t → t < u → P t) :
    P b := by
  by_contra hb
  let S := {t | ¬ P t}
  have mem : b ∈ S := hb
  obtain ⟨m,H⟩ := start
  have bound : BddBelow S := ⟨m, fun t ht => le_of_not_gt fun h => ht (H t h)⟩
  obtain ⟨u,hu,U⟩ := advance (sInf S) (csInf_le bound mem)
    (fun t ht => Classical.byContradiction fun h => (csInf_le bound (show t ∈ S from h)).not_gt ht)
  obtain ⟨t,ht,tu⟩ := exists_lt_of_csInf_lt ⟨b,mem⟩ hu
  exact ht (U t (csInf_le bound ht) tu)

lemma unique {step : Q → A → Q} {r s : ℝ → Q}
    (h : IsGermRun (dfaGermDelta step) f r) (k : IsGermRun (dfaGermDelta step) f s)
    (start : ∃ m, ∀ t, t < m → r t = s t) (t : ℝ) : r t = s t := by
  apply propagate (fun y => r y = s y) t start
  intro y _ prev
  obtain ⟨p,q,c,d,L,⟨u,hu,U⟩,M,N,D⟩ := h y
  obtain ⟨p',q',c',d',L',⟨v,hv,V⟩,M',N',D'⟩ := k y
  have hp : p = p' := by
    obtain ⟨l,hl,H⟩ := L'
    exact leftEq L ⟨l,hl,fun z i j => (prev z j).trans (H z i j)⟩
  obtain rfl := leftEq M M'
  obtain rfl := rightEq N N'
  subst p'
  have eq : r y = s y ∧ q = q' := by
    unfold dfaGermDelta at D D'
    grind
  refine ⟨min u v, lt_min hu hv, fun z hz h' => ?_⟩
  rcases hz.eq_or_lt with rfl | lt
  · exact eq.1
  exact (U z lt (lt_min_iff.mp h').1).trans
    (eq.2.trans (V z lt (lt_min_iff.mp h').2).symm)

lemma before (a : A) (w : List A) (ts : List ℝ) (t : ℝ)
    (h : ∀ u ∈ ts, t < u) : piecewiseStep a w ts t = a := by
  cases w <;> cases ts <;> simp [piecewiseStep, h]

lemma lower (ts : List ℝ) : ∃ m : ℝ, ∀ u ∈ ts, m ≤ u := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨m,H⟩ := ih
    exact ⟨min x m, by simp only [List.forall_mem_cons]; exact
      ⟨min_le_left _ _, fun u hu => (min_le_right _ _).trans (H u hu)⟩⟩

lemma canonical (step : Q → A → Q) (q : Q) (a : A) (w : List A) (ts : List ℝ)
    (len : ts.length = w.length) (inc : StrictlyInc ts) (sf : StutterFree a w) :
    IsGermRun (dfaGermDelta step) (piecewiseStep a w ts) (dfaStepRun step q w ts) ∧
    ∀ t : ℝ, (∀ u ∈ ts, u ≤ t) → dfaStepRun step q w ts t = dfaRun step q w := by
  induction w generalizing q a ts with
  | nil =>
    have : ts = [] := by simpa using len
    subst ts
    constructor
    · intro t
      simp only [dfaStepRun, dfaTrace, piecewiseStep]
      exact ⟨q,q,a,a,⟨t-1,by linarith,fun _ _ _ => rfl⟩,
        ⟨t+1,by linarith,fun _ _ _ => rfl⟩,⟨t-1,by linarith,fun _ _ _ => rfl⟩,
        ⟨t+1,by linarith,fun _ _ _ => rfl⟩, Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · simp [dfaStepRun, dfaTrace, piecewiseStep, dfaRun]
  | cons c w ih =>
    cases ts with
    | nil => simp at len
    | cons y ys =>
      rw [StutterFree] at sf
      have tail : StrictlyInc ys := by
        cases ys with
        | nil => trivial
        | cons z zs => exact inc.2
      obtain ⟨run,last⟩ := ih (step q c) c ys (by simpa using len) tail sf.2
      constructor
      · intro t
        simp only [dfaStepRun, dfaTrace, piecewiseStep]
        rcases lt_trichotomy t y with lt | rfl | gt
        · simp only [if_pos lt]
          exact ⟨q,q,a,a,
            ⟨t-1,by linarith,fun _ _ j => if_pos (j.trans lt)⟩,
            ⟨y,lt,fun _ _ j => if_pos j⟩,
            ⟨t-1,by linarith,fun _ _ j => if_pos (j.trans lt)⟩,
            ⟨y,lt,fun _ _ j => if_pos j⟩,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
        · have early : ∃ u > t, ∀ s < u, ∀ (B : Type) (b : B) (v : List B),
              piecewiseStep b v ys s = b := by
            cases ys with
            | nil => exact ⟨t+1,by linarith,fun s _ B b v => before b v [] s (by simp)⟩
            | cons z zs =>
              refine ⟨z,inc.1,fun s hs B b v => ?_⟩
              cases v <;> simp [piecewiseStep,hs]
          obtain ⟨u,hu,E⟩ := early
          refine ⟨q,step q c,a,c,
            ⟨t-1,by linarith,fun _ _ j => if_pos j⟩,
            ⟨u,hu,fun s i j => (if_neg i.not_gt).trans (E s j _ _ _)⟩,
            ⟨t-1,by linarith,fun _ _ j => if_pos j⟩,
            ⟨u,hu,fun s i j => (if_neg i.not_gt).trans (E s j _ _ _)⟩,?_⟩
          simp only [lt_self_iff_false, if_false, E t hu]
          exact Or.inr ⟨rfl,sf.1,rfl,rfl⟩
        · obtain ⟨p,r,b,d,⟨l,hl,L⟩,⟨u,hu,U⟩,⟨m,hm,M⟩,⟨v,hv,V⟩,D⟩ := run t
          simp only [if_neg gt.not_gt]
          exact ⟨p,r,b,d,
            ⟨max y l,max_lt gt hl,fun s i j =>
              (if_neg (max_lt_iff.mp i).1.not_gt).trans (L s (max_lt_iff.mp i).2 j)⟩,
            ⟨u,hu,fun s i j => (if_neg (gt.trans i).not_gt).trans (U s i j)⟩,
            ⟨max y m,max_lt gt hm,fun s i j =>
              (if_neg (max_lt_iff.mp i).1.not_gt).trans (M s (max_lt_iff.mp i).2 j)⟩,
            ⟨v,hv,fun s i j => (if_neg (gt.trans i).not_gt).trans (V s i j)⟩,D⟩
      · intro t ht
        rw [List.forall_mem_cons] at ht
        simp only [dfaStepRun, dfaTrace, piecewiseStep, if_neg ht.1.not_gt, dfaRun]
        exact last t ht.2

lemma stationary (r : ℚ → Bool)
    (h : ∀ t, ∃ l u, l < t ∧ t < u ∧ ∀ s, l < s → s < u → r s = r t) :
    IsGermRun stationaryDelta (fun _ => ()) r := by
  intro t
  obtain ⟨l,u,hl,hu,H⟩ := h t
  exact ⟨r t,r t,(),(),⟨l,hl,fun s i j => H s i (j.trans hu)⟩,
    ⟨u,hu,fun s i j => H s (hl.trans i) j⟩,⟨l,hl,fun _ _ _ => rfl⟩,
    ⟨u,hu,fun _ _ _ => rfl⟩,rfl,rfl⟩

end OMA.Aux_mo_428734

open OMA.Aux_mo_428734

theorem OMA.solution : type_of% @OMA.S_mo_428734.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro S x
    refine ⟨fun f => ⟨x+1,by linarith,fun _ _ _ => rfl⟩,?_,?_,
      fun f => ⟨x-1,by linarith,fun _ _ _ => rfl⟩,?_,?_,
      fun _ _ _ => leftEq,fun _ _ _ => rightEq⟩
    · rintro f g ⟨u,hu,H⟩
      exact ⟨u,hu,fun t i j => (H t i j).symm⟩
    · rintro f g h ⟨u,hu,H⟩ ⟨v,hv,K⟩
      exact ⟨min u v,lt_min hu hv,fun t i j =>
        (H t i (lt_min_iff.mp j).1).trans (K t i (lt_min_iff.mp j).2)⟩
    · rintro f g ⟨u,hu,H⟩
      exact ⟨u,hu,fun t i j => (H t i j).symm⟩
    · rintro f g h ⟨u,hu,H⟩ ⟨v,hv,K⟩
      exact ⟨max u v,max_lt hu hv,fun t i j =>
        (H t (max_lt_iff.mp i).1 j).trans (K t (max_lt_iff.mp i).2 j)⟩
  · intro A Q d i r φ h bij
    let e := StrictMono.orderIsoOfSurjective φ (fun {_ _} => h _ _) bij.2
    refine ⟨reparam e, ?_⟩
    intro H
    change IsGermRun d (i ∘ e) (r ∘ e) at H
    simpa [Function.comp_def] using reparam e.symm H
  · intro A P Q d e i r s
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro H
      constructor
      · intro t
        obtain ⟨p,q,a,b,L,R,M,N,D⟩ := H t
        exact ⟨p.1,q.1,a,b,mapL Prod.fst L,mapR Prod.fst R,M,N,D.1⟩
      · intro t
        obtain ⟨p,q,a,b,L,R,M,N,D⟩ := H t
        exact ⟨p.2,q.2,a,b,mapL Prod.snd L,mapR Prod.snd R,M,N,D.2⟩
    · rintro ⟨H,K⟩ t
      obtain ⟨p,q,a,b,⟨l,hl,L⟩,⟨u,hu,U⟩,M,N,D⟩ := H t
      obtain ⟨p',q',a',b',⟨m,hm,F⟩,⟨v,hv,V⟩,M',N',D'⟩ := K t
      obtain rfl := leftEq M M'
      obtain rfl := rightEq N N'
      exact ⟨(p,p'),(q,q'),a,b,
        ⟨max l m,max_lt hl hm,fun z j k =>
          Prod.ext (L z (max_lt_iff.mp j).1 k) (F z (max_lt_iff.mp j).2 k)⟩,
        ⟨min u v,lt_min hu hv,fun z j k =>
          Prod.ext (U z j (lt_min_iff.mp k).1) (V z j (lt_min_iff.mp k).2)⟩,M,N,D,D'⟩
    · intro H t
      obtain ⟨p,q,a,b,L,R,M,N,D⟩ := H t
      exact ⟨.inl p,.inl q,a,b,mapL Sum.inl L,mapR Sum.inl R,M,N,D⟩
    · intro H t
      obtain ⟨p,q,a,b,L,R,M,N,D⟩ := H t
      exact ⟨.inr p,.inr q,a,b,mapL Sum.inr L,mapR Sum.inr R,M,N,D⟩
  · intro Q r a b _ H x ax xb
    suffices a ≤ x → r x = r a from this ax
    apply propagate (fun t => a ≤ t → r t = r a) x ⟨a,fun _ h k => (h.not_ge k).elim⟩
    intro y hy prev
    rcases lt_or_ge y a with lt | ge
    · exact ⟨a,lt,fun _ _ h k => (h.not_ge k).elim⟩
    obtain ⟨⟨l,hl,L⟩,⟨u,hu,U⟩⟩ := H y ge (hy.trans xb)
    have E : r y = r a := by
      rcases ge.eq_or_lt with eq | ha
      · rw [eq]
      obtain ⟨z,hz,zy⟩ := exists_between (max_lt ha hl)
      exact (L z (max_lt_iff.mp hz).2 zy).symm.trans (prev z zy (max_lt_iff.mp hz).1.le)
    refine ⟨u,hu,fun z hz zu _ => ?_⟩
    rcases hz.eq_or_lt with rfl | lt
    · exact E
    exact (U z lt zu).trans E
  · intro A Q step q base w ts len inc sf
    obtain ⟨H,K⟩ := canonical step q base w ts len inc sf
    refine ⟨H,fun t ht => before q _ ts t ht,K,?_⟩
    rintro s hs ⟨m,M⟩
    apply unique hs H
    obtain ⟨u,U⟩ := lower ts
    refine ⟨min m u,fun t ht => (M t (lt_min_iff.mp ht).1).trans ?_⟩
    exact (before q (dfaTrace step q w) ts t
      (fun z hz => (lt_min_iff.mp ht).2.trans_le (U z hz))).symm
  · let r : ℚ → Bool := fun t => if (t : ℝ) < Real.sqrt 2 then false else true
    refine ⟨fun _ => false,r,stationary _ (fun t =>
      ⟨t-1,t+1,by linarith,by linarith,fun _ _ _ => rfl⟩),stationary r ?_,?_,?_⟩
    · intro t
      rcases lt_or_gt_of_ne (irrational_sqrt_two.ne_rat t).symm with h | h
      · obtain ⟨u,tu,hu⟩ := exists_rat_btwn h
        refine ⟨t-1,u,by linarith,by exact_mod_cast tu,fun s _ su => ?_⟩
        have hs : (s : ℝ) < u := by exact_mod_cast su
        simp [r,h,hs.trans hu]
      · obtain ⟨l,hl,lt⟩ := exists_rat_btwn h
        refine ⟨l,t+1,by exact_mod_cast lt,by linarith,fun s ls _ => ?_⟩
        have hs : (l : ℝ) < s := by exact_mod_cast ls
        simp [r,h.not_gt,(hl.trans hs).not_gt]
    · intro t ht
      have h : (t : ℝ) ≤ 0 := by exact_mod_cast ht
      simp [r,h.trans_lt (show 0 < Real.sqrt 2 by positivity)]
    · have h : Real.sqrt 2 < 2 := by norm_num [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
      simp [r,h.not_gt]
