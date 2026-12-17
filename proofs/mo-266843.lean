import OMAStatements.S_mo_266843
import Mathlib

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_266843.main := by
  constructor
  · intro R B C D L i j ar mr ab mb ac mc ad md al sc p q f g h H k K
      ca ci cd da di sd sa pa pm qa qm fa fm ga gm compat lift uniq units
      ha hs Hh hH ka ks Kk kK PF plus act
    let l := H j
    let t := K j
    have hl (x : L) : sc (h x) l = x := by
      have e : h (sc (h x) l) = h x := by rw [hs, show h l = j from hH j, di]
      exact (Hh _).symm.trans ((congrArg H e).trans (Hh x))
    have ht (x : L) : sc (k x) t = x := by
      have e : k (sc (k x) t) = k x := by rw [ks, show k t = j from kK j, di]
      exact (Kk _).symm.trans ((congrArg K e).trans (Kk x))
    obtain ⟨v,w,vw,wv,gv,gw⟩ := units (k l) (h t)
      (by rw [← hs, ht]; exact hH j) (by rw [← ks, hl]; exact kK j)
    let F : R → PF := fun r => ⟨(p r, mc (q r) v, sc (f (p r)) l),
      by rw [hs, show h l = j from hH j, di],
      by rw [gm, gv, ks, compat]⟩
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro r s
      apply Subtype.ext
      exact Prod.ext (pa r s) (Prod.ext
        (by change mc (q (ar r s)) v = _; rw [qa, cd])
        (by change sc (f (p (ar r s))) l = _; rw [pa, fa, sd]))
    · intro r s
      apply Subtype.ext
      exact Prod.ext (pm r s) (Prod.ext
        (by change mc (q (mr r s)) v = _; rw [qm, ca])
        (by change sc (f (p (mr r s))) l = _; rw [pm, fm, sa]))
    · intro r s e
      apply uniq r s (congrArg (fun z : PF => z.val.1) e)
      have eq : mc (q r) v = mc (q s) v := congrArg (fun z : PF => z.val.2.1) e
      have eq' := congrArg (fun a => mc a w) eq
      simpa only [ca, vw, ci] using eq'
    · rintro ⟨⟨a,b,x⟩,hx,hy⟩
      change f a = h x at hx
      change g b = k x at hy
      obtain ⟨r,pr,qr⟩ := lift a (mc b w) (by rw [gm, gw, hy, ← hs, ht, hx])
      refine ⟨r, Subtype.ext (Prod.ext pr (Prod.ext ?_ ?_))⟩
      · change mc (q r) v = b
        rw [qr, ca, wv, ci]
      · change sc (f (p r)) l = x
        rw [pr, hx, hl]
  · intro A z i a m u v az assoc comm mi mz dist uv
      FS Raw Poly addSeq conv branch add mul act₁ act₂ plus act c₁ c₂ glue
    have zm (x) : m z x = z := by rw [comm, mz]
    have im (x) : m i x = x := by rw [comm, mi]
    have swap (x y b) : m x (m y b) = m y (m x b) := by
      rw [← assoc, comm x y, assoc]
    have cancel (x) : m v (m u x) = x := by rw [swap, ← assoc, uv, im]
    have inj {x y} (e : m u x = m u y) : x = y := by
      rw [← cancel x, ← cancel y, e]
    let O : Nat → A := fun _ => z
    let delta : A → Nat → A := fun x n => if n = 0 then x else z
    have fo : FS O := ⟨0, fun _ _ => rfl⟩
    have fd (x) : FS (delta x) := ⟨1, fun n hn => if_neg (by omega)⟩
    let scale : (Nat → A) → Nat → A := fun f n => m u (f n)
    have fc (f g : Nat → A) (n : Nat) :
        m u (conv f g n) = conv f (scale g) n := by
      have aux (l : List Nat) (b : A) :
          m u (l.foldl (fun x j => a x (m (f j) (g (n-j)))) b) =
          l.foldl (fun x j => a x (m (f j) (scale g (n-j)))) (m u b) := by
        induction l generalizing b with
        | nil => rfl
        | cons j l ih =>
          simp only [List.foldl_cons, ih, dist, scale, swap u (f j)]
      unfold conv
      rw [aux, mz]
    have fb (b f c g) : scale (branch b f c g) = branch b f (m u c) (scale g) := by
      funext n
      cases n <;> simp only [scale, branch, dist, swap u b, assoc u c, fc]
    have fs (f) (hf : FS f) : FS (scale f) := by
      obtain ⟨n,hn⟩ := hf
      exact ⟨n, fun k hk => by unfold scale; rw [hn k hk, mz]⟩
    have obstruction (ne : i ≠ z) (r s x y : A)
        (rx : m r x = i) (ry : m r y = z) (sy : m s y = i) : False := by
      have er : r = z := by rw [← mi r, ← sy, swap, ry, mz]
      exact ne (rx.symm.trans (by rw [er, zm]))
    refine ⟨?_, ?_, ?_⟩
    · let F : Raw → Raw × Raw := fun r => ((m u r.1, scale r.2.1, O), (r.1, r.2.2, O))
      refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        refine ⟨⟨fs _ hr.1, fo⟩, ⟨hr.2, fo⟩, ?_⟩
        intro n
        rw [sub_zero]
        rcases n with (_|n)|n
        · rfl
        · exact (mz u).symm
        · exact (mz u).symm
      · intro r s
        have oo : O = addSeq O O := funext fun _ => (az z).symm
        exact Prod.ext (Prod.ext (dist u r.1 s.1) (Prod.ext
          (funext fun n => dist u (r.2.1 n) (s.2.1 n)) oo))
          (Prod.ext rfl (Prod.ext rfl oo))
      · intro r s
        have oo : O = fun _ => m r.1 z := funext fun _ => (mz r.1).symm
        exact Prod.ext (Prod.ext (swap u r.1 s.1) (Prod.ext
          (fb r.1 r.2.1 s.1 s.2.1) oo)) (Prod.ext rfl (Prod.ext rfl oo))
      · intro r s e
        exact Prod.ext (congrArg (fun p : Raw × Raw => p.2.1) e)
          (Prod.ext (funext fun n => inj (congrArg (fun p : Raw × Raw => p.1.2.1 n) e))
            (congrArg (fun p : Raw × Raw => p.2.2.1) e))
      · rintro ⟨⟨b,f,g⟩,c,h,k⟩ hp hq hg
        have bc : b = m u c := hg 0
        have go : O = g := by
          funext n
          have e := hg (Int.ofNat (n+1))
          rw [sub_zero] at e
          exact (mz u).symm.trans e.symm
        have ko : O = k := by
          funext n
          have e := hg (Int.negSucc n)
          rw [sub_zero] at e
          exact inj ((mz u).trans e)
        obtain ⟨N,hN⟩ := hp.1
        change ∀ n, N ≤ n → f n = z at hN
        refine ⟨(c, fun n => m v (f n), h), ⟨⟨N, ?_⟩, hq.1⟩, ?_⟩
        · intro n hn
          change m v (f n) = z
          rw [hN n hn, mz]
        · exact Prod.ext (Prod.ext bc.symm (Prod.ext (funext fun n =>
            by rw [← assoc, uv, im] : (fun n => m u (m v (f n))) = f) go))
            (Prod.ext rfl (Prod.ext rfl ko))
    · rintro ne ⟨e, _, _, he, gen⟩
      have ez : e.1.1 = z := (he 0).trans (mz u)
      have ez' : e.2.1 = z := by
        have h := he (Int.negSucc 0)
        rw [show Int.negSucc 0 - (-1) = 0 by decide] at h
        change z = m u e.2.1 at h
        exact inj (h.symm.trans (mz u).symm)
      have test (f g) : glue (-1) ((z,f,O),(z,g,O)) := by
        intro n
        have left : c₁ (z,f,O) n = z := by rcases n with (_|n)|n <;> rfl
        have right (j) : c₂ (z,g,O) j = z := by rcases j with (_|j)|j <;> rfl
        rw [left, right, mz]
      obtain ⟨r,_,hr⟩ := gen _ ⟨fd i,fo⟩ ⟨fo,fo⟩ (test (delta i) O)
      obtain ⟨s,_,hs⟩ := gen _ ⟨fo,fo⟩ ⟨fd i,fo⟩ (test O (delta i))
      have rx : a (m r.1 (e.1.2.1 0)) (m e.1.1 (r.2.1 0)) = i :=
        congrArg (fun p : Raw × Raw => p.1.2.1 0) hr
      have ry : a (m r.1 (e.2.2.1 0)) (m e.2.1 (r.2.2 0)) = z :=
        congrArg (fun p : Raw × Raw => p.2.2.1 0) hr
      have sy : a (m s.1 (e.2.2.1 0)) (m e.2.1 (s.2.2 0)) = i :=
        congrArg (fun p : Raw × Raw => p.2.2.1 0) hs
      rw [ez, zm, az] at rx
      rw [ez', zm, az] at ry sy
      exact obstruction ne _ _ _ _ rx ry sy
    · rintro ne ⟨e, _, _, _, gen⟩
      have test (b c) : glue 1 ((m u b,O,delta (m u c)),(c,O,delta b)) := by
        intro n
        rcases n with (_|(_|n))|n
        · rfl
        · rfl
        · rw [show Int.ofNat (n+1+1) - 1 = Int.ofNat (n+1) by simp [Int.ofNat_eq_coe]]
          exact (mz u).symm
        · rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
          exact (mz u).symm
      obtain ⟨r,_,hr⟩ := gen _ ⟨fo,fd _⟩ ⟨fo,fd _⟩ (test v z)
      obtain ⟨s,_,hs⟩ := gen _ ⟨fo,fd _⟩ ⟨fo,fd _⟩ (test z i)
      exact obstruction ne r.1 s.1 e.1.1 e.2.1
        ((congrArg (fun p : Raw × Raw => p.1.1) hr).trans uv)
        (congrArg (fun p : Raw × Raw => p.2.1) hr)
        (congrArg (fun p : Raw × Raw => p.2.1) hs)
