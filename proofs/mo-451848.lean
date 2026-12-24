import OMAStatements.S_mo_451848
import Mathlib

-- Problem: mo-451848
-- Upstream: https://mathoverflow.net/questions/451848
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_451848.main := by
  constructor
  · intro R z o a m n aa ac az an ma mc mo md
    let : Zero R := ⟨z⟩
    let : One R := ⟨o⟩
    let : Add R := ⟨a⟩
    let : Neg R := ⟨n⟩
    let : Mul R := ⟨m⟩
    let : AddCommGroup R := {
      zero := z
      add := a
      neg := n
      add_assoc := aa
      add_comm := ac
      zero_add := az
      add_zero := fun x => (ac x z).trans (az x)
      neg_add_cancel := an
      nsmul := nsmulRec
      zsmul := zsmulRec
    }
    have mz (x : R) : m x z = z := by
      have h := md x z z
      rw [az] at h
      exact add_left_cancel (a := m x z) (h.symm.trans (add_zero _).symm)
    let : CommRing R := {
      mul_zero := mz
      zero_mul := fun x => (mc z x).trans (mz x)
      mul_assoc := ma
      mul_comm := mc
      one_mul := mo
      mul_one := fun x => (mc x o).trans (mo x)
      left_distrib := md
      right_distrib := fun x y t => by
        change m (a x y) t = a (m x t) (m y t)
        rw [mc, md, mc t x, mc t y]
    }
    intro S D F W fo fa fn fm wf wz wa wn wm wo wp T I O Q s hs hc
    have iz : I s 0 := ⟨0, fun _ => 0, by simp, rfl⟩
    have ia : ∀ {x y}, I s x → I s y → I s (x + y) := by
      rintro x y ⟨k, f, hf, rfl⟩ ⟨l, g, hg, rfl⟩
      let t := fun i => if i < k then f i else g (i-k)
      refine ⟨k+l, t, ?_, ?_⟩
      · intro i hi
        unfold t
        split
        · exact hf i ‹_›
        · exact hg _ (by omega)
      · have h : ∀ j ≤ k, S j f = S j t := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
            change a (S j f) (f j) = a (S j t) (t j)
            rw [ih (by omega), show t j = f j from if_pos (by omega)]
        clear hg
        induction l with
        | zero => exact (add_zero (S k f)).trans (h k le_rfl)
        | succ l ih =>
          change S k f + (S l g + g l) = S (k+l) t + t (k+l)
          rw [← add_assoc, ih, show t (k+l) = g l by simp [t]]
    have liftI (U : R → Prop) (uz : U 0)
        (ua : ∀ x y, U x → U y → U (x+y)) (ut : ∀ x, T s x → U x) :
        ∀ x, I s x → U x := by
      rintro _ ⟨k, f, hf, rfl⟩
      induction k with
      | zero => exact uz
      | succ k ih => exact ua _ _ (ih fun i hi => hf i (by omega)) (ut _ (hf k (by omega)))
    have ti (x) (hx : T s x) : I s x :=
      ⟨1, fun _ => x, fun _ _ => hx, (zero_add x).symm⟩
    have im (r : R) : ∀ x, I s x → I s (r*x) := by
      apply liftI (fun x => I s (r*x))
      · rw [mul_zero]; exact iz
      · intro x y hx hy
        rw [mul_add]
        exact ia hx hy
      · rintro _ ⟨f,e,hf,rfl⟩
        exact ti _ ⟨f,r*e,hf,mul_left_comm r (D s f) e⟩
    have ine {x} (hx : I s x) : I s (-x) := by
      simpa only [neg_one_mul] using im (-1) x hx
    have ofF (x) (h : F x) : O s x := ⟨x,0,h,iz,(add_zero x).symm⟩
    have ofI (x) (h : I s x) : O s x := ⟨0,x,wf _ wz,h,(zero_add x).symm⟩
    have qw (x) (h : W x) : Q s x := ⟨x,0,h,iz,(add_zero x).symm⟩
    have qi (x) (h : I s x) : Q s x := ⟨0,x,wz,h,(zero_add x).symm⟩
    have qo : ∀ x, Q s x → O s x := by
      rintro _ ⟨x,y,h,k,rfl⟩
      exact ⟨x,y,wf _ h,k,rfl⟩
    have qa : ∀ x y, Q s x → Q s y → Q s (x+y) := by
      rintro _ _ ⟨x,b,h,i,rfl⟩ ⟨y,c,k,j,rfl⟩
      exact ⟨x+y,b+c,wa _ _ h k,ia i j,add_add_add_comm x b y c⟩
    have qn : ∀ x, Q s x → Q s (-x) := by
      rintro _ ⟨x,b,h,i,rfl⟩
      exact ⟨-x,-b,wn _ h,ine i,neg_add x b⟩
    have qf (x) (h : F x) : Q s x ↔ W x := by
      refine ⟨?_, qw x⟩
      rintro ⟨y,b,k,i,rfl⟩
      apply wa _ _ k
      apply hc _ _ i
      have u : F (-y + (y + b)) := fa _ _ (fn _ (wf _ k)) h
      rwa [neg_add_cancel_left] at u
    have remn (x b y c : R) (i : I s b) (j : I s c) :
        ∃ d, I s d ∧ (x+b)*(y+c) = x*y+d := by
      exact ⟨x*c + (y+c)*b, ia (im _ _ j) (im _ _ i), by ring⟩
    have oa : ∀ x y, O s x → O s y → O s (x+y) := by
      rintro _ _ ⟨x,b,h,i,rfl⟩ ⟨y,c,k,j,rfl⟩
      exact ⟨x+y,b+c,fa _ _ h k,ia i j,add_add_add_comm x b y c⟩
    have on' : ∀ x, O s x → O s (-x) := by
      rintro _ ⟨x,b,h,i,rfl⟩
      exact ⟨-x,-b,fn _ h,ine i,neg_add x b⟩
    have om : ∀ x y, O s x → O s y → O s (x*y) := by
      rintro _ _ ⟨x,b,h,i,rfl⟩ ⟨y,c,k,j,rfl⟩
      obtain ⟨d,l,e⟩ := remn x b y c i j
      exact ⟨x*y,d,fm _ _ h k,l,e⟩
    have qm : ∀ x y, O s x → Q s y → Q s (x*y) := by
      rintro _ _ ⟨x,b,h,i,rfl⟩ ⟨y,c,k,j,rfl⟩
      obtain ⟨d,l,e⟩ := remn x b y c i j
      exact ⟨x*y,d,wm _ _ h k,l,e⟩
    constructor
    · refine ⟨⟨ofF _ fo,oa,on',om,ofF,ofI⟩,
        ⟨qo,qw _ wz,qa,qn,qm,qf,fun h => wo ((qf _ fo).mp h),?_⟩,?_⟩
      · rintro _ _ ⟨x,b,h,i,rfl⟩ ⟨y,c,k,j,rfl⟩ hq
        obtain ⟨d,l,e⟩ := remn x b y c i j
        have u : Q s ((x+b)*(y+c) + -d) := qa _ _ hq (qi _ (ine l))
        rw [e, add_neg_cancel_right] at u
        exact (wp _ _ h k ((qf _ (fm _ _ h k)).mp u)).imp
          (fun v => ⟨x,b,v,i,rfl⟩) (fun v => ⟨y,c,v,j,rfl⟩)
      · rintro H _ ⟨x,b,h,i,rfl⟩ he
        obtain ⟨y,c,k,j,e⟩ := H x h (fun v => he ⟨x,b,v,i,rfl⟩)
        refine ⟨y,c + -(y*b),ofF _ k,⟨c,_,j,ine (im y b i),rfl⟩,?_⟩
        change (x+b)*y + (c + -(y*b)) = o
        exact (show (x+b)*y + (c + -(y*b)) = x*y+c by ring).trans e
    have dw (f : ℕ → R) (hf : ∀ i, i < s → W (f i)) : W (D s f) := by
      have df : ∀ k ≤ s, F (D k f) := by
        intro k hk
        induction k with
        | zero => exact fo
        | succ k ih => exact fm _ _ (ih (by omega)) (wf _ (hf k (by omega)))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      rw [hk]
      exact wm _ _ (df k (by omega)) (hf k (by omega))
    have uniq (U : R → Prop) (uo : ∀ x, U x → O s x)
        (ua : ∀ x y, U x → U y → U (x+y)) (un : ∀ x, U x → U (-x))
        (um : ∀ x y, O s x → U y → U (x*y))
        (up : ∀ x y, O s x → O s y → U (x*y) → U x ∨ U y)
        (uf : ∀ x, F x → (U x ↔ W x)) : ∀ x, U x ↔ Q s x := by
      have uw (x) (h : W x) := (uf x (wf x h)).mpr h
      have ui : ∀ x, I s x → U x := by
        apply liftI U (uw _ wz) ua
        intro x hx
        have ox := ofI x (ti x hx)
        suffices u : U (x*x) from (up _ _ ox ox u).elim id id
        obtain ⟨f,e,hf,he⟩ := hx
        have u := um _ _ (ofI _ (im e x (ti x ⟨f,e,hf,he⟩))) (uw _ (dw f hf))
        change x = D s f * e at he
        rw [show x*x = e*x*D s f by rw [he]; ring]
        exact u
      intro x
      constructor
      · intro h
        obtain ⟨y,b,k,i,rfl⟩ := uo x h
        have u : U (y+b + -b) := ua _ _ h (un _ (ui _ i))
        rw [add_neg_cancel_right] at u
        exact ⟨y,b,(uf _ k).mp u,i,rfl⟩
      · rintro ⟨y,b,k,i,rfl⟩
        exact ua _ _ (uw _ k) (ui _ i)
    have contract (P : R → Prop)
        (pa : ∀ x y, P x → P y → P (x+y)) (pn : ∀ x, P x → P (-x))
        (pm : ∀ x y, P y → P (x*y))
        (pp : ∀ x y, P (x*y) → P x ∨ P y)
        (pf : ∀ x, F x → (P x ↔ W x)) : ∀ x, (P x ∧ O s x) ↔ Q s x := by
      apply uniq (fun x => P x ∧ O s x) (fun _ h => h.2)
      · exact fun _ _ h k => ⟨pa _ _ h.1 k.1,oa _ _ h.2 k.2⟩
      · exact fun _ h => ⟨pn _ h.1,on' _ h.2⟩
      · exact fun _ _ h k => ⟨pm _ _ k.1,om _ _ h k.2⟩
      · exact fun _ _ h k u => (pp _ _ u.1).imp (fun v => ⟨v,h⟩) (fun v => ⟨v,k⟩)
      · exact fun x h => ⟨fun u => (pf x h).mp u.1,fun u => ⟨(pf x h).mpr u,ofF x h⟩⟩
    refine ⟨⟨uniq,contract⟩,?_⟩
    intro M Z A L zz lz la al ml tors
    refine ⟨?_,fun r h => lz r (qo r h),?_,?_,?_⟩
    · intro v
      constructor
      · exact fun h => ⟨fun r k => h r (qw r k),fun r k => h r (qi r k)⟩
      · rintro ⟨h,k⟩ _ ⟨x,b,u,i,rfl⟩
        rw [al _ _ _ (ofF _ (wf _ u)) (ofI _ i), h _ u, k _ i, zz]
    · intro v w h k r u
      rw [la _ _ _ (qo _ u), h _ u, k _ u, zz]
    · intro r v h k t u
      rw [← ml _ _ _ (qo _ u) h, mc]
      exact k _ (qm _ _ h u)
    · intro P B pA pN pM pP pF bA bN bM bP bF v
      have e : (fun r => P r ∧ O s r) = (fun r => B r ∧ O s r) :=
        funext fun r => propext ((contract P pA pN pM pP pF r).trans
          (contract B bA bN bM bP bF r).symm)
      rw [e]
  · intro p hp P B O Q J
    have h1 : ¬ (p : ℤ) ∣ 1 := by
      exact_mod_cast (show ¬ p ∣ 1 from fun h => hp.ne_one (Nat.dvd_one.mp h))
    refine ⟨⟨(0,1),dvd_zero _,h1⟩,⟨(1,0),?_,?_⟩,?_⟩
    · intro r hr
      exact ⟨dvd_mul_of_dvd_left hr _, by simp⟩
    · intro h
      exact h1 (by simpa using (h (1,0) (dvd_zero _)).1)
    intro s hs
    let d : ℤ := ↑(p^s : ℕ)
    have hd : (p : ℤ) ∣ d := by
      unfold d
      exact_mod_cast (dvd_pow_self p (show s ≠ 0 by omega))
    have dn : d ≠ 0 := by unfold d; exact_mod_cast pow_ne_zero s hp.ne_zero
    have diff (z) (h : O s z) : (p : ℤ) ∣ z.1 - z.2 := hd.trans h
    have od : O s (d,0) := by change d ∣ d - 0; simp
    have nd : ¬ J s (d,0) := by
      rintro ⟨⟨x,y⟩,h,e⟩
      change d ∣ x-y at h
      change (d,(0 : ℤ)) = ((p : ℤ)*x,(p : ℤ)*y) at e
      obtain ⟨u,v⟩ := Prod.mk.inj e
      obtain ⟨k,hk⟩ := h
      apply h1
      refine ⟨k, mul_left_cancel₀ dn ?_⟩
      calc
        d * 1 = (p : ℤ)*(x-y) := by rw [mul_sub, ← u, ← v]; ring
        _ = d * (p*k) := by rw [hk]; ring
    refine ⟨?_,?_,od,nd,?_,?_,?_⟩
    · intro z
      refine ⟨fun ⟨h,k⟩ => ⟨k,h,?_⟩, fun h => ⟨h.2.1,h.1⟩⟩
      simpa using dvd_sub (show (p : ℤ) ∣ z.1 from h) (diff z k)
    · intro z
      refine ⟨fun ⟨h,k⟩ => ⟨k,?_,h⟩, fun h => ⟨h.2.2,h.1⟩⟩
      simpa using dvd_add (diff z k) (show (p : ℤ) ∣ z.2 from h)
    · intro r h
      obtain ⟨k,hk⟩ := h.2.1
      refine ⟨(k*d,0),?_,?_⟩
      · change d ∣ k*d - 0
        rw [sub_zero]
        exact dvd_mul_left _ _
      · change (r.1*d,r.2*0) = ((p : ℤ)*(k*d),(p : ℤ)*0)
        rw [hk,mul_assoc,mul_zero,mul_zero]
    · change d ∣ (1 : ℤ) - 1
      simp
    · intro h
      exact nd (by simpa using h (d,0) ⟨od,hd,dvd_zero _⟩)
