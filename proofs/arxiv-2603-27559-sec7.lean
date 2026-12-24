import OMAStatements.S_arxiv_2603_27559_sec7
import Mathlib
-- ID: arxiv-2603-27559-sec7
-- UTC: 2026-12-23T01:05:15Z
-- SHA: 5503118f272582320e5c6b45b9e4816061c4219e
-- Upstream main: 4d353f8b8b56901b1013fe6e0658a379b47ed2fb
-- Model: GPT-6

open OMA.S_arxiv_2603_27559_sec7
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_27559_sec7.main := by
  classical
  -- Connectivity forces the sheet map to be uniform or to identify the two sheets at every vertex.
  have layers {n : ℕ} {A B : Fin n → Fin n → Prop} (ca : Connected A)
      (e : (Fin n × Bool) ≃ (Fin n × Bool))
      (he : ∀ x y, CDC A x y ↔ CDC B (e x) (e y)) (r : Fin n) :
      (∀ x b, (e (x,b)).2 = (e (r,b)).2) ∨
      (∀ x b, (e (x,b)).2 = (e (x,false)).2) := by
    let c := fun x b => (e (x,b)).2
    have flip (x y) (a : A x y) (b : Bool) : c y (!b) = !(c x b) := by
      have h : c x b ≠ c y (!b) := ((he (x,b) (y,!b)).mp ⟨by simp, a⟩).1
      revert h
      cases c x b <;> cases c y (!b) <;> decide
    have prop (P : Fin n → Prop) (h : P r) (s : ∀ x y, A x y → P x → P y) (y) : P y := by
      obtain ⟨m,u,hu,hv,hw⟩ := ca r y
      have q (i) (hi : i ≤ m) : P (u i) := by
        induction i with
        | zero => rwa [hu]
        | succ i ih => exact s _ _ (hw i hi) (ih (by omega))
      rw [← hv]
      exact q m le_rfl
    by_cases h : c r false = c r true
    · right
      have eq := prop (fun x => c x false = c x true) h (by
        intro x y a b
        simpa using (flip x y a true).trans ((congrArg Bool.not b.symm).trans (flip x y a false).symm))
      intro x b
      cases b
      · rfl
      · exact (eq x).symm
    · left
      apply prop (fun x => ∀ b, c x b = c r b) (by simp)
      intro x y a hx b
      have q := flip x y a (!b)
      rw [Bool.not_not,hx] at q
      rw [q]
      revert h
      cases b <;> simp only [Bool.not_false,Bool.not_true] <;> cases c r false <;> cases c r true <;> decide
  have pair : ∀ (n : ℕ) (A B : Fin n → Fin n → Prop),
      Connected A → Connected B → ∀ e : (Fin n × Bool) ≃ (Fin n × Bool),
      (∀ x y, CDC A x y ↔ CDC B (e x) (e y)) →
      (∀ f : Fin n ≃ Fin n, (∀ x y, A x y ↔ B (f x) (f y)) → ∀ x, f x = x) →
      (∃ x, e x ≠ x) → (∃ x, e x ≠ (x.1, !x.2)) →
      ∃ f g : Fin n ≃ Fin n, (∀ x y, A x y ↔ B (f x) (g y)) ∧ f ≠ g := by
    intro n A B ca cb e he rigid hn hs
    obtain ⟨⟨r,t⟩,hr⟩ := hn
    have bad (fix : ∀ x b, (e (x,b)).1 = x) : False := by
      have neq (x) : (e (x,false)).2 ≠ (e (x,true)).2 := by
        intro h
        have := e.injective (Prod.ext ((fix x false).trans (fix x true).symm) h)
        simp at this
      rcases layers ca e he r with h|h
      · have q := neq r
        obtain ⟨⟨s,u⟩,hu⟩ := hs
        apply hr
        apply Prod.ext (fix r t)
        have w : (e (r,u)).2 ≠ !u := fun a => hu (Prod.ext (fix s u) ((h s u).trans a))
        revert q w
        cases u <;> cases t <;> simp only <;> cases (e (r,false)).2 <;> cases (e (r,true)).2 <;> decide
      · exact neq r (h r true).symm
    rcases layers ca e he r with h|h
    · have diff : (e (r,false)).2 ≠ (e (r,true)).2 := by
        intro a
        obtain ⟨⟨x,b⟩,q⟩ := e.surjective (r,!(e (r,false)).2)
        have w := h x b
        rw [q] at w
        cases b <;> simp [← a] at w
      let f (b : Bool) := Equiv.ofBijective (fun x => (e (x,b)).1)
        (Finite.injective_iff_bijective.mp (by
          intro x y a
          exact congrArg Prod.fst (e.injective (Prod.ext a ((h x b).trans (h y b).symm)))))
      have rel (x y) : A x y ↔ B (f false x) (f true y) := by
        have q := he (x,false) (y,true)
        simp [CDC,h,diff] at q
        exact q
      refine ⟨_,_,rel,fun a => bad ?_⟩
      rw [a] at rel
      intro x b
      change f b x = x
      cases b <;> simp [a,rigid _ rel]
    · exfalso
      have inv : ∀ x y, CDC B x y ↔ CDC A (e.symm x) (e.symm y) := by
        intro x y
        simpa using (he (e.symm x) (e.symm y)).symm
      rcases layers cb e.symm inv r with z|z
      · have w (b) := z (e (r,b)).1 (e (r,b)).2
        simp only [Prod.mk.eta,Equiv.symm_apply_apply] at w
        simp only [h] at w
        exact Bool.false_ne_true ((w false).trans (w true).symm)
      let d := fun x => (e (x,false)).2
      have back (x b) : (e.symm ((e (x,b)).1,false)).2 = b := by
        rw [← z _ (e (x,b)).2]
        simp
      apply bad
      intro v t
      let u := fun x => xor (d x) (xor (d v) t)
      have ii : Function.Injective (fun x => (e (x,u x)).1) := by
        intro x y a
        have w := back x (u x)
        dsimp only at a
        rw [a,back] at w
        have q : d x = d y := by
          unfold u at w
          revert w
          generalize xor (d v) t = b
          cases d x <;> cases d y <;> cases b <;> decide
        exact congrArg Prod.fst (e.injective (Prod.ext a ((h x _).trans (q.trans (h y _).symm))))
      let f := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ii)
      have rel (x y) : A x y ↔ B (f x) (f y) := by
        have w : u x ≠ u y ↔ d x ≠ d y := by
          unfold u
          generalize xor (d v) t = b
          cases d x <;> cases d y <;> cases b <;> decide
        constructor
        · intro a
          have l := ((he (x,false) (y,true)).mp ⟨by simp,a⟩).1
          rw [h y] at l
          exact ((he (x,u x) (y,u y)).mp ⟨w.mpr l,a⟩).2
        · intro a
          have l := ((inv (f x,false) (f y,true)).mp ⟨by simp,a⟩).1
          rw [z (f y) true] at l
          change (e.symm ((e (x,u x)).1,false)).2 ≠ (e.symm ((e (y,u y)).1,false)).2 at l
          rw [back,back] at l
          exact ((he (x,u x) (y,u y)).mpr ⟨by rw [h x,h y]; exact w.mp l,a⟩).2
      have q := rigid f rel v
      change (e (v,u v)).1 = v at q
      simpa [u] using q
  -- Color by parity of paths to a common chosen representative of each component.
  have oddLoop {V : Type} (R : V → V → Prop) (sym : ∀ x y, R x y → R y x)
      (nc : ¬ ∃ c : V → Prop, ∀ x y, R x y → (c x ↔ ¬c y)) :
      ∃ k : ℕ, k % 2 = 1 ∧ ∃ u : ℕ → V, u k = u 0 ∧
        (∀ i, i < k → R (u i) (u (i+1))) ∧
        ∀ i j, i < k → j < k → u i = u j → i = j := by
    let W := fun (x y : V) (m : ℕ) => ∃ u : ℕ → V, u 0 = x ∧ u m = y ∧
      ∀ i, i < m → R (u i) (u (i+1))
    have step {x y z m} (a : R x y) (b : W y z m) : W x z (m+1) := by
      obtain ⟨u,rfl,rfl,h⟩ := b
      refine ⟨fun i => if i = 0 then x else u (i-1),by simp,by simp,?_⟩
      rintro (_|i) hi
      · simpa using a
      · simpa using h i (by omega)
    let L := fun m => m % 2 = 1 ∧ ∃ x, W x x m
    have ex : ∃ m, L m := by
      by_contra no
      let S := fun x => {y | ∃ m, W x y m}
      have ne (x) : (S x).Nonempty := ⟨x,0,fun _ => x,rfl,rfl,by simp⟩
      let r := fun x => (ne x).choose
      have par (x y m n) (p : W x y m) (q : W x y n) : m % 2 = n % 2 := by
        by_contra d
        obtain ⟨u,ux,uy,hu⟩ := p
        obtain ⟨v,vx,vy,hv⟩ := q
        apply no
        refine ⟨m+n,by omega,x,fun i => if i ≤ m then u i else v (m+n-i),by simp [ux],?_,?_⟩
        · dsimp only; split
          · have : n = 0 := by omega
            subst n
            simpa [uy,← vy] using vx
          · simp [vx]
        intro i hi
        dsimp only
        split_ifs with a b b
        · exact hu i (by omega)
        · have : i = m := by omega
          subst i
          rw [uy,← vy]
          apply sym
          convert hv (n-1) (by omega) using 1 <;> congr 1 <;> omega
        · omega
        · apply sym
          convert hv (m+n-(i+1)) (by omega) using 1
          congr 1
          omega
      apply nc
      refine ⟨fun x => ∃ m, W x (r x) m ∧ m % 2 = 0,?_⟩
      intro x y a
      have eq : S x = S y := by
        ext z
        exact ⟨fun ⟨_,p⟩ => ⟨_,step (sym _ _ a) p⟩,fun ⟨_,p⟩ => ⟨_,step a p⟩⟩
      have re : r x = r y := by
        unfold r
        generalize_proofs hx hy
        revert hx
        rw [eq]
        intros
        rfl
      obtain ⟨m,p⟩ : ∃ m, W y (r y) m := (ne y).choose_spec
      dsimp only
      rw [re]
      constructor
      · rintro ⟨i,u,h⟩ ⟨j,v,g⟩
        have := par _ _ _ _ u (step a v)
        omega
      · intro h
        exact ⟨_,step a p,by have : m % 2 ≠ 0 := fun t => h ⟨m,p,t⟩; omega⟩
    let k := Nat.find ex
    obtain ⟨ho,x,u,hx,hy,h⟩ := Nat.find_spec ex
    change k % 2 = 1 at ho
    change u k = x at hy
    change ∀ i, i < k → R (u i) (u (i+1)) at h
    refine ⟨k,ho,u,hy.trans hx.symm,h,?_⟩
    suffices ∀ i j, i < j → j < k → u i ≠ u j by
      intro i j hi hj e
      exact le_antisymm (le_of_not_gt (fun l => this _ _ l hi e.symm))
        (le_of_not_gt (fun l => this _ _ l hj e))
    intro i j ij hj e
    have min (m) (l : L m) : k ≤ m := Nat.find_min' ex l
    by_cases o : (j-i) % 2 = 1
    · have := min (j-i) ⟨o,u i,fun t => u (i+t),rfl,by dsimp only; rw [Nat.add_sub_of_le ij.le,e],
        fun t ht => h (i+t) (by omega)⟩
      omega
    · have l : L (k-(j-i)) := by
        refine ⟨by omega,x,fun t => if t < i then u t else u (t+(j-i)),?_,?_,?_⟩
        · dsimp only; split
          · exact hx
          · have : i = 0 := by omega
            subst i
            simpa using e.symm.trans hx
        · dsimp only; rw [if_neg (by omega), Nat.sub_add_cancel (by omega),hy]
        intro t ht
        dsimp only
        split_ifs with a b b
        · exact h t (by omega)
        · rw [show t+1+(j-i) = j by omega,← e,← show t+1 = i by omega]
          exact h t (by omega)
        · omega
        · rw [show t+1+(j-i) = t+(j-i)+1 by omega]
          exact h _ (by omega)
      have := min _ l
      omega
  let Short := fun {n : ℕ} (A : Fin n → Fin n → Prop) k (need : Prop) =>
    Nonempty (Cycle A k) ∧ (need → HasTwo A k)
  have core (n : ℕ) (A B : Fin n → Fin n → Prop) (sa : Simple A) (sb : Simple B)
      (f g : Fin n ≃ Fin n) (rel : ∀ x y, A x y ↔ B (f x) (g y)) (ne : f ≠ g)
      (need : Prop) (rig : ∀ e : Fin n ≃ Fin n, (∀ x y, A x y ↔ B (e x) (e y)) →
        ¬need ∧ ∀ x, e x = x) :
      ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
        ((Short A k need ∧ Nonempty (Cycle B (2*k))) ∨
         (Short B k need ∧ Nonempty (Cycle A (2*k)))) := by
    let p : Equiv.Perm (Fin n) := f.trans g.symm
    let q := fun (i : ℤ) (x : Fin n) => (p ^ i) x
    have qa (i j x) : q i (q j x) = q (i+j) x := by simp [q,zpow_add]
    have q0 (x) : q 0 x = x := by simp [q]
    have qi (i) : Function.Injective (q i) := (p ^ i).injective
    have base (x y) : A x (q 1 y) ↔ B (f x) (f y) := by
      rw [rel]
      simp [q,p]
    have move (x y) : A (q 1 x) y ↔ A x (q 1 y) :=
      (sa.2 _ _).trans ((base y x).trans ((sb.2 _ _).trans (base x y).symm))
    have mv (i : ℤ) (x y) : A (q i x) y ↔ A x (q i y) := by
      induction i using Int.induction_on generalizing x y with
      | zero => simp [q0]
      | succ i ih =>
        rw [add_comm,← qa,move,ih,qa,add_comm]
      | pred i ih =>
        have w := ih x (q (-1) y)
        rw [qa, show -(i : ℤ) + -1 = -(i : ℤ) - 1 by omega] at w
        have l := move (q (-(i:ℤ)-1) x) (q (-1) y)
        rw [qa,qa,add_neg_cancel,q0,show (1:ℤ)+ (-(i : ℤ)-1) = -(i : ℤ) by omega] at l
        exact l.symm.trans w
    -- For cousins, an odd power removes all odd orbits. For asymmetry keep every moved point.
    have chooseM : ∃ M : ℕ, M % 2 = 1 ∧
        (¬need → M = 1) ∧ (need → ∀ x m, m % 2 = 1 → q (m : ℕ) x = x → q M x = x) := by
      by_cases nd : need
      · suffices ∀ s : Finset (Fin n), ∃ M : ℕ, M % 2 = 1 ∧
            ∀ x ∈ s, ∀ m : ℕ, m % 2 = 1 → q m x = x → q M x = x by
          obtain ⟨M,hM,h⟩ := this Finset.univ
          exact ⟨M,hM,by tauto,fun _ x => h x (by simp)⟩
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨1,rfl,by simp⟩
        | @insert x s _ ih =>
          obtain ⟨M,o,h⟩ := ih
          have mult (y) (a b : ℕ) (ha : q a y = y) : q (↑(a*b)) y = y := by
            induction b with
            | zero => simp [q0]
            | succ b ih => rw [Nat.mul_succ,Nat.cast_add,← qa,ha,ih]
          by_cases e : ∃ m : ℕ, m % 2 = 1 ∧ q m x = x
          · obtain ⟨m,om,w⟩ := e
            refine ⟨M*m,by rw [Nat.mul_mod,o,om],?_⟩
            intro y hy a oa u
            rcases Finset.mem_insert.mp hy with rfl|hy
            · rw [mul_comm]; exact mult _ _ _ w
            · exact mult _ _ _ (h y hy a oa u)
          · refine ⟨M,o,?_⟩
            intro y hy a oa u
            rcases Finset.mem_insert.mp hy with rfl|hy
            · exact (e ⟨a,oa,u⟩).elim
            · exact h y hy a oa u
      · exact ⟨1,rfl,fun _ => rfl,by tauto⟩
    obtain ⟨M,om,m1,kill⟩ := chooseM
    let act := fun x => q M x ≠ x
    let O := fun x => Set.range (fun i => q i x)
    have oq (i x) : O (q i x) = O x := by
      ext y
      exact ⟨fun ⟨j,h⟩ => ⟨j+i,(qa j i x).symm.trans h⟩,
        fun ⟨j,h⟩ => ⟨j-i,by dsimp only; rw [qa,sub_add_cancel]; exact h⟩⟩
    have same {x y} (e : O x = O y) : ∃ i, q i x = y := by
      change y ∈ O x
      rw [e]
      exact ⟨0,q0 y⟩
    have aq (i x) : act (q i x) ↔ act x := by
      unfold act
      rw [qa,add_comm,← qa, (qi i).ne_iff]
    let R := fun X Y => ∃ x y, O x = X ∧ O y = Y ∧ act x ∧ act y ∧ A x y
    have rs : ∀ X Y, R X Y → R Y X := by
      rintro _ _ ⟨x,y,rfl,rfl,a,b,h⟩
      exact ⟨y,x,rfl,rfl,b,a,(sa.2 _ _).mp h⟩
    have nc : ¬ ∃ c : Set (Fin n) → Prop, ∀ X Y, R X Y → (c X ↔ ¬c Y) := by
      rintro ⟨c,hc⟩
      let a : ℤ := (M:ℤ)/2
      let b : ℤ := -1-a
      have ab : a-b = M := by unfold b a; omega
      have make (C : Set (Fin n) → Prop) (hc' : ∀ X Y, R X Y → (C X ↔ ¬C Y)) :
          ¬need ∧ ∀ x, f (q (if C (O x) then a else b) x) = x := by
        let t := fun x => if C (O x) then a else b
        have ii : Function.Injective (fun x => f (q (t x) x)) := by
          intro x y e
          have w := f.injective e
          have l := congrArg O w
          rw [oq,oq] at l
          have tt : t x = t y := by simp [t,l]
          rw [tt] at w
          exact qi _ w
        apply rig (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ii))
        intro x y
        change A x y ↔ B (f (q (t x) x)) (f (q (t y) y))
        rw [← base,mv,qa,qa]
        let j := t x + (1+t y)
        have opts : j = 0 ∨ j = M ∨ j = -(M:ℤ) := by
          unfold j t
          split_ifs <;> unfold b at * <;> omega
        have aux (z) (nz : ¬act z) : q j z = z := by
          have h : q M z = z := not_not.mp nz
          rcases opts with e|e|e
          · rw [e,q0]
          · rw [e,h]
          · rw [e]
            apply qi (M:ℤ)
            rw [qa,add_neg_cancel,q0,h]
        rw [add_assoc]
        change A x y ↔ A x (q j y)
        by_cases nx : act x
        · by_cases ny : act y
          · have zero (u v) (hu : act u) (hv : act v) (l : O u = O x) (m : O v = O y)
                (h : A u v) : j = 0 := by
              have w := hc' (O x) (O y) ⟨u,v,l,m,hu,hv,h⟩
              unfold j t
              rw [w]
              split_ifs <;> first | contradiction | unfold b; omega
            exact ⟨fun h => by rw [zero x y nx ny rfl rfl h,q0]; exact h,
              fun h => by rwa [zero x _ nx ((aq j y).mpr ny) rfl (oq j y) h,q0] at h⟩
          · rw [aux y ny]
        · rw [← mv,aux x nx]
      obtain ⟨nd,w⟩ := make c hc
      have l := (make (fun s => ¬c s) (fun X Y h => not_congr (hc X Y h))).2
      have aa : a = 0 := by unfold a; rw [m1 nd]; decide
      have bb : b = -1 := by unfold b; rw [aa]; simp
      apply ne
      apply Equiv.ext
      intro x
      have qx : q 0 x = q (-1) x := by
        have z := f.injective ((w x).trans (l x).symm)
        by_cases h : c (O x)
        · simpa only [h,if_true,not_true_eq_false,if_false,aa,bb] using z
        · simpa only [h,if_false,not_false_eq_true,if_true,aa,bb] using z.symm
      have z := congrArg (q 1) qx
      rw [qa,qa,add_zero,add_neg_cancel,q0] at z
      simpa [q,p] using congrArg g z
    obtain ⟨k,ok,U,uk,edges,dist⟩ := oddLoop R rs nc
    have pos : 0 < k := by omega
    obtain ⟨x,_,hx,_,_,_,_⟩ := edges 0 pos
    have lift (m : ℕ) (hm : m ≤ k) :
        ∃ u : ℕ → Fin n, (∀ i, i ≤ m → O (u i) = U i) ∧
        ∀ i, i < m → A (u i) (u (i+1)) := by
      induction m with
      | zero => exact ⟨fun _ => x,by simpa using hx,by simp⟩
      | succ m ih =>
        obtain ⟨v,hv,ev⟩ := ih (by omega)
        obtain ⟨y,z,hy,hz,_,_,a⟩ := edges m hm
        obtain ⟨i,hi⟩ := same ((hv m le_rfl).trans hy.symm)
        subst y
        refine ⟨fun j => if j ≤ m then v j else q i z,?_,?_⟩
        · intro j hj
          dsimp only
          split
          · exact hv j (by omega)
          · rw [oq,hz,show j = m+1 by omega]
        intro j hj
        dsimp only
        rw [if_pos (by omega)]
        split
        · exact ev j (by omega)
        · rw [show j = m by omega]
          exact (mv _ _ _).mp a
    obtain ⟨u,hu,eu⟩ := lift k le_rfl
    obtain ⟨t,ht⟩ := same ((hu 0 (by omega)).trans (uk.symm.trans (hu k le_rfl).symm))
    have active (i) (hi : i < k) : act (u i) := by
      obtain ⟨y,_,hy,_,a,_,_⟩ := edges i hi
      obtain ⟨j,hj⟩ := same ((hu i hi.le).trans hy.symm)
      exact (aq _ _).mp (hj.symm ▸ a : act (q j (u i)))
    have nz (i) (hi : i < k) : q 1 (u i) ≠ u i := by
      intro h
      apply active i hi
      have all (m : ℕ) : q m (u i) = u i := by
        induction m with
        | zero => simp [q0]
        | succ m ih => rw [Nat.cast_succ,← qa,h,ih]
      exact all M
    -- Half the smallest period moves every vertex of the lift.
    have period (nd : need) :
        ∃ r : ℤ, ∃ l : ℕ, l < k ∧ q (2*r) (u l) = u l ∧
          ∀ i, i < k → q r (u i) ≠ u i := by
      let P := fun m : ℕ => 0 < m ∧ ∃ i, i < k ∧ q m (u i) = u i
      have ex : ∃ m, P m := by
        refine ⟨orderOf p,orderOf_pos p,0,pos,?_⟩
        simp [q,pow_orderOf_eq_one]
      let m := Nat.find ex
      obtain ⟨hp,l,hl,eq⟩ : P m := Nat.find_spec ex
      have even : m % 2 = 0 := by
        by_contra e
        exact active l hl (kill nd _ m (by omega) eq)
      refine ⟨↑(m/2),l,hl,by rw [show (2:ℤ)*↑(m/2) = ↑m by omega,eq],?_⟩
      intro i hi h
      have : m ≤ m/2 := Nat.find_min' ex ⟨by omega,i,hi,h⟩
      omega
    have build (D : Fin n → Fin n → Prop) (sd : Simple D) (F : Fin n ≃ Fin n)
        (d : ℤ) (hd : ∀ x y, A x (q d y) ↔ D (F x) (F y)) :
        (∀ a : ℤ, t-d = 2*a → 3 ≤ k ∧ Short D k need) ∧
        (∀ a : ℤ, t-d = 2*a+1 → 3 ≤ k → Nonempty (Cycle D (2*k))) := by
      let s := fun (a : ℤ) (i : ℕ) => if i%2 = 0 then a else -d-a
      let v := fun a i => F (q (s a i) (u i))
      have step (a i) (hi : i < k) : D (v a i) (v a (i+1)) := by
        unfold v
        rw [← hd,mv,qa,qa,show s a i + d + s a (i+1) = 0 by unfold s; split_ifs <;> omega,q0]
        exact eu i hi
      have last (a) : v a k = v (t-d-a) 0 := by
        unfold v s
        rw [if_neg (by omega),if_pos rfl,← ht,qa,show -d-a+t = t-d-a by omega]
      have inj (a b i j) (hi : i < k) (hj : j < k) (e : v a i = v b j) : i = j := by
        have h := congrArg O (F.injective e)
        rw [oq,oq,hu i hi.le,hu j hj.le] at h
        exact dist _ _ hi hj h
      have sep (a b i) (ne' : q (b-a) (u i) ≠ u i) : v a i ≠ v b i := by
        intro e
        have h := F.injective e
        unfold s at h
        split_ifs at h with h0
        · apply ne'
          apply qi a
          rw [qa,show a+(b-a) = b by omega,h]
        · apply ne'
          apply qi (-d-b)
          rw [qa,show -d-b+(b-a) = -d-a by omega,h]
      have mk (w : ℕ → Fin n) (len : 3 ≤ k)
          (hw : ∀ i, ∃ a, w i = v a i)
          (sw : ∀ i, i < k → D (w i) (w (i+1))) (ew : w k = w 0) :
          ∃ c : Cycle D k, c.vertex = w := by
        refine ⟨⟨w,len,?_,fun i hi => sw i (by omega),?_⟩,rfl⟩
        · intro i j hi hj e
          obtain ⟨a,ha⟩ := hw i
          obtain ⟨b,hb⟩ := hw j
          rw [ha,hb] at e
          exact inj _ _ _ _ hi hj e
        · simpa only [Nat.sub_add_cancel pos,ew] using sw (k-1) (by omega)
      constructor
      · intro a ha
        have endA := last a
        rw [show t-d-a = a by omega] at endA
        have len : 3 ≤ k := by
          by_contra h
          have z := step a 0 pos
          rw [show 0+1 = k by omega,endA] at z
          exact sd.1 _ z
        obtain ⟨c,hc⟩ := mk (v a) len (fun _ => ⟨a,rfl⟩) (step a) endA
        refine ⟨len,⟨c⟩,?_⟩
        intro nd
        obtain ⟨r,l,hl,fix,free⟩ := period nd
        let b := a+r
        let e := a-r
        -- Reverse the offset at a vertex of minimum period to close the second lift.
        have cross : v b l = v e l := by
          unfold v
          apply congrArg F
          unfold s
          split
          · rw [show b = e+2*r by unfold b e; omega,← qa,fix]
          · rw [show -d-e = -d-b+2*r by unfold b e; omega,← qa,fix]
        let w := fun i => if i ≤ l then v b i else v e i
        have sw (i) (hi : i < k) : D (w i) (w (i+1)) := by
          unfold w
          split_ifs with h g g
          · exact step b i hi
          · rw [show i = l by omega,cross]
            exact step e l hl
          · omega
          · exact step e i hi
        have ew : w k = w 0 := by
          unfold w
          rw [if_neg (by omega),if_pos (Nat.zero_le _),last,show t-d-e = b by unfold b e; omega]
        obtain ⟨c',hc'⟩ := mk w len (by intro i; unfold w; split <;> exact ⟨_,rfl⟩) sw ew
        refine ⟨c,c',?_⟩
        intro i j hi hj eq
        rw [hc,hc'] at eq
        unfold w at eq
        split at eq
        · obtain rfl := inj _ _ _ _ hi hj eq
          exact sep a b i (by rw [show b-a = r by unfold b; omega]; exact free i hi) eq
        · obtain rfl := inj _ _ _ _ hi hj eq
          exact sep e a i (by rw [show a-e = r by unfold e; omega]; exact free i hi) eq.symm
      · intro a ha len
        let b := a+1
        have e1 : v a k = v b 0 := by rw [last,show t-d-a = b by unfold b; omega]
        have e2 : v b k = v a 0 := by rw [last,show t-d-b = a by unfold b; omega]
        have dis (i j) (hi : i < k) (hj : j < k) : v a i ≠ v b j := by
          intro h
          obtain rfl := inj _ _ _ _ hi hj h
          exact sep a b i (by rw [show b-a = 1 by unfold b; omega]; exact nz i hi) h
        let w := fun i => if i < k then v a i else v b (i-k)
        refine ⟨⟨w,by omega,?_,?_,?_⟩⟩
        · intro i j hi hj h
          unfold w at h
          split_ifs at h with l m m
          · exact inj _ _ _ _ l m h
          · exact (dis _ _ l (by omega) h).elim
          · exact (dis _ _ m (by omega) h.symm).elim
          · have := inj _ _ _ _ (by omega) (by omega) h
            omega
        · intro i hi
          unfold w
          split_ifs with l m m
          · exact step a i l
          · have h := step a i l
            rw [show i+1 = k by omega,e1] at h
            rwa [show i+1-k = 0 by omega]
          · omega
          · rw [show i+1-k = i-k+1 by omega]
            exact step b _ (by omega)
        · unfold w
          rw [if_neg (by omega),if_pos pos,show 2*k-1-k = k-1 by omega]
          have h := step b (k-1) (by omega)
          rwa [Nat.sub_add_cancel pos,e2] at h
    have a := build A sa (Equiv.refl _) 0 (by simp [q0])
    have b := build B sb f 1 base
    by_cases h : t % 2 = 0
    · obtain ⟨l,c⟩ := a.1 (t/2) (by omega)
      exact ⟨k,l,ok,Or.inl ⟨c,b.2 (t/2-1) (by omega) l⟩⟩
    · obtain ⟨l,c⟩ := b.1 (t/2) (by omega)
      exact ⟨k,l,ok,Or.inr ⟨c,a.2 (t/2) (by omega) l⟩⟩
  constructor
  · intro n A B sa sb ca cb no iso
    obtain ⟨e,he⟩ := iso
    have hn : ∃ x, e x ≠ x := by
      by_contra! h
      apply no
      refine ⟨Equiv.refl _,fun x y => ?_⟩
      simpa [CDC,h] using he (x,false) (y,true)
    have hs : ∃ x, e x ≠ (x.1,!x.2) := by
      by_contra! h
      apply no
      refine ⟨Equiv.refl _,fun x y => ?_⟩
      simpa [CDC,h] using he (x,false) (y,true)
    obtain ⟨f,g,rel,ne⟩ := pair n A B ca cb e he (fun j h => (no ⟨j,h⟩).elim) hn hs
    obtain ⟨k,l,o,h⟩ := core n A B sa sb f g rel ne True (fun j h => (no ⟨j,h⟩).elim)
    refine ⟨k,l,o,?_⟩
    exact h.imp (fun ⟨s,d⟩ => ⟨s.2 trivial,d⟩) (fun ⟨s,d⟩ => ⟨s.2 trivial,d⟩)
  · rintro n A sa ca ⟨asym,e,he,hn,hs⟩
    obtain ⟨f,g,rel,ne⟩ := pair n A A ca ca e he asym hn hs
    obtain ⟨k,l,o,h⟩ := core n A A sa sa f g rel ne False (fun j h => ⟨id,asym j h⟩)
    exact ⟨k,l,o,h.elim (fun p => ⟨p.1.1,p.2⟩) (fun p => ⟨p.1.1,p.2⟩)⟩
