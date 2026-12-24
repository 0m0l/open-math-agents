import OMAStatements.S_mo_193688
import Mathlib

/-!
In characteristic two use the reduced diagonal and fold. Their composite
vanishes. Test a secondary operation on cycles, including a first order
perturbation of the differential by the second rotation.
-/

open Matrix OMA.S_mo_193688 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193688.main) := by
  intro main
  suffices bad : ∀ (k : Type _) [Field k] [CharP k 2],
      ¬ Relation.EqvGen WeakEquiv (power k 2 1) (power k 2 0) by
    exact bad (ULift (ZMod 2)) (main 2 _)
  intro k _ _
  have two : (1 : k) + 1 = 0 := by
    rw [one_add_one_eq_two]
    simpa using (CharP.cast_eq_zero k 2)
  have twice {V : Type _} [AddCommGroup V] [Module k V] (x : V) : x + x = 0 := by
    simpa [add_smul] using congrArg (fun c : k => c • x) two
  have cancel {V : Type _} [AddCommGroup V] [Module k V] (x y : V) : x + (x + y) = y := by
    rw [← add_assoc, twice, zero_add]
  let D (X : Diagram k 2) (n : ℕ) := act X n 1 + LinearMap.id
  let E (X : Diagram k 2) (n : ℕ) := X.map (1 : Matrix (Fin n) (Fin n) k) 0 1 + LinearMap.id
  let a : Matrix (Fin 2) (Fin 1) k := !![1; 1]
  let b : Matrix (Fin 2) (Fin 1) k := !![1; 0]
  let c : Matrix (Fin 2) (Fin 1) k := !![0; 1]
  let A (X : Diagram k 2) := X.map a 0 0 + X.map b 0 0 + X.map c 0 0 +
    X.map (0 : Matrix (Fin 2) (Fin 1) k) 0 0
  let B (X : Diagram k 2) := X.map aᵀ 0 0 + X.map bᵀ 0 0 + X.map cᵀ 0 0 +
    X.map (0 : Matrix (Fin 1) (Fin 2) k) 0 0
  let P (X : Diagram k 2) := ∃ (x : X.obj 1) (y : X.obj 2) (z u : X.obj 1)
      (v : X.obj 2) (w : X.obj 1),
    (∀ t, D X 1 t ≠ x) ∧ D X 1 x = 0 ∧ D X 2 y = A X x ∧ D X 1 z = B X y + x ∧
    D X 1 u = E X 1 x ∧ D X 2 v = A X u + E X 2 y ∧ D X 1 w = B X v + u + E X 1 z
  have step (X Y : Diagram k 2) (h : WeakEquiv X Y) : P X ↔ P Y := by
    obtain ⟨hx, hy, f, hf, hg⟩ := h
    have comp {T : Diagram k 2} (ht : IsDiagram T) {l m n : ℕ}
        (L : Matrix (Fin m) (Fin l) k) (M : Matrix (Fin n) (Fin m) k)
        (i j r s : ZMod 2) (x : T.obj l) :
        T.map M r s (T.map L i j x) = T.map (M * L) (r+i) (s+j) x :=
      DFunLike.congr_fun (ht.2 L M i j r s).symm x
    have dd {T : Diagram k 2} (ht : IsDiagram T) (n) (x : T.obj n) :
        D T n (D T n x) = 0 := by
      simp only [D, act, LinearMap.add_apply, LinearMap.id_apply, map_add, comp ht,
        Matrix.one_mul, show (1 : ZMod 2) + 1 = 0 by decide, add_zero, ht.1]
      rw [add_comm x, twice]
    have da {T : Diagram k 2} (ht : IsDiagram T) (x) : D T 2 (A T x) = A T (D T 1 x) := by
      simp only [A, D, act, LinearMap.add_apply, map_add, comp ht, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add, LinearMap.id_apply]
      abel
    have db {T : Diagram k 2} (ht : IsDiagram T) (x) : D T 1 (B T x) = B T (D T 2 x) := by
      simp only [B, D, act, LinearMap.add_apply, map_add, comp ht, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add, LinearMap.id_apply]
      abel
    have ea {T : Diagram k 2} (ht : IsDiagram T) (x) : E T 2 (A T x) = A T (E T 1 x) := by
      simp only [A, E, LinearMap.add_apply, map_add, comp ht, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add, LinearMap.id_apply]
      abel
    have eb {T : Diagram k 2} (ht : IsDiagram T) (x) : E T 1 (B T x) = B T (E T 2 x) := by
      simp only [B, E, LinearMap.add_apply, map_add, comp ht, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add, LinearMap.id_apply]
      abel
    have de {T : Diagram k 2} (ht : IsDiagram T) (n x) : D T n (E T n x) = E T n (D T n x) := by
      simp only [D, act, E, LinearMap.add_apply, map_add, comp ht, Matrix.one_mul,
        add_zero, zero_add, LinearMap.id_apply]
      abel
    have ba {T : Diagram k 2} (ht : IsDiagram T) (x) : B T (A T x) = 0 := by
      have aa : aᵀ * a = 0 := by ext i j; simp [a, Matrix.mul_apply, Fin.sum_univ_two, two]
      have ab : aᵀ * b = 1 := by ext i j; simp [Matrix.one_apply, Subsingleton.elim i j, a,b, Matrix.mul_apply, Fin.sum_univ_two]
      have ac : aᵀ * c = 1 := by ext i j; simp [Matrix.one_apply, Subsingleton.elim i j, a,c, Matrix.mul_apply, Fin.sum_univ_two]
      have ba' : bᵀ * a = 1 := by ext i j; simp [Matrix.one_apply, Subsingleton.elim i j, a,b, Matrix.mul_apply, Fin.sum_univ_two]
      have bb : bᵀ * b = 1 := by ext i j; simp [Matrix.one_apply, Subsingleton.elim i j, b, Matrix.mul_apply, Fin.sum_univ_two]
      have bc : bᵀ * c = 0 := by ext i j; simp [b,c, Matrix.mul_apply, Fin.sum_univ_two]
      have ca : cᵀ * a = 1 := by ext i j; simp [Matrix.one_apply, Subsingleton.elim i j, a,c, Matrix.mul_apply, Fin.sum_univ_two]
      have cb : cᵀ * b = 0 := by ext i j; simp [b,c, Matrix.mul_apply, Fin.sum_univ_two]
      have cc : cᵀ * c = 1 := by ext i j; simp [Matrix.one_apply, Subsingleton.elim i j, c, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A,B,LinearMap.add_apply,map_add,comp ht,aa,ab,ac,ba',bb,bc,ca,cb,cc,
        Matrix.zero_mul,Matrix.mul_zero,add_zero]
      generalize T.map (0 : Matrix (Fin 1) (Fin 1) k) 0 0 x = r
      generalize T.map (1 : Matrix (Fin 1) (Fin 1) k) 0 0 x = s
      calc
        _ = (r+r)+(r+r)+(r+r)+(r+r)+(r+r)+(s+s)+(s+s)+(s+s) := by abel
        _ = 0 := by simp only [twice]
    have natf {m n} (L : Matrix (Fin n) (Fin m) k) (i j) (x : X.obj m) :
        f n (X.map L i j x) = Y.map L i j (f m x) :=
      DFunLike.congr_fun (hf L i j) x
    have fd (n x) : f n (D X n x) = D Y n (f n x) := by simp [D, act, natf]
    have fe (n x) : f n (E X n x) = E Y n (f n x) := by simp [E, natf]
    have fa (x) : f 2 (A X x) = A Y (f 1 x) := by simp [A, natf]
    have fb (x) : f 1 (B X x) = B Y (f 2 x) := by simp [B, natf]
    have trace {T : Diagram k 2} (ht : IsDiagram T) (n) (F : Module.End k (T.obj n))
        (hs : StableId T n F) (x) (h : D T n x = 0) : ∃ t, F x = D T n t + x := by
      obtain ⟨H, hh⟩ := hs
      have ax : act T n 1 x = x := by
        change act T n 1 x + x = 0 at h
        exact add_right_cancel (h.trans (twice x).symm)
      refine ⟨H x, ?_⟩
      have un : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
      have az : act T n 0 = LinearMap.id := ht.1 n
      rw [hh, un, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset _)),
        Finset.sum_singleton, neg_zero, show -(1 : ZMod 2) = 1 by decide, ax, az]
      simp only [D, LinearMap.add_apply, LinearMap.id_apply]
      abel
    clear comp natf hf
    have liftD (n) (u : X.obj n) (y : Y.obj n) (hu : D X n u = 0)
        (hy' : D Y n y = f n u) :
        ∃ x t, D X n x = u ∧ f n x = D Y n t + y := by
      obtain ⟨g, gc, gx, gy⟩ := hg n
      have gd (v) : D X n (g v) = g (D Y n v) := by
        simp only [D, LinearMap.add_apply, LinearMap.id_apply, map_add]
        exact congrArg (fun z => z + g v) (DFunLike.congr_fun (gc 1) v).symm
      obtain ⟨t, ht⟩ := trace hx n _ gx u hu
      change g (f n u) = _ at ht
      let r := g y + t
      have hr : D X n r = u := by
        simp only [r, map_add, gd, hy', ht]
        rw [add_comm _ u, add_assoc, twice, add_zero]
      let s := f n r + y
      have hs : D Y n s = 0 := by
        simp only [s, map_add, ← fd, hr, hy', twice]
      obtain ⟨q, hq⟩ := trace hy n _ gy s hs
      change f n (g s) = _ at hq
      refine ⟨r + g s, q, by rw [map_add, hr, gd, hs, map_zero, add_zero], ?_⟩
      rw [map_add, hq, add_left_comm]
      dsimp only [s]
      rw [cancel]
    clear hg trace dd
    constructor
    · rintro ⟨x,y,z,u,v,w,hx',h1,h2,h3,h4,h5,h6⟩
      refine ⟨f 1 x, f 2 y, f 1 z, f 1 u, f 2 v, f 1 w, ?_, ?_⟩
      · intro t ht
        obtain ⟨r, _, hr, _⟩ := liftD 1 x t h1 ht
        exact hx' r hr
      · simp only [← fd, h1,h2,h3,h4,h5,h6,map_zero,map_add,fa,fb,fe,and_self]
    · rintro ⟨i,j,l,m,o,p,hi,h1,h2,h3,h4,h5,h6⟩
      obtain ⟨x,r,dx,fx⟩ := liftD 1 0 i (map_zero _) (by rw [h1,map_zero])
      obtain ⟨y,s,dy,fy⟩ := liftD 2 (A X x) (j + A Y r)
        (by rw [da hx,dx,map_zero]) (by rw [map_add,h2,da hy,fa,fx,map_add,add_comm])
      obtain ⟨z,t,dz,fz⟩ := liftD 1 (B X y + x) (l + (B Y s + r))
        (by rw [map_add,db hx,dy,ba hx,dx,add_zero]) (by
          simp only [map_add,h3,db hy,fb,fy,fx,ba hy,add_zero]
          abel)
      obtain ⟨u,q,du,fu⟩ := liftD 1 (E X 1 x) (m + E Y 1 r)
        (by rw [de hx,dx,map_zero]) (by rw [map_add,h4,de hy,fe,fx,map_add,add_comm])
      obtain ⟨v,g,dv,fv⟩ := liftD 2 (A X u + E X 2 y) (o + (A Y q + E Y 2 s))
        (by rw [map_add,da hx,de hx,du,dy,ea hx,twice]) (by
          simp only [map_add,h5,da hy,de hy,fa,fe,fu,fy,ea hy]
          conv_rhs => rw [show ∀ a b c d e f : Y.obj 2,
            (a+(b+c))+(d+(e+f)) = (a+b)+(d+e)+(c+f) from fun _ _ _ _ _ _ => by abel]
          rw [twice,add_zero]
          abel)
      obtain ⟨w,_,dw,_⟩ := liftD 1 (B X v + u + E X 1 z) (p + (B Y g + q + E Y 1 t))
        (by
          simp only [map_add,db hx,de hx,dv,du,dz,eb hx,ba hx,zero_add]
          exact twice _) (by
          simp only [map_add,h6,db hy,de hy,fb,fe,fv,fu,fz,eb hy,ba hy,zero_add]
          have eq : ∀ a b c d e f g' h : Y.obj 1,
              (a+(b+c)+(d+(e+f)))+(g'+(h+(c+f))) =
              (a+b+d+e+g'+h)+((c+f)+(c+f)) := by intros; abel
          rw [eq,twice,add_zero]
          abel)
      refine ⟨x,y,z,u,v,w,?_,dx,dy,dz,du,dv,dw⟩
      rintro a' ha
      apply hi (r + f 1 a')
      rw [map_add,← fd,ha,fx,cancel]
  intro rel
  have iffP : ∀ {X Y}, Relation.EqvGen WeakEquiv X Y → (P X ↔ P Y) := by
    intro X Y h
    induction h with
    | rel X Y h => exact step X Y h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  clear step main
  let W := ZMod 2 → Fin 2
  let pair (i j : Fin 2) : W := fun r => if r = 0 then i else j
  have casesW (w : W) : w = pair (w 0) (w 1) := by
    funext r
    have hr : r = 0 ∨ r = 1 := by revert r; decide
    rcases hr with rfl | rfl <;> simp [pair]
  have sumW (f : W → k) : ∑ w, f w =
      f (pair 0 0) + f (pair 0 1) + f (pair 1 0) + f (pair 1 1) := by
    have un : (Finset.univ : Finset W) =
        {pair 0 0, pair 0 1, pair 1 0, pair 1 1} := by
      ext w
      rw [casesW w]
      generalize w 0 = i
      generalize w 1 = j
      fin_cases i <;> fin_cases j <;> simp
    rw [un, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  let F (t : ZMod 2) {m n} (L : Matrix (Fin n) (Fin m) k) (i j : ZMod 2)
      (x : (ZMod 2 → Fin m) → k) (w : ZMod 2 → Fin n) :=
    ∑ v : ZMod 2 → Fin m, (∏ r : ZMod 2, L (w r) (v (r+i+t*j))) * x v
  have ev (t : ZMod 2) {m n} (L : Matrix (Fin n) (Fin m) k) (i j : ZMod 2)
      (x : (ZMod 2 → Fin m) → k) (w : ZMod 2 → Fin n) :
      F t L i j x w =
        ∑ v, L (w 0) (v (i+t*j)) * L (w 1) (v (1+i+t*j)) * x v := by
    change (∑ v, (∏ r : ZMod 2, L (w r) (v (r+i+t*j))) * x v) = _
    have un : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [un]
    simp
  let U := (ZMod 2 → Fin 1) → k
  let V := W → k
  let R (t : ZMod 2) (x : V) : V := D (power k 2 t) 2 x
  let S (t : ZMod 2) (x : U) : V := A (power k 2 t) x
  let T (t : ZMod 2) (x : V) : U := B (power k 2 t) x
  have d1 (t : ZMod 2) (x : U) : D (power k 2 t) 1 x = 0 := by
    change (F t 1 1 0 x : U) + x = (0 : U)
    funext i
    rw [Pi.add_apply,ev,Fintype.sum_unique]
    rw [Subsingleton.elim (default : ZMod 2 → Fin 1) i, Pi.zero_apply]
    have same (r s : ZMod 2) : i r = i s := Subsingleton.elim _ _
    simp only [Matrix.one_apply, if_pos (same _ _), one_mul, twice]
  have d2 (t : ZMod 2) (x : V) (i j : Fin 2) :
      R t x (pair i j) = x (pair j i) + x (pair i j) := by
    change ((F t 1 1 0 x : V) + x) (pair i j) = _
    rw [Pi.add_apply,ev,sumW]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply,pair,show (1 : ZMod 2) + 1 = 0 by decide]
  have f0 (n : ℕ) (y : (ZMod 2 → Fin n) → k) :
      F 0 (1 : Matrix (Fin n) (Fin n) k) 0 1 y = y := by
      funext i
      rw [ev, Finset.sum_eq_single i]
      · simp [Matrix.one_apply]
      · intro j _ hj
        have h : i 0 ≠ j 0 ∨ i 1 ≠ j 1 := by
          by_contra! h
          apply hj
          funext r
          have hr : r = 0 ∨ r = 1 := by revert r; decide
          rcases hr with rfl | rfl
          · exact h.1.symm
          · exact h.2.symm
        rcases h with h | h <;> simp [Matrix.one_apply,h]
      · simp
  have e0 (n) (x : (power k 2 0).obj n) : E (power k 2 0) n x = 0 := by
    have eq : (power k 2 0).map (1 : Matrix (Fin n) (Fin n) k) 0 1 x = x := f0 n x
    change (power k 2 0).map 1 0 1 x + x = 0
    rw [eq,twice]
  have f1 (n : ℕ) (L : Matrix (Fin n) (Fin n) k) (x : (ZMod 2 → Fin n) → k) :
      F 1 L 0 1 x = F 1 L 1 0 x := by
    funext w
    simp only [F,one_mul,add_zero]
  have e1 (n) (x : (power k 2 1).obj n) : E (power k 2 1) n x = D (power k 2 1) n x := by
    have eq : (power k 2 1).map 1 0 1 x = (power k 2 1).map 1 1 0 x := f1 n 1 x
    change (power k 2 1).map 1 0 1 x + x = (power k 2 1).map 1 1 0 x + x
    rw [eq]
  clear f0 f1
  have av (t : ZMod 2) (x : U) (i j : Fin 2) :
      S t x (pair i j) = if i = j then 0 else x 0 := by
    change (((F t a 0 0 x : V) + (F t b 0 0 x : V) +
      (F t c 0 0 x : V) + (F t (0 : Matrix (Fin 2) (Fin 1) k) 0 0 x : V))) (pair i j) = _
    simp only [Pi.add_apply, ev, Fintype.sum_unique]
    rw [Subsingleton.elim (default : ZMod 2 → Fin 1) 0]
    fin_cases i <;> fin_cases j <;> simp [pair,a,b,c,twice]
  have bv (t : ZMod 2) (x : V) :
      T t x 0 = x (pair 1 0) + x (pair 0 1) := by
    change ((F t aᵀ 0 0 x : U) + (F t bᵀ 0 0 x : U) +
      (F t cᵀ 0 0 x : U) + (F t (0 : Matrix (Fin 1) (Fin 2) k) 0 0 x : U)) 0 = _
    simp only [Pi.add_apply, ev]
    rw [sumW,sumW,sumW,sumW]
    simp [a,b,c,pair]
    rw [show ∀ a b c d : k, a+b+c+d+a+d = (a+a)+(d+d)+(c+b) from fun _ _ _ _ => by abel,
      twice,twice,zero_add,zero_add]
  clear F ev sumW
  have yes : P (power k 2 0) := by
    let x : U := fun _ => 1
    let y : V := fun i => if i 0 = 0 ∧ i 1 = 1 then 1 else 0
    refine ⟨x,y,0,0,0,0,?_,d1 _ _,?_,?_,?_,?_,?_⟩
    · intro t h
      rw [d1 _ t] at h
      exact zero_ne_one (congrFun (show (0 : U) = x from h) 0)
    · change R 0 y = S 0 x
      funext w
      rw [casesW w,d2,av]
      generalize w 0 = i
      generalize w 1 = j
      fin_cases i <;> fin_cases j <;> simp [y,pair,x]
    · rw [map_zero]
      change (0 : U) = T 0 y + x
      funext w
      rw [Subsingleton.elim w 0, Pi.add_apply,bv]
      rw [Pi.zero_apply]
      simp [x,y,pair,two]
    · rw [map_zero,e0 1 x]
    · rw [map_zero,map_zero,e0 2 y,add_zero]
    · simp
  obtain ⟨x,y,z,u,v,w,hx,_,dy,_,_,dv,dw⟩ := (iffP rel).mpr yes
  rw [d1 _ w,e1,d1 _ z,add_zero] at dw
  rw [e1,dy] at dv
  change U at x u
  change V at v
  have h := congrFun (show R 1 v =
      S 1 u + S 1 x from dv) (pair 0 1)
  rw [d2,Pi.add_apply,av,av] at h
  simp only [if_neg (by decide : (0 : Fin 2) ≠ 1)] at h
  have hw := congrFun (show (0 : U) = T 1 v + u from dw) 0
  rw [Pi.zero_apply,Pi.add_apply,bv,h,add_comm _ ((u) 0),cancel] at hw
  apply hx 0
  rw [map_zero]
  change (0 : U) = x
  funext i
  rw [Subsingleton.elim i 0]
  exact hw
