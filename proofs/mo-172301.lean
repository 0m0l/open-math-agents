import OMAStatements.S_mo_172301
import Mathlib

-- Problem: mo-172301
-- Upstream: https://mathoverflow.net/questions/172301
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P172301
open OMA.S_mo_172301

/-! Generic cochain calculus on functions of tuples. -/

def Dd {X A : Type} [AddCommGroup A] : (n : Nat) → ((Fin n → X) → A) → (Fin (n + 1) → X) → A
  | 0, F, _ => F Fin.elim0
  | n + 1, F, xs => F (Fin.tail xs) - Dd n (fun ys => F (Fin.cons (xs 0) ys)) (Fin.tail xs)

def Hh {X A : Type} [AddCommGroup A] (r : X → X) :
    (n : Nat) → ((Fin (n + 1) → X) → A) → (Fin n → X) → A
  | 0, _, _ => 0
  | n + 1, F, xs => F (Fin.cons (xs 0) (fun i => r (xs i))) -
      Hh r n (fun ys => F (Fin.cons (xs 0) ys)) (Fin.tail xs)

section gen
variable {X Y A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem Dd_sub (n : Nat) (F G : (Fin n → X) → A) (xs) :
    Dd n (fun ys => F ys - G ys) xs = Dd n F xs - Dd n G xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Dd]; rw [ih]; abel

theorem Hh_sub (r : X → X) (n : Nat) (F G : (Fin (n + 1) → X) → A) (xs) :
    Hh r n (fun ys => F ys - G ys) xs = Hh r n F xs - Hh r n G xs := by
  induction n with
  | zero => simp [Hh]
  | succ n ih => simp only [Hh]; rw [ih]; abel

theorem cons_comp (p : X → Y) (n : Nat) (x : X) (ys : Fin n → X) :
    (fun i => p ((Fin.cons x ys : Fin (n + 1) → X) i)) =
      (Fin.cons (p x) (fun i => p (ys i)) : Fin (n + 1) → Y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem Dd_nat (p : X → Y) (n : Nat) (F : (Fin n → Y) → A) (xs : Fin (n + 1) → X) :
    Dd n (fun ys => F (fun i => p (ys i))) xs = Dd n F (fun i => p (xs i)) := by
  induction n with
  | zero => simp only [Dd]; congr 1; funext i; exact i.elim0
  | succ n ih =>
    simp only [Dd, cons_comp]
    rw [ih (fun ys => F (Fin.cons (p (xs 0)) ys))]
    rfl

theorem Hh_nat (r : X → X) (p : X → X) (hp : ∀ x, p (r x) = r (p x)) (n : Nat)
    (F : (Fin (n + 1) → X) → A) (xs : Fin n → X) :
    Hh r n (fun ys => F (fun i => p (ys i))) xs = Hh r n F (fun i => p (xs i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Hh, cons_comp, hp]
    rw [ih (fun ys => F (Fin.cons (p (xs 0)) ys))]
    rfl

theorem Hh_map (r : X → X) (T : A → B) (hT0 : T 0 = 0) (hT : ∀ a b, T (a - b) = T a - T b)
    (n : Nat) (F : (Fin (n + 1) → X) → A) (xs : Fin n → X) :
    Hh r n (fun ys => T (F ys)) xs = T (Hh r n F xs) := by
  induction n with
  | zero => simp [Hh, hT0]
  | succ n ih => simp only [Hh, hT]; rw [ih]

theorem Dd_Dd (n : Nat) (F : (Fin n → X) → A) (xs) : Dd (n + 1) (Dd n F) xs = 0 := by
  induction n with
  | zero => simp [Dd]
  | succ n ih =>
    rw [Dd]
    have : (fun ys => Dd (n + 1) F (Fin.cons (xs 0) ys)) =
        fun ys => F ys - Dd n (fun zs => F (Fin.cons (xs 0) zs)) ys := by
      funext ys; simp [Dd]
    rw [this, Dd_sub, ih]; abel

theorem prism (r : X → X) (n : Nat) (F : (Fin (n + 1) → X) → A) (xs) :
    Hh r (n + 1) (Dd (n + 1) F) xs + Dd n (Hh r n F) xs = F (fun i => r (xs i)) - F xs := by
  induction n with
  | zero =>
    have e : xs = Fin.cons (xs 0) Fin.elim0 := by
      funext i; fin_cases i; rfl
    have e2 : Fin.tail (Fin.cons (xs 0) (fun i => r (xs i)) : Fin 2 → X) = fun i => r (xs i) := by
      simp
    simp only [Hh, Dd, e2]
    rw [Fin.cons_zero, ← e]; abel
  | succ n ih =>
    have e1 : (fun ys => Dd (n + 2) F (Fin.cons (xs 0) ys)) =
        fun ys => F ys - Dd (n + 1) (fun zs => F (Fin.cons (xs 0) zs)) ys := by
      funext ys; rw [Dd]; simp
    have e2 : (fun ys => Hh r (n + 1) F (Fin.cons (xs 0) ys)) =
        fun ys => F (Fin.cons (xs 0) (Fin.cons (r (xs 0)) (fun i => r (ys i)))) -
          Hh r n (fun zs => F (Fin.cons (xs 0) zs)) ys := by
      funext ys; rw [Hh]; simp [cons_comp]
    have e4 : xs = Fin.cons (xs 0) (Fin.tail xs) := by simp
    have h := ih (fun zs => F (Fin.cons (xs 0) zs)) (Fin.tail xs)
    rw [← e4] at h
    have k1 : Hh r (n + 2) (Dd (n + 2) F) xs =
        (F (fun i => r (xs i)) - (F (Fin.cons (xs 0) (fun i => r (Fin.tail xs i))) -
          Dd n (fun ys => F (Fin.cons (xs 0) (Fin.cons (r (xs 0)) ys)))
            (fun i => r (Fin.tail xs i)))) -
        (Hh r (n + 1) F (Fin.tail xs) -
          Hh r (n + 1) (Dd (n + 1) (fun zs => F (Fin.cons (xs 0) zs))) (Fin.tail xs)) := by
      rw [Hh, e1, Hh_sub, Dd, Fin.tail_cons, Fin.cons_zero, Dd]
      rfl
    have k2 : Dd (n + 1) (Hh r (n + 1) F) xs = Hh r (n + 1) F (Fin.tail xs) -
        (Dd n (fun ys => F (Fin.cons (xs 0) (Fin.cons (r (xs 0)) ys)))
            (fun i => r (Fin.tail xs i)) -
          Dd n (Hh r n (fun zs => F (Fin.cons (xs 0) zs))) (Fin.tail xs)) := by
      rw [Dd, e2, Dd_sub, Dd_nat r n (fun ys => F (Fin.cons (xs 0) (Fin.cons (r (xs 0)) ys)))]
    rw [k1, k2]
    have h' := eq_sub_of_add_eq h
    rw [h']; abel
end gen

instance abZero (A : AbGrp) : Zero A.carrier := ⟨A.zero⟩
instance abAdd (A : AbGrp) : Add A.carrier := ⟨A.add⟩
instance abNeg (A : AbGrp) : Neg A.carrier := ⟨A.neg⟩

instance abInst (A : AbGrp) : AddCommGroup A.carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

instance grpInst (G : GroupData) : Group G.carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

theorem finSum_eq (A : AbGrp) (m : Nat) (F : Fin m → A.carrier) : finSum A m F = ∑ i, F i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Fin.sum_univ_castSucc, finSum, ih]; rfl

theorem sign_eq (A : AbGrp) (k : Nat) (x : A.carrier) : signAct A k x = (-1 : ℤ) ^ k • x := by
  unfold signAct
  split
  · next h => rw [Even.neg_one_pow (Nat.even_iff.2 h), one_smul]
  · next h => rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_one_smul]; rfl

theorem alt_succ (A : AbGrp) (m : Nat) (F : Fin (m + 1) → A.carrier) :
    altSum A (m + 1) F = F 0 - altSum A m (fun i => F i.succ) := by
  simp only [altSum, finSum_eq, sign_eq, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_succ,
    pow_zero, one_smul, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem alt_Dd {X : Type} (A : AbGrp) (n : Nat) (F : (Fin n → X) → A.carrier)
    (xs : Fin (n + 1) → X) :
    altSum A (n + 1) (fun i => F (fun k => xs (faceMap i k))) = Dd n F xs := by
  induction n with
  | zero =>
    rw [alt_succ]
    have : altSum A 0 (fun i : Fin 0 => F (fun k => xs (faceMap i.succ k))) = 0 := rfl
    rw [this, sub_zero, Dd]; congr 1; funext i; exact i.elim0
  | succ n ih =>
    rw [alt_succ, Dd, ← ih]
    have h : ∀ i : Fin (n + 1), (fun k => xs (faceMap i.succ k)) =
        (Fin.cons (xs 0) (fun k => Fin.tail xs (faceMap i k)) : Fin (n + 1) → X) := by
      intro i; funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [faceMap]
      · simp only [Fin.cons_succ, Fin.tail]
        congr 1
        unfold faceMap
        by_cases hj : j.val < i.val <;> simp [hj, Fin.ext_iff]
    simp only [h]
    rfl

theorem cobar_ext {G : GroupData} {M : LeftMod G} {n : Nat} {f g : CobarChain G M n}
    (h : ∀ xs, f.toFun xs = g.toFun xs) : f = g := by
  cases f; cases g; congr 1; funext xs; exact h xs

section ses
variable {N G Q : GroupData} (S : ShortExactGrp N G Q) (M : LeftMod N)

theorem coind_ext {u v : CoindElem S M} (h : ∀ g, u.toFun g = v.toFun g) : u = v := by
  cases u; cases v; congr 1; funext g; exact h g

theorem co_ext {n : Nat} {f g : CobarChain G (coindMod S M) n}
    (h : ∀ xs y, CoindElem.toFun (f.toFun xs) y = CoindElem.toFun (g.toFun xs) y) : f = g :=
  cobar_ext fun xs => coind_ext S M (h xs)

theorem alt_coind (m : Nat) (F : Fin m → CoindElem S M) (y : G.carrier) :
    CoindElem.toFun (altSum (coindAbGrp S M) m F) y = altSum M.ab m (fun i => (F i).toFun y) := by
  have key : ∀ (m : Nat) (F : Fin m → CoindElem S M),
      CoindElem.toFun (finSum (coindAbGrp S M) m F) y = finSum M.ab m (fun i => (F i).toFun y) := by
    intro m
    induction m with
    | zero => intro F; rfl
    | succ m ih =>
      intro F
      exact congrArg (fun z => M.ab.add z _) (ih _)
  have sg : ∀ (k : Nat) (u : CoindElem S M),
      CoindElem.toFun (signAct (coindAbGrp S M) k u) y = signAct M.ab k (u.toFun y) := by
    intro k u
    by_cases h : k % 2 = 0
    · have a : signAct (coindAbGrp S M) k u = u := if_pos h
      have b : signAct M.ab k (u.toFun y) = u.toFun y := if_pos h
      exact (congrArg (fun v : CoindElem S M => v.toFun y) a).trans b.symm
    · have a : signAct (coindAbGrp S M) k u = (coindAbGrp S M).neg u := if_neg h
      have b : signAct M.ab k (u.toFun y) = M.ab.neg (u.toFun y) := if_neg h
      exact (congrArg (fun v : CoindElem S M => v.toFun y) a).trans b.symm
  exact (key m (fun i => signAct (coindAbGrp S M) i.val (F i))).trans
    (congrArg (finSum M.ab m) (funext fun i => sg _ _))

theorem dN (n : Nat) (f : CobarChain N M n) (xs) :
    (cobarDiff N M n f).toFun xs = Dd (n + 1) f.toFun xs := alt_Dd M.ab (n + 1) f.toFun xs

theorem dG (n : Nat) (f : CobarChain G (coindMod S M) n) (xs) (y : G.carrier) :
    CoindElem.toFun ((cobarDiff G (coindMod S M) n f).toFun xs) y =
      Dd (n + 1) (fun ys => CoindElem.toFun (f.toFun ys) y) xs :=
  (alt_coind S M _ _ y).trans (alt_Dd M.ab (n + 1) (fun ys => CoindElem.toFun (f.toFun ys) y) xs)

theorem feq (n : Nat) (f : CobarChain G (coindMod S M) n) (g : G.carrier) (xs) (y : G.carrier) :
    CoindElem.toFun (f.toFun (fun i => g * xs i)) y = CoindElem.toFun (f.toFun xs) (g⁻¹ * y) :=
  congrArg (fun u : CoindElem S M => u.toFun y) (f.equiv g xs)

def ret (g : G.carrier) : N.carrier := (S.kernSplit g⁻¹).1⁻¹

theorem iota_mul' (a b : N.carrier) : S.iota (a * b) = S.iota a * S.iota b := S.iota_mul a b
theorem iota_inv' (a : N.carrier) : S.iota a⁻¹ = (S.iota a)⁻¹ := S.iota_inv a
theorem pi_iota (n : N.carrier) : S.pi (S.iota n) = 1 := (S.exact_ker _).2 ⟨n, rfl⟩
theorem kern' (g : G.carrier) : S.sec (S.pi g) * S.iota (S.kernSplit g).1 = g := (S.kernSplit g).2

theorem ret_mul (n : N.carrier) (g : G.carrier) : ret S (S.iota n * g) = n * ret S g := by
  have h : (S.kernSplit (S.iota n * g)⁻¹).1 = (S.kernSplit g⁻¹).1 * n⁻¹ := by
    apply S.iota_inj
    have h1 := kern' S (S.iota n * g)⁻¹
    have h2 := kern' S g⁻¹
    have h3 : S.pi (S.iota n * g)⁻¹ = S.pi g⁻¹ := by
      rw [mul_inv_rev, ← iota_inv']
      exact (S.pi_mul _ _).trans ((congrArg (Q.mul _) (pi_iota S _)).trans (Q.mul_one _))
    generalize (S.kernSplit (S.iota n * g)⁻¹).1 = a at h1 ⊢
    rw [h3] at h1
    rw [iota_mul', iota_inv']
    apply mul_left_cancel (a := S.sec (S.pi g⁻¹))
    rw [h1, ← mul_assoc, h2, mul_inv_rev]
  unfold ret
  rw [h, mul_inv_rev, inv_inv]

theorem ret_iota (n : N.carrier) : ret S (S.iota n) = n := by
  have h1 := kern' S (S.iota n)⁻¹
  have h3 : S.sec (S.pi (S.iota n)⁻¹) = 1 := by
    rw [← iota_inv', pi_iota]; exact S.sec_one
  unfold ret
  generalize (S.kernSplit (S.iota n)⁻¹).1 = a at h1 ⊢
  rw [h3, one_mul, ← iota_inv'] at h1
  rw [S.iota_inj _ _ h1, inv_inv]

def PhiF (n : Nat) (f : CobarChain G (coindMod S M) n) : CobarChain N M n :=
  ⟨fun xs => CoindElem.toFun (f.toFun (fun i => S.iota (xs i))) 1, fun g xs => by
    have h := feq S M n f (S.iota g) (fun i => S.iota (xs i)) 1
    have h2 := CoindElem.equiv (f.toFun (fun i => S.iota (xs i))) 1 g⁻¹
    have e : (fun i => S.iota (N.mul g (xs i))) = fun i => S.iota g * S.iota (xs i) := by
      funext i; exact S.iota_mul _ _
    have e2 : (S.iota g)⁻¹ * 1 = G.mul 1 (S.iota g⁻¹) := by
      rw [iota_inv']; exact (mul_one _).trans (one_mul _).symm
    rw [e, h, e2, h2]
    exact congrArg (fun z => M.smul z _) (inv_inv g)⟩

def PsiF (n : Nat) (f : CobarChain N M n) : CobarChain G (coindMod S M) n :=
  ⟨fun xs => ⟨fun y => f.toFun (fun i => ret S (y⁻¹ * xs i)), fun y n => by
      rw [← f.equiv]
      congr 1; funext i
      have : (G.mul y (S.iota n))⁻¹ * xs i = S.iota n⁻¹ * (y⁻¹ * xs i) := by
        rw [iota_inv', ← mul_assoc, ← mul_inv_rev]; rfl
      rw [this, ret_mul]; rfl⟩,
    fun g xs => by
      apply coind_ext
      intro y
      show f.toFun _ = f.toFun _
      congr 1; funext i
      congr 1
      show y⁻¹ * (g * xs i) = (g⁻¹ * y)⁻¹ * xs i
      group⟩

theorem smul_sub' (n : N.carrier) (a b : M.ab.carrier) :
    M.smul n (a - b) = M.smul n a - M.smul n b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (M.smul_add _ _ _).trans (congrArg (M.ab.add _) (M.smul_neg _ _))

def rho (g : G.carrier) : G.carrier := S.iota (ret S g)

def ev (n : Nat) (f : CobarChain G (coindMod S M) n) (xs : Fin (n + 1) → G.carrier) :
    M.ab.carrier := CoindElem.toFun (f.toFun xs) 1

theorem ev_N (n : Nat) (f : CobarChain G (coindMod S M) n) (a : N.carrier) (xs) :
    ev S M n f (fun i => S.iota a * xs i) = M.smul a (ev S M n f xs) := by
  unfold ev
  have h2 := CoindElem.equiv (f.toFun xs) 1 a⁻¹
  have e2 : (S.iota a)⁻¹ * 1 = G.mul 1 (S.iota a⁻¹) := by
    rw [iota_inv']; exact (mul_one _).trans (one_mul _).symm
  rw [feq, e2, h2]
  exact congrArg (fun z => M.smul z _) (inv_inv a)

theorem ev_at (n : Nat) (f : CobarChain G (coindMod S M) n) (xs) (y : G.carrier) :
    CoindElem.toFun (f.toFun xs) y = ev S M n f (fun i => y⁻¹ * xs i) := by
  unfold ev
  rw [feq, inv_inv, mul_one]

def HF (n : Nat) (f : CobarChain G (coindMod S M) (n + 1)) : CobarChain G (coindMod S M) n :=
  ⟨fun xs => ⟨fun y => Hh (rho S) (n + 1) (ev S M (n + 1) f) (fun i => y⁻¹ * xs i), fun y a => by
      have e : (fun i => (G.mul y (S.iota a))⁻¹ * xs i) =
          fun i => S.iota a⁻¹ * (y⁻¹ * xs i) := by
        funext i
        rw [iota_inv', ← mul_assoc, ← mul_inv_rev]; rfl
      rw [e, ← Hh_nat (rho S) (fun x => S.iota a⁻¹ * x)
        (fun x => by unfold rho; rw [ret_mul, iota_mul']) (n + 1) (ev S M (n + 1) f)]
      simp only [ev_N]
      exact Hh_map (rho S) (M.smul a⁻¹) (M.smul_zero _) (smul_sub' M _) _ _ _⟩,
    fun g xs => by
      apply coind_ext
      intro y
      show Hh _ _ _ _ = Hh _ _ _ _
      congr 1; funext i
      show y⁻¹ * (g * xs i) = (g⁻¹ * y)⁻¹ * xs i
      group⟩

theorem ev_d (n : Nat) (f : CobarChain G (coindMod S M) n) :
    ev S M (n + 1) (cobarDiff G (coindMod S M) n f) = Dd (n + 1) (ev S M n f) := by
  funext xs; exact dG S M n f xs 1

theorem part2 :
      (∀ (n : Nat) (f : CobarChain N M n),
        cobarDiff N M (n + 1) (cobarDiff N M n f) = cobarZero N M (n + 2)) ∧
      (∀ (n : Nat) (f : CobarChain G (coindMod S M) n),
        cobarDiff G (coindMod S M) (n + 1) (cobarDiff G (coindMod S M) n f) =
          cobarZero G (coindMod S M) (n + 2)) ∧
      ∃ (Phi : ∀ n, CobarChain G (coindMod S M) n → CobarChain N M n)
        (Psi : ∀ n, CobarChain N M n → CobarChain G (coindMod S M) n)
        (htpy : ∀ n, CobarChain G (coindMod S M) (n + 1) → CobarChain G (coindMod S M) n),
        (∀ n, Phi n (cobarZero G (coindMod S M) n) = cobarZero N M n) ∧
        (∀ n f₁ f₂, Phi n (cobarAdd G (coindMod S M) n f₁ f₂) =
          cobarAdd N M n (Phi n f₁) (Phi n f₂)) ∧
        (∀ n, Psi n (cobarZero N M n) = cobarZero G (coindMod S M) n) ∧
        (∀ n f₁ f₂, Psi n (cobarAdd N M n f₁ f₂) =
          cobarAdd G (coindMod S M) n (Psi n f₁) (Psi n f₂)) ∧
        (∀ n f, cobarDiff N M n (Phi n f) = Phi (n + 1) (cobarDiff G (coindMod S M) n f)) ∧
        (∀ n f, cobarDiff G (coindMod S M) n (Psi n f) = Psi (n + 1) (cobarDiff N M n f)) ∧
        (∀ n f, Phi n (Psi n f) = f) ∧
        (∀ f, htpy 0 (cobarDiff G (coindMod S M) 0 f) =
          cobarAdd G (coindMod S M) 0 (Psi 0 (Phi 0 f)) (cobarNeg G (coindMod S M) 0 f)) ∧
        (∀ n f,
          cobarAdd G (coindMod S M) (n + 1)
            (htpy (n + 1) (cobarDiff G (coindMod S M) (n + 1) f))
            (cobarDiff G (coindMod S M) n (htpy n f)) =
          cobarAdd G (coindMod S M) (n + 1)
            (Psi (n + 1) (Phi (n + 1) f))
            (cobarNeg G (coindMod S M) (n + 1) f)) := by
  refine ⟨?_, ?_, PhiF S M, PsiF S M, HF S M, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f
    apply cobar_ext; intro xs
    rw [dN]
    have : (cobarDiff N M n f).toFun = Dd (n + 1) f.toFun := funext (dN M n f)
    rw [this]; exact Dd_Dd _ _ _
  · intro n f
    apply co_ext; intro xs y
    rw [dG]
    simp only [dG]
    exact Dd_Dd _ _ _
  · intro n f
    apply cobar_ext; intro xs
    rw [dN]
    exact (Dd_nat S.iota (n + 1) (ev S M n f) xs).trans (dG S M n f _ 1).symm
  · intro n f
    apply co_ext; intro xs y
    rw [dG]
    exact (Dd_nat (fun x => ret S (y⁻¹ * x)) (n + 1) f.toFun xs).trans (dN M n f _).symm
  · intro n f
    apply cobar_ext; intro xs
    show f.toFun (fun i => ret S (1⁻¹ * S.iota (xs i))) = f.toFun xs
    simp only [inv_one, one_mul, ret_iota]
  · intro f
    apply co_ext; intro xs y
    have l1 : CoindElem.toFun ((HF S M 0 (cobarDiff G (coindMod S M) 0 f)).toFun xs) y =
      Hh (rho S) 1 (ev S M 1 (cobarDiff G (coindMod S M) 0 f)) (fun i => y⁻¹ * xs i) := rfl
    have l2 : CoindElem.toFun ((PsiF S M 0 (PhiF S M 0 f)).toFun xs) y =
      ev S M 0 f (fun i => rho S (y⁻¹ * xs i)) := rfl
    have l3 : CoindElem.toFun ((cobarAdd G (coindMod S M) 0 (PsiF S M 0 (PhiF S M 0 f))
        (cobarNeg G (coindMod S M) 0 f)).toFun xs) y =
      CoindElem.toFun ((PsiF S M 0 (PhiF S M 0 f)).toFun xs) y +
      -(CoindElem.toFun (f.toFun xs) y) := rfl
    refine l1.trans (Eq.trans ?_ l3.symm)
    rw [l2]
    rw [ev_d, ev_at, ← sub_eq_add_neg]
    have h := prism (rho S) 0 (ev S M 0 f) (fun i => y⁻¹ * xs i)
    rw [← h]
    simp [Dd, Hh]
  · intro n f
    apply co_ext; intro xs y
    have l1 : CoindElem.toFun ((cobarAdd G (coindMod S M) (n + 1)
        (HF S M (n + 1) (cobarDiff G (coindMod S M) (n + 1) f))
        (cobarDiff G (coindMod S M) n (HF S M n f))).toFun xs) y =
      Hh (rho S) (n + 2) (ev S M (n + 2) (cobarDiff G (coindMod S M) (n + 1) f))
        (fun i => y⁻¹ * xs i) +
      CoindElem.toFun ((cobarDiff G (coindMod S M) n (HF S M n f)).toFun xs) y := rfl
    have l2 : CoindElem.toFun ((PsiF S M (n + 1) (PhiF S M (n + 1) f)).toFun xs) y =
      ev S M (n + 1) f (fun i => rho S (y⁻¹ * xs i)) := rfl
    have l3 : CoindElem.toFun ((cobarAdd G (coindMod S M) (n + 1)
        (PsiF S M (n + 1) (PhiF S M (n + 1) f))
        (cobarNeg G (coindMod S M) (n + 1) f)).toFun xs) y =
      CoindElem.toFun ((PsiF S M (n + 1) (PhiF S M (n + 1) f)).toFun xs) y +
      -(CoindElem.toFun (f.toFun xs) y) := rfl
    refine l1.trans (Eq.trans ?_ l3.symm)
    rw [l2]
    rw [ev_d, ev_at S M (n + 1) f, ← sub_eq_add_neg, dG]
    have h := prism (rho S) (n + 1) (ev S M (n + 1) f) (fun i => y⁻¹ * xs i)
    rw [← h]
    congr 1
    exact Dd_nat (fun x => y⁻¹ * x) (n + 1) (Hh (rho S) (n + 1) (ev S M (n + 1) f)) xs
end ses

/-! Part 1 -/

noncomputable def toF {α : Type} : List (α × Int) → (α →₀ ℤ)
  | [] => 0
  | p :: t => Finsupp.single p.1 p.2 + toF t

theorem coeff_eq {α : Type} (dec : ∀ a b : α, Decidable (a = b)) (xs : List (α × Int)) (x : α) :
    coeff dec xs x = toF xs x := by
  classical
  induction xs with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, c⟩ := p
    rw [coeff, toF, Finsupp.add_apply, ← ih, Finsupp.single_apply]
    cases dec a x with
    | isTrue h => simp [h]
    | isFalse h => simp [h]

section one
variable {N G Q : GroupData} (S : ShortExactGrp N G Q)

theorem toF_push (xs : List (G.carrier × Int)) :
    toF (piPush S xs) = Finsupp.mapDomain S.pi (toF xs) := by
  induction xs with
  | nil => exact Finsupp.mapDomain_zero.symm
  | cons p t ih =>
    rw [toF, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← ih]; rfl

theorem toF_hb (t : List (G.carrier × N.carrier × Int)) :
    Finsupp.mapDomain S.pi (toF (hbPlusElem S t)) = 0 := by
  induction t with
  | nil => exact Finsupp.mapDomain_zero
  | cons p t ih =>
    obtain ⟨g, n, c⟩ := p
    have e : S.pi (G.mul g (S.iota n)) = S.pi g := by
      rw [S.pi_mul]; exact (congrArg (Q.mul _) (pi_iota S _)).trans (Q.mul_one _)
    simp only [hbPlusElem, toF, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih, e]
    rw [add_zero, ← Finsupp.single_add]; simp

theorem toF_terms (xs : List (G.carrier × Int)) :
    toF (hbPlusElem S (xs.map (fun p => (S.sec (S.pi p.1), (S.kernSplit p.1).1, p.2)))) =
      toF xs - Finsupp.mapDomain S.sec (Finsupp.mapDomain S.pi (toF xs)) := by
  induction xs with
  | nil => simp [hbPlusElem, toF]
  | cons p t ih =>
    simp only [List.map_cons, hbPlusElem, toF, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih,
      (S.kernSplit p.1).2, Finsupp.single_neg]
    abel

theorem part1 (decG : ∀ a b : G.carrier, Decidable (a = b))
      (decQ : ∀ a b : Q.carrier, Decidable (a = b))
      (xs : List (G.carrier × Int)) :
      ((∀ q : Q.carrier, coeff decQ (piPush S xs) q = 0) ↔ InHBPlus S decG xs) ∧
      (IsCotensorPrimitive S decG decQ xs ↔
        ∀ g : G.carrier, coeff decG xs g ≠ 0 → ∃ n : N.carrier, S.iota n = g) := by
  refine ⟨⟨fun h => ?_, fun ⟨t, ht⟩ q => ?_⟩, ⟨fun h g hg => ?_, fun h g q => ?_⟩⟩
  · have h0 : Finsupp.mapDomain S.pi (toF xs) = 0 := by
      ext q; rw [← toF_push, ← coeff_eq decQ, h]; rfl
    refine ⟨xs.map (fun p => (S.sec (S.pi p.1), (S.kernSplit p.1).1, p.2)), fun g => ?_⟩
    rw [coeff_eq, coeff_eq, toF_terms S xs, h0, Finsupp.mapDomain_zero, sub_zero]
  · have h0 : toF xs = toF (hbPlusElem S t) := by
      ext g; rw [← coeff_eq decG, ← coeff_eq decG, ht]
    rw [coeff_eq, toF_push, h0, toF_hb]; rfl
  · rw [← S.exact_ker]
    have h1 := h g (S.pi g)
    by_contra hne
    cases h2 : decQ (S.pi g) (S.pi g) with
    | isFalse k => exact k rfl
    | isTrue _ =>
      cases h3 : decQ (S.pi g) Q.one with
      | isTrue k => exact hne k
      | isFalse k => rw [h2, h3] at h1; exact hg h1
  · by_cases hc : coeff decG xs g = 0
    · rw [hc]; cases decQ (S.pi g) q <;> cases decQ q Q.one <;> rfl
    · have h1 := (S.exact_ker g).2 (h g hc)
      cases decQ (S.pi g) q with
      | isTrue a =>
        cases decQ q Q.one with
        | isTrue b => rfl
        | isFalse b => exact absurd (a.symm.trans h1) b
      | isFalse a =>
        cases decQ q Q.one with
        | isTrue b => exact absurd (h1.trans b.symm) a
        | isFalse b => rfl
end one

/-! Part 3 -/

theorem nosec : ¬ ∃ s : z2Grp.carrier → z4Grp.carrier,
        (∀ q, z2z4z2SES.pi (s q) = q) ∧
        (∀ q₁ q₂, s (z2Grp.mul q₁ q₂) = z4Grp.mul (s q₁) (s q₂)) := by
  rintro ⟨s, h1, h2⟩
  have a1 := h1 true
  have a2 := h2 true true
  have a3 := h2 false false
  change s false = _ at a2
  change s false = _ at a3
  have key : ∀ a b : Fin 4, z2z4z2SES.pi a = true → b = z4Grp.mul a a → b = z4Grp.mul b b →
      False := by
    intro a b
    fin_cases a <;> fin_cases b <;> intro x y z <;>
      first
      | exact absurd x Bool.false_ne_true
      | exact absurd (congrArg Fin.val y) (by decide)
      | exact absurd (congrArg Fin.val z) (by decide)
  exact key _ _ a1 a2 a3

theorem prim2 : IsCotensorPrimitive z2z4z2SES decZ4 decZ2 [((⟨2, by decide⟩ : Fin 4), 1)] := by
  intro (g : Fin 4) (q : Bool)
  fin_cases g <;> cases q <;> rfl

theorem prim1 : ¬ IsCotensorPrimitive z2z4z2SES decZ4 decZ2 [((⟨1, by decide⟩ : Fin 4), 1)] := by
  intro h
  have h1 := h (⟨1, by decide⟩ : Fin 4) true
  change (1 : Int) = 0 at h1
  exact absurd h1 (by decide)

def cv (xs : Fin 4 → Bool) : Int := cobarDiffVal z2Grp trivZ2Mod 2 z2Cocycle xs

theorem cocyc : cobarDiff z2Grp trivZ2Mod 2 z2Cocycle = cobarZero z2Grp trivZ2Mod 3 := by
  apply cobar_ext
  have key : ∀ xs : Fin 4 → Bool, cv xs = 0 := by
    decide +kernel
  exact key

theorem nontriv (b : CobarChain z2Grp trivZ2Mod 1) : cobarDiff z2Grp trivZ2Mod 1 b ≠ z2Cocycle := by
  intro h
  let B : (Fin 2 → Bool) → Int := b.toFun
  have e : ∀ x y z : Bool, (0 + B ![y, z] + -B ![x, z]) + B ![x, y] =
      z2Cocycle.toFun ![x, y, z] := by
    intro x y z
    rw [← h]
    have t1 : (![y, z] : Fin 2 → Bool) = fun k => ![x, y, z] (faceMap 0 k) := by
      funext k; fin_cases k <;> rfl
    have t2 : (![x, z] : Fin 2 → Bool) = fun k => ![x, y, z] (faceMap 1 k) := by
      funext k; fin_cases k <;> rfl
    have t3 : (![x, y] : Fin 2 → Bool) = fun k => ![x, y, z] (faceMap 2 k) := by
      funext k; fin_cases k <;> rfl
    rw [t1, t2, t3]; rfl
  have s : B ![true, false] = B ![false, true] := by
    have := b.equiv true ![false, true]
    refine Eq.trans ?_ this
    show b.toFun _ = b.toFun _
    congr 1; funext k; fin_cases k <;> rfl
  have e1 : _ = (1 : Int) := e false true false
  have e2 : _ = (0 : Int) := e false false false
  omega

end OMA.P172301

open OMA.S_mo_172301 OMA.P172301 in
theorem OMA.solution : type_of% @OMA.S_mo_172301.main := by
  refine ⟨fun N G Q S dG dQ xs => part1 S dG dQ xs, fun N G Q S M => part2 S M,
    nosec, prim2, prim1, cocyc, nontriv, ?_⟩
  intro Phi Psi h0 h1 h2 h3
  refine ⟨by rw [h2, cocyc, h0], fun b hb => ?_⟩
  apply nontriv (Phi 1 b)
  rw [h1, hb, h3]
