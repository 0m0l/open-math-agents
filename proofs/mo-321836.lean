import OMAStatements.S_mo_321836
open OMA.S_mo_321836 LaurentPolynomial MulOpposite
namespace OMA_Helpers
noncomputable section

@[simp] lemma ss (i : ℕ) : sh (σ i) = σ (i+1) := by
  change PresentedGroup.mk braidRels (FreeGroup.map (fun j : ℕ => j+1) (FreeGroup.of i)) = _
  simp [σ, PresentedGroup.of]

lemma far {i j : ℕ} (h : i+2 ≤ j) : Commute (σ i) (σ j) := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := braidRels)
    (x := FreeGroup.of i * FreeGroup.of j) (y := FreeGroup.of j * FreeGroup.of i)
    (Or.inr ⟨i,j,h,rfl⟩)
  simp only [map_mul] at e
  exact e

lemma near (i : ℕ) : σ i * σ (i+1) * σ i = σ (i+1) * σ i * σ (i+1) := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := braidRels)
    (x := FreeGroup.of i * FreeGroup.of (i+1) * FreeGroup.of i)
    (y := FreeGroup.of (i+1) * FreeGroup.of i * FreeGroup.of (i+1))
    (Or.inl ⟨i,rfl⟩)
  simp only [map_mul] at e
  exact e

def D : ℕ → BraidInf
| 0 => 1
| n+1 => sh (D n) * σ 0

def S (n : ℕ) := sh^[n]

lemma sm (n : ℕ) (x y : BraidInf) : S n (x*y) = S n x * S n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, Function.iterate_succ_apply'] at *; rw [ih, map_mul]

lemma si (n : ℕ) (x : BraidInf) : S n x⁻¹ = (S n x)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, Function.iterate_succ_apply'] at *; rw [ih, map_inv]; try rfl

lemma sg (n i : ℕ) : S n (σ i) = σ (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, Function.iterate_succ_apply'] at *; rw [ih, ss]; try rfl

lemma ds (n : ℕ) : D (n+1) = σ n * D n := by
  induction n with
  | zero => simp [D]
  | succ n ih => calc
      _ = sh (D (n+1)) * σ 0 := rfl
      _ = _ := by rw [ih, map_mul, ss, mul_assoc, ← ih]; rfl

lemma high (i : ℕ) (x : BraidInf) : Commute (σ i) (S (i+2) x) := by
  induction x using PresentedGroup.induction_on with
  | H z =>
    induction z with
    | C1 => simp [S, Function.iterate_fixed (map_one sh)]
    | of j => change Commute _ (S _ (σ j)); rw [sg]; exact far (by omega)
    | inv_of j => rw [map_inv, si]; change Commute _ (S _ (σ j))⁻¹; rw [sg]; exact (far (by omega)).inv_right
    | mul x y hx hy => rw [map_mul, sm]; exact hx.mul_right hy

lemma slide {i n : ℕ} (h : i+1 < n) : σ i * D n = D n * σ (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ds, ← mul_assoc]
    by_cases e : i+1 = n
    · subst n
      rw [ds, ← mul_assoc, near, mul_assoc, mul_assoc, mul_assoc]
      have c : Commute (D i) (σ (i+1)) := by
        clear ih h
        suffices ∀ k ≤ i, Commute (D k) (σ (i+1)) from this i le_rfl
        intro k
        induction k with
        | zero => simp [D]
        | succ k hk => intro l; rw [ds]; exact (far (by omega)).mul_left (hk (by omega))
      simp only [mul_assoc, c.eq]
    · rw [(far (by omega : i+2 ≤ n)).eq, mul_assoc, ih (by omega), mul_assoc]

abbrev C := ldClosure 1
lemma unitC : (1 : BraidInf) ∈ C := fun _ h => h.1
lemma opC {x y : BraidInf} (a : x ∈ C) (b : y ∈ C) : ldOp x y ∈ C :=
  fun _ h => h.2 x (a _ h) y (b _ h)

lemma dc (n : ℕ) : D n ∈ C := by
  induction n with
  | zero => exact unitC
  | succ n ih => simpa [ldOp, D] using opC unitC ih

def B (k : ℕ) (x : BraidInf) := ∀ n ≥ k, x * D n = D n * sh x

lemma grow {k : ℕ} {x y : BraidInf} (a : B k x) (b : B k y) (hk : 1 ≤ k) :
    B (k+1) (ldOp x y) := by
  intro n hn
  obtain _|n := n
  · omega
  have move (z : BraidInf) (hz : B k z) : sh z * D (n+1) = D (n+1) * sh (sh z) := by
    have e := congrArg sh (hz n (by omega))
    rw [map_mul,map_mul] at e
    have c : Commute (σ 0) (sh (sh z)) := high 0 z
    rw [D, ← mul_assoc, e, mul_assoc, ← c.eq, mul_assoc]
  have ix : (sh x)⁻¹ * D (n+1) = D (n+1) * (sh (sh x))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, move x a, mul_inv_cancel_right]
  unfold ldOp
  rw [mul_assoc, ix, ← mul_assoc, mul_assoc _ (σ 0), slide (by omega : 0+1 < n+1),
      ← mul_assoc, mul_assoc x, move y b, ← mul_assoc, a _ (by omega)]
  simp only [map_mul,map_inv,ss,mul_assoc]

def Pack (k : ℕ) : ℕ → BraidInf → Prop
| 0, p => p = 1
| n+1, p => ∃ a b, a ∈ C ∧ B k a ∧ Pack k n b ∧ p = a * sh b

lemma init (n : ℕ) : Pack 1 n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨1,1,unitC,by intro m h; simp,ih,by simp⟩

lemma weaken {k n : ℕ} {p : BraidInf} (h : Pack k n p) : Pack (k+1) n p := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,b,c,d,e,rfl⟩ := h
    exact ⟨a,b,c,fun m hm => d m (by omega),ih e,rfl⟩

lemma cross {k n i : ℕ} {p : BraidInf} (h : Pack k n p) (hk : 1 ≤ k) (hi : i+1 < n) :
    Pack (k+1) n (p * σ i) := by
  induction i generalizing n p with
  | zero =>
    obtain _|_|n := n
    · omega
    · omega
    obtain ⟨x,b,c,d,e,rfl⟩ := h
    obtain ⟨y,z,f,g,l,rfl⟩ := e
    refine ⟨ldOp x y,x * sh z,opC c f,grow d g hk,
      ⟨x,z,c,fun m hm => d m (by omega),weaken l,rfl⟩,?_⟩
    have t : Commute (σ 0) (sh (sh z)) := high 0 z
    simp only [ldOp,map_mul, mul_assoc,inv_mul_cancel_left,t.eq]
  | succ i ih =>
    obtain _|n := n
    · omega
    obtain ⟨x,b,c,d,e,rfl⟩ := h
    exact ⟨x,b * σ i,c,fun m hm => d m (by omega),ih e (by omega),by simp [mul_assoc]⟩

def word : List ℕ → BraidInf
| [] => 1
| i::l => σ i * word l

lemma packWord (l : List ℕ) (h : ∀ i ∈ l, i+1 < 6) :
    Pack (1+l.length) 6 (word l) := by
  induction l using List.reverseRecOn with
  | nil => exact init 6
  | append_singleton l i ih =>
    have e : word (l ++ [i]) = word l * σ i := by
      clear h ih
      induction l <;> simp_all [word,mul_assoc]
    rw [e,List.length_append,List.length_singleton,← Nat.add_assoc]
    exact cross (ih (by simp_all)) (by omega) (h i (by simp))

def T₀ := ldOp (D 24) 1
def F (n : ℕ) (p : BraidInf) := p * D n * (sh p)⁻¹

lemma finish {k n : ℕ} {p : BraidInf} (h : Pack k (n+1) p) (e : k ≤ 24) :
    F (n+1) (p * S n T₀) ∈ C := by
  induction n generalizing p with
  | zero =>
    obtain ⟨x,b,c,d,h,rfl⟩ := h
    change b = 1 at h
    subst b
    have eq : x * S 0 T₀ = ldOp (D 24) x := by
      change x * ldOp (D 24) 1 = _
      simp only [ldOp,map_one,mul_one]
      rw [← mul_assoc, ← mul_assoc, d _ e]
    rw [map_one,mul_one,eq]
    simpa [F,D,ldOp] using opC (opC (dc 24) c) unitC
  | succ n ih =>
    obtain ⟨x,b,c,d,h,rfl⟩ := h
    have eq : S (n+1) T₀ = sh (S n T₀) := Function.iterate_succ_apply' _ _ _
    rw [eq,mul_assoc,← map_mul]
    convert opC c (ih h) using 1
    generalize b * S n T₀ = y
    have t : Commute (σ 0) (sh (sh y)) := high 0 y
    simp only [F,ldOp,D.eq_2,map_mul,map_inv,mul_inv_rev,mul_assoc]
    rw [← mul_assoc (σ 0), t.inv_right.eq, mul_assoc]

def L : List ℕ := [2,2,3,4,1,2,3,3,2,0,0,0,1,1,1,1,0,0,1,2,3,4]
def P := word L
def A := P * S 5 T₀
def K := P⁻¹ * σ 1 * P

lemma memA : F 6 A ∈ C := finish (packWord L (by decide)) (by decide)
lemma memB : F 6 (σ 1 * A) ∈ C := by
  rw [A, ← mul_assoc]
  exact finish (packWord (1::L) (by decide)) (by decide)

structure RackData (X : Type) where
  f : X → X → X
  g : X → X → X
  gf : ∀ a b, g a (f a b) = b
  fg : ∀ a b, f a (g a b) = b
  ld : ∀ a b c, f (f a b) (f a c) = f a (f b c)

variable {X : Type} (r : RackData X)

def step (i : ℕ) : Equiv.Perm (ℕ → X) where
  toFun x j := if j = i then r.f (x i) (x (i+1)) else if j = i+1 then x i else x j
  invFun x j := if j = i then x (i+1) else if j = i+1 then r.g (x (i+1)) (x i) else x j
  left_inv x := by
    funext j
    by_cases h : j = i <;> by_cases k : j = i+1 <;> simp_all [r.gf]
  right_inv x := by
    funext j
    by_cases h : j = i <;> by_cases k : j = i+1 <;> simp_all [r.fg]

def rep : BraidInf →* (Equiv.Perm (ℕ → X))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (step r i)) (by
    rintro w (⟨i,rfl⟩|⟨i,j,h,rfl⟩) <;>
      simp only [map_mul,map_inv,FreeGroup.lift_apply_of] <;>
      apply mul_inv_eq_one.mpr <;> apply unop_injective <;> ext x k
    · simp [Equiv.Perm.mul_apply,step]
      split_ifs <;> first | rfl | omega | exact r.ld _ _ _
    · have a : i ≠ j := by omega
      have b : i ≠ j+1 := by omega
      have c : i+1 ≠ j := by omega
      simp [Equiv.Perm.mul_apply,step,a,b,c,a.symm,b.symm,c.symm]
      split_ifs <;> first | rfl | omega)

@[simp] lemma rs (i : ℕ) : rep r (σ i) = op (step r i) := PresentedGroup.toGroup.of _

abbrev R := LaurentPolynomial ℤ
def br : RackData R where
  f a b := (1-T 1)*a + T 1*b
  g a b := (1-T (-1))*a + T (-1)*b
  gf a b := by
    have e : (T (-1) : R)*T 1 = 1 := by rw [← T_add]; simp
    linear_combination (b-a)*e
  fg a b := by
    have e : (T 1 : R)*T (-1) = 1 := by rw [← T_add]; simp
    linear_combination (b-a)*e
  ld a b c := by ring

def act (p : BraidInf) (x : ℕ → X) := (rep r p).unop x
@[simp] lemma am (p q : BraidInf) (x : ℕ → X) :
    act r (p*q) x = act r q (act r p x) := by simp [act]
@[simp] lemma ao (x : ℕ → X) : act r 1 x = x := by simp [act]
@[simp] lemma af (i : ℕ) (x : ℕ → X) (j : ℕ) :
    act r (σ i) x j = if j = i then r.f (x i) (x (i+1)) else if j = i+1 then x i else x j := by
  simp [act,step]
@[simp] lemma ag (i : ℕ) (x : ℕ → X) (j : ℕ) :
    act r (σ i)⁻¹ x j = if j = i then x (i+1) else if j = i+1 then r.g (x (i+1)) (x i) else x j := by
  simp [act]
  rfl

def v (d : R) (j : ℕ) := if j = 1 then T 1*d else if j = 2 then -d else 0
def diff (x : ℕ → R) := x 2 - x 1

set_option maxHeartbeats 4000000 in
lemma v5 (d : R) : act br P (v d) 5 = 0 := by
  simp [P,L,word,v,br]
  rw [show (T 2 : R) = T 1 ^ 2 by rw [sq, ← T_add]; rfl]
  ring

set_option maxHeartbeats 4000000 in
lemma dif (x : ℕ → R) :
    diff (act br P⁻¹ (act br (σ 5) x)) = diff (act br P⁻¹ x) := by
  simp [diff,P,L,word,mul_inv_rev,br]
  ring

lemma additive (l : List ℕ) (x y : ℕ → R) :
    act br (word l) (x+y) = act br (word l) x + act br (word l) y := by
  induction l generalizing x y with
  | nil => simp [word]
  | cons i l ih =>
    have e : act br (σ i) (x+y) = act br (σ i) x + act br (σ i) y := by
      funext j
      simp only [af,Pi.add_apply,br]
      split_ifs <;> ring
    simp only [word,am,e,ih]

lemma formula (x : ℕ → R) :
    act br K x = x + act br P (v (diff (act br P⁻¹ x))) := by
  have e (y : ℕ → R) : act br (σ 1) y = y + v (diff y) := by
    funext j
    by_cases h : j = 1 <;> by_cases k : j = 2 <;> simp_all [v,diff,br] <;> ring
  unfold K
  rw [am,am,e,show P = word L from rfl, additive, ← am, inv_mul_cancel,ao]

lemma kc : Commute (rep br K) (rep br (σ 5)) := by
  unfold Commute SemiconjBy
  rw [← map_mul,← map_mul]
  apply unop_injective
  apply Equiv.ext
  intro x
  funext j
  change act br _ x j = act br _ x j
  have e (d : R) : act br P (v d) 6 = 0 := by simp [P,L,word,v]
  rw [am,am,formula,formula,dif]
  simp only [af, Pi.add_apply,v5,e,add_zero]
  split_ifs <;> simp_all [v5]

lemma kw : K * D 6 = D 6 * sh K ∧ ∀ z, Commute K (S 6 z) := by
  have gen (i : ℕ) (h : i+1 < 6) :
      σ i * D 6 = D 6 * sh (σ i) ∧ ∀ z, Commute (σ i) (S 6 z) := by
    refine ⟨by rw [ss,slide h],fun z => ?_⟩
    have eq : S 6 z = S (i+2) (S (6-(i+2)) z) := by
      unfold S
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
    rw [eq]
    exact high i _
  have aux (l : List ℕ) (h : ∀ i ∈ l, i+1 < 6) :
      word l * D 6 = D 6 * sh (word l) ∧ ∀ z, Commute (word l) (S 6 z) := by
    induction l with
    | nil => simp [word]
    | cons i l ih =>
      obtain ⟨a,b⟩ := gen i (h i (by simp))
      obtain ⟨c,d⟩ := ih (by simp_all)
      exact ⟨by rw [word,map_mul,mul_assoc,c,← mul_assoc,a,mul_assoc],
        fun z => (b z).mul_left (d z)⟩
  have hp : P * D 6 = D 6 * sh P ∧ ∀ z, Commute P (S 6 z) := aux L (by decide)
  obtain ⟨a,b⟩ := gen 1 (by decide)
  refine ⟨?_,fun z => ((hp.2 z).inv_left.mul_left (b z)).mul_left (hp.2 z)⟩
  simp only [K,map_mul,map_inv,mul_assoc,hp.1,← mul_assoc (σ 1) (D 6),a]
  rw [inv_mul_eq_iff_eq_mul]
  simp only [← mul_assoc,hp.1]
  group

lemma shiftAct (p : BraidInf) (x : ℕ → X) :
    act r (sh p) x 0 = x 0 ∧
    ∀ i, act r (sh p) x (i+1) = act r p (fun j => x (j+1)) i := by
  induction p using PresentedGroup.induction_on with
  | H z =>
    induction z generalizing x with
    | C1 => simp
    | of j =>
      change act r (sh (σ j)) x 0 = _ ∧ ∀ i, act r (sh (σ j)) x (i+1) = act r (σ j) _ i
      simp
    | inv_of j =>
      rw [map_inv]
      change act r (sh (σ j)⁻¹) x 0 = _ ∧ ∀ i, act r (sh (σ j)⁻¹) x (i+1) = act r (σ j)⁻¹ _ i
      simp
    | mul a b ha hb =>
      simp only [map_mul,am]
      refine ⟨(hb _).1.trans (ha x).1,fun i => ?_⟩
      rw [(hb _).2]
      simp_rw [(ha x).2]

lemma liftEq {p q : BraidInf} (e : rep br p = rep br q) : rep br (sh p) = rep br (sh q) := by
  apply unop_injective
  apply Equiv.ext
  intro x
  funext i
  change act br _ x i = act br _ x i
  cases i with
  | zero => rw [(shiftAct ..).1,(shiftAct ..).1]
  | succ i => rw [(shiftAct ..).2,(shiftAct ..).2]; unfold act; rw [e]

lemma same : rep br (F 6 (σ 1 * A)) = rep br (F 6 A) := by
  have t : S 5 T₀ = S 5 (D 24) * σ 5 * (S 6 (D 24))⁻¹ := by
    simp only [T₀,ldOp,map_one,mul_one,sm,si,sg]; rfl
  have w : D 24 = sh (D 23) * σ 0 := rfl
  have c (z) : Commute (rep br K) (rep br (S 6 z)) := (kw.2 z).map _
  have ct : Commute (rep br K) (rep br (S 5 T₀)) := by
    rw [t,w,sm,sg,map_mul,map_mul,map_mul,map_inv]
    exact (((c (D 23)).mul_right kc).mul_right kc).mul_right (c _).inv_right
  have eq : rep br (σ 1 * A) = rep br (A * K) := by
    have e : σ 1 * P = P * K := by unfold K; group
    rw [A,← mul_assoc,e,mul_assoc,mul_assoc P (S 5 T₀),map_mul,map_mul,map_mul,map_mul,ct.eq]
  unfold F
  rw [map_mul,map_inv,map_mul,eq,liftEq eq]
  simp only [map_mul,map_inv,mul_inv_rev]
  have z := congrArg (rep br) kw.1
  rw [map_mul,map_mul] at z
  rw [mul_assoc (rep br A) (rep br K),z]
  group

def table : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,3,4,1,2,5], ![3,1,5,0,4,2], ![4,5,2,3,0,1],
    ![1,0,2,3,5,4], ![2,1,0,5,4,3], ![0,2,1,4,3,5]]

set_option maxHeartbeats 3000000 in
def testRack : RackData (Fin 6) where
  f := table
  g := table
  gf := by decide
  fg := by decide
  ld := by decide

def sg1 (g : Bool × ℕ) : BraidInf := if g.1 then σ g.2 else (σ g.2)⁻¹
def sw (w : List (Bool × ℕ)) : BraidInf := (w.map sg1).prod
def shl (w : List (Bool × ℕ)) : List (Bool × ℕ) := w.map (fun g => (g.1, g.2+1))
def invl (w : List (Bool × ℕ)) : List (Bool × ℕ) := (w.map (fun g => (!g.1, g.2))).reverse
def Dl : ℕ → List (Bool × ℕ)
| 0 => []
| n+1 => shl (Dl n) ++ [(true,0)]
def Fl (n : ℕ) (p : List (Bool × ℕ)) := p ++ Dl n ++ invl (shl p)
def T0l := Dl 24 ++ [(true,0)] ++ invl (shl (Dl 24))
def Al := L.map (fun i => (true,i)) ++ shl^[5] T0l

lemma sw_app (a b : List (Bool × ℕ)) : sw (a ++ b) = sw a * sw b := by
  simp [sw]
lemma sw_shl (w : List (Bool × ℕ)) : sw (shl w) = sh (sw w) := by
  induction w with
  | nil => simp [sw, shl]
  | cons g w ih =>
    obtain ⟨b, i⟩ := g
    cases b <;> simp_all [sw, shl, sg1]
lemma sw_invl (w : List (Bool × ℕ)) : sw (invl w) = (sw w)⁻¹ := by
  induction w with
  | nil => simp [sw, invl]
  | cons g w ih =>
    obtain ⟨b, i⟩ := g
    have e : invl ((b,i) :: w) = invl w ++ [(!b, i)] := by simp [invl]
    rw [e, sw_app, ih]
    cases b <;> simp [sw, sg1]
lemma sw_D (n : ℕ) : sw (Dl n) = D n := by
  induction n with
  | zero => simp [sw, Dl, D]
  | succ n ih => rw [Dl, sw_app, sw_shl, ih]; simp [D, sw, sg1]
lemma sw_S (k : ℕ) (w : List (Bool × ℕ)) : sw (shl^[k] w) = S k (sw w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [S, Function.iterate_succ_apply'] at *; rw [sw_shl, ih]
lemma sw_word (l : List ℕ) : sw (l.map (fun i => (true,i))) = word l := by
  induction l with
  | nil => simp [sw, word]
  | cons i l ih => simp_all [sw, word, sg1]
lemma sw_A : sw Al = A := by
  simp only [Al, sw_app, sw_S, sw_word, A, P, T0l, sw_invl, sw_shl, sw_D, T₀, ldOp, map_one, mul_one]
  simp [sw, sg1]
lemma sw_F (n : ℕ) (w : List (Bool × ℕ)) : sw (Fl n w) = F n (sw w) := by
  simp [Fl, F, sw_app, sw_invl, sw_shl, sw_D, mul_assoc]

def toF (l : List (Fin 6)) (j : ℕ) : Fin 6 := l.getD j 0
def stepL (g : Bool × ℕ) (l : List (Fin 6)) : List (Fin 6) :=
  if g.1 then (l.set g.2 (table (l.getD g.2 0) (l.getD (g.2+1) 0))).set (g.2+1) (l.getD g.2 0)
  else (l.set g.2 (l.getD (g.2+1) 0)).set (g.2+1) (table (l.getD (g.2+1) 0) (l.getD g.2 0))

lemma stepL_len (g : Bool × ℕ) (l : List (Fin 6)) : (stepL g l).length = l.length := by
  unfold stepL; split_ifs <;> simp

lemma stepOk (g : Bool × ℕ) (l : List (Fin 6)) (h : g.2 + 1 < l.length) :
    act testRack (sg1 g) (toF l) = toF (stepL g l) := by
  obtain ⟨b, i⟩ := g
  funext j
  simp at h
  have h' : i < l.length := by omega
  cases b <;>
  · simp only [sg1, stepL, toF, af, ag, testRack, Bool.false_eq_true, if_false, if_true,
      List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h1 : j = i
    · subst h1; simp [h, h']
    · by_cases h2 : j = i + 1
      · subst h2; simp [h]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma actList (w : List (Bool × ℕ)) (l : List (Fin 6)) (h : ∀ g ∈ w, g.2 + 1 < l.length) :
    act testRack (sw w) (toF l) = toF (w.foldl (fun l g => stepL g l) l) := by
  induction w generalizing l with
  | nil => simp [sw]
  | cons g w ih =>
    have e : sw (g :: w) = sg1 g * sw w := by simp [sw]
    rw [e, am, stepOk g l (h g (by simp)), List.foldl_cons]
    apply ih
    intro g' hg'
    rw [stepL_len]
    exact h g' (by simp [hg'])

def inp : List (Fin 6) := [3,4,0,0,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

lemma t1 : ∀ g ∈ Fl 6 ((true,1) :: Al), g.2 + 1 < inp.length := by decide +kernel
lemma t2 : ∀ g ∈ Fl 6 Al, g.2 + 1 < inp.length := by decide +kernel
lemma t3 : toF ((Fl 6 ((true,1) :: Al)).foldl (fun l g => stepL g l) inp) 0 ≠
    toF ((Fl 6 Al).foldl (fun l g => stepL g l) inp) 0 := by decide +kernel

lemma different : F 6 (σ 1 * A) ≠ F 6 A := by
  have e1 : F 6 (σ 1 * A) = sw (Fl 6 ((true,1) :: Al)) := by
    rw [sw_F, ← sw_A]; simp [sw, sg1]
  have e2 : F 6 A = sw (Fl 6 Al) := by rw [sw_F, sw_A]
  rw [e1, e2]
  intro e
  have a : act testRack (sw (Fl 6 ((true,1) :: Al))) (toF inp) 0 =
      act testRack (sw (Fl 6 Al)) (toF inp) 0 := by rw [e]
  rw [actList _ _ t1, actList _ _ t2] at a
  exact t3 a

lemma link (w : FreeGroup ℕ) :
    rep br (PresentedGroup.mk braidRels w) = burauWord w := by
  have e : (rep br).comp (PresentedGroup.mk braidRels) = burauWord := by
    apply FreeGroup.ext_hom
    intro i
    change rep br (σ i) = _
    rw [rs,burauWord,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun e w

end
end OMA_Helpers

open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321836.main) := by
  intro h
  obtain ⟨u,hu⟩ := PresentedGroup.mk_surjective braidRels (F 6 (σ 1 * A))
  obtain ⟨v,hv⟩ := PresentedGroup.mk_surjective braidRels (F 6 A)
  apply different
  rw [← hu,← hv]
  apply h 1
  · rw [hu]; exact memB
  · rw [hv]; exact memA
  · rw [← link,← link,hu,hv]; exact same
