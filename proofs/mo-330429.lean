import OMAStatements.S_mo_330429
import Mathlib

open OMA.S_mo_330429
namespace GLS
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def rep (p : P n) : Perm n := ⟨p, p.symm, p.left_inv, p.right_inv⟩
def eqv (p : Perm n) : P n := ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

lemma rep_inj : Function.Injective (@rep n) := fun _ _ h => congrArg eqv h

open Equiv (swap swap_comm swap_apply_def)
lemma rs (x y : Fin n) : rep (swap x y) = Perm.swap x y := by
  change rep (swap x y) = rep (eqv (Perm.swap x y))
  congr 1

lemma conj (p : P n) (x y : Fin n) : p * swap x y * p⁻¹ = swap (p x) (p y) := by
  rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]

lemma triple {a b c : Fin n} :
    swap a b * swap a c * swap a b = swap b ((swap a b) c) := by
  simpa using conj (swap a b) a c

lemma gen (a : Fin n) (Q : P n → Prop) (one : Q 1)
    (mul : ∀ p q, Q p → Q q → Q (p*q)) (star : ∀ b, Q (swap a b)) (p : P n) : Q p := by
  refine p.swap_induction_on one fun q x y hxy ih => mul _ _ ?_ ih
  by_cases h : a = x
  · subst x
    exact star y
  by_cases g : a = y
  · subst y
    rw [swap_comm]
    exact star x
  have t := triple (a := a) (b := x) (c := y)
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm g) hxy.symm] at t
  rw [← t]
  exact mul _ _ (mul _ _ (star x) (star y)) (star x)

def liftAut (φ : PermAut n) : P n ≃* P n where
  toFun p := eqv (φ.toFun (rep p))
  invFun p := eqv (φ.invFun (rep p))
  left_inv p := congrArg eqv (φ.left_inv (rep p))
  right_inv p := congrArg eqv (φ.right_inv (rep p))
  map_mul' p q := congrArg eqv (φ.map_mul (rep p) (rep q))

section
variable (F : P n ≃* P n) {a b c u v w z : Fin n}

lemma outside (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : Fin n) :
    F (swap a b) * F (swap a c) * F (swap a b) ≠ F (swap a d) := by
  rw [← map_mul, ← map_mul, triple, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  intro e
  have t := congrArg (fun p : P n => p a) (F.injective e)
  simp [Equiv.swap_apply_of_ne_of_ne hab hac] at t
  subst d
  have s := congrArg (fun p : P n => p b) (F.injective e)
  simp [hbc.symm] at s

lemma touch (hab : a ≠ b) (hac : a ≠ c) (huv : u ≠ v)
    (hb : F (swap a b) = swap u v) (hc : F (swap a c) = swap w z) :
    u = w ∨ u = z ∨ v = w ∨ v = z := by
  by_contra! h
  have t : (swap w z) u = u := Equiv.swap_apply_of_ne_of_ne h.1 h.2.1
  have s : (swap w z) v = v := Equiv.swap_apply_of_ne_of_ne h.2.2.1 h.2.2.2
  have hcb : c ≠ b := by
    intro e
    subst c
    rw [← hc, hb, Equiv.swap_apply_left] at t
    exact huv t.symm
  apply outside F hac hab hcb b
  rw [hc, hb]
  simpa [t, s] using conj (swap w z) u v

lemma center (H : ∀ i j, i ≠ j → ∃ x y, x ≠ y ∧ F (swap i j) = swap x y)
    (hab : a ≠ b) : ∃ u, ∀ c, ∃ w, F (swap a c) = swap u w := by
  obtain ⟨u,v,huv,hb⟩ := H a b hab
  by_cases hu : ∀ c, ∃ w, F (swap a c) = swap u w
  · exact ⟨u,hu⟩
  push Not at hu
  obtain ⟨c,hc⟩ := hu
  have hac : a ≠ c := by
    rintro rfl
    exact hc u (by rw [Equiv.swap_self, Equiv.swap_self]; exact map_one F)
  obtain ⟨i,j,hij,he⟩ := H a c hac
  have hv : ∃ w, v ≠ w ∧ F (swap a c) = swap v w := by
    rcases touch F hab hac huv hb he with h|h|h|h
    · exact (hc j (h.symm ▸ he)).elim
    · exact (hc i (by rw [he, h, swap_comm])).elim
    · exact ⟨j, h.symm ▸ hij, by rw [he,h]⟩
    · exact ⟨i, by grind, by rw [he,h,swap_comm]⟩
  obtain ⟨w,hvw,hw⟩ := hv
  have huw : u ≠ w := fun e => hc v (by rw [hw,e,swap_comm])
  have hbc : b ≠ c := by
    rintro rfl
    exact hc v hb
  refine ⟨v,fun d => ?_⟩
  by_cases had : a = d
  · subst d
    exact ⟨v, by rw [Equiv.swap_self, Equiv.swap_self]; exact map_one F⟩
  obtain ⟨x,y,hxy,hd⟩ := H a d had
  have ht := touch F hab had huv hb hd
  have hs := touch F hac had hvw hw hd
  by_cases hx : v = x
  · exact ⟨y, by rw [hd,hx]⟩
  by_cases hy : v = y
  · exact ⟨x, by rw [hd,hy,swap_comm]⟩
  exfalso
  apply outside F hab hac hbc d
  have heq : swap x y = swap u w := by
    rcases ht with e|e|e|e <;> rcases hs with f|f|f|f <;> grind [swap_comm]
  rw [hb,hw,hd,heq]
  simpa [Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm] using conj (swap u v) v w
end

lemma holder (n : ℕ) (φ : PermAut n) :
    IsInnerAut φ ↔ ∀ τ, IsTransposition τ → IsTransposition (φ.toFun τ) := by
  constructor
  · rintro ⟨p,h⟩ _ ⟨x,y,hxy,rfl⟩
    refine ⟨eqv p x, eqv p y, (eqv p).injective.ne hxy, ?_⟩
    rw [h, ← rs, ← rs]
    exact congrArg rep (conj (eqv p) x y)
  intro h
  let F := liftAut φ
  have H : ∀ i j, i ≠ j → ∃ x y, x ≠ y ∧ F (swap i j) = swap x y := by
    intro i j hij
    obtain ⟨x,y,hxy,e⟩ := h (Perm.swap i j) ⟨i,j,hij,rfl⟩
    refine ⟨x,y,hxy,rep_inj ?_⟩
    change φ.toFun (rep (swap i j)) = _
    rw [rs,rs,e]
  rcases subsingleton_or_nontrivial (Fin n) with hs|ht
  · refine ⟨Perm.one n, fun t => ?_⟩
    apply_fun eqv using (show Function.Injective (@eqv n) from fun _ _ e => congrArg rep e)
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  obtain ⟨a,b,hab⟩ := exists_pair_ne (Fin n)
  obtain ⟨u,hu⟩ := center F H hab
  choose f hf using hu
  have fi : Function.Injective f := by
    intro i j e
    apply Equiv.swap_injective_of_left a
    apply F.injective
    rw [hf,hf,e]
  let p : P n := Equiv.ofBijective f (⟨fi, Finite.surjective_of_injective fi⟩)
  have pa : p a = u := by
    have e := hf a
    rw [Equiv.swap_self, show Equiv.refl (Fin n) = (1 : P n) from rfl, map_one] at e
    exact Equiv.swap_injective_of_left u (by change swap u (f a) = swap u u; rw [← e, Equiv.swap_self]; rfl)
  have allp := gen a (fun q => F q = p * q * p⁻¹) (by simp)
    (by intro x y hx hy; rw [map_mul,hx,hy]; group)
    (by intro i; rw [hf, conj, pa]; rfl)
  exact ⟨rep p,fun t => congrArg rep (allp (eqv t))⟩

def oddProd : ℕ → ℕ
  | 0 => 1
  | k+1 => (2*k+1) * oddProd k

lemma fac (n : ℕ) : fact n = n.factorial := by
  induction n <;> simp [fact, Nat.factorial_succ, *]

lemma fac2 (k : ℕ) : (2*k).factorial = 2^k * k.factorial * oddProd k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      ih, pow_succ, Nat.factorial_succ, oddProd]
    ring

def count (n k : ℕ) := n.choose (2*k) * oddProd k

lemma cnt {n k : ℕ} (h : 2*k ≤ n) :
    2^k * k.factorial * (n-2*k).factorial * count n k = n.factorial := by
  unfold count
  conv => rhs; rw [← Nat.choose_mul_factorial_mul_factorial h, fac2]
  ring

lemma countStep (m k : ℕ) (h : 2*k ≤ m) :
    (k+1) * count (m+2) (k+1) = choose2 (m+2) * count m k := by
  have ht := cnt (n := m+2) (k := k+1) (by omega)
  rw [show m+2-2*(k+1) = m-2*k by omega, pow_succ, Nat.factorial_succ,
    Nat.factorial_succ (m+1), Nat.factorial_succ m, ← cnt h] at ht
  have hp : choose2 (m+2) * 2 = (m+2)*(m+1) := by
    unfold choose2
    rw [← Finset.sum_range_id, Finset.sum_range_id_mul_two]
    rfl
  apply mul_left_cancel₀ (show 2^k * 2 * k.factorial * (m-2*k).factorial ≠ 0 by positivity)
  linear_combination ht - (2^k * k.factorial * (m-2*k).factorial * count m k) * hp

lemma big (k : ℕ) (h : 3 ≤ k) : k+1 < oddProd k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [oddProd]
    nlinarith

lemma small (m k : ℕ) (hk : 1 ≤ k) (hm : 2*k ≤ m) (e : count m k = k+1) :
    m = 4 ∧ k = 2 := by
  unfold count at e
  have hp := Nat.choose_pos hm
  by_cases h : 3 ≤ k
  · have := big k h
    nlinarith
  interval_cases k
  · by_cases g : m = 2
    · subst m
      contradiction
    have := Nat.choose_le_choose 2 (show 3 ≤ m by omega)
    norm_num [oddProd, Nat.choose] at e this
    omega
  · by_cases g : m = 4
    · exact ⟨g,rfl⟩
    have := Nat.choose_le_choose 4 (show 5 ≤ m by omega)
    norm_num [oddProd, Nat.choose] at e this
    omega

lemma arith (n k : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    (2^k * fact k * fact (n-2*k)) ∣ fact n ∧
    (invClassSize n k = choose2 n ↔ n = 6 ∧ k = 3) := by
  unfold invClassSize
  simp only [fac]
  refine ⟨⟨count n k, (cnt hn).symm⟩, ?_⟩
  rw [← cnt hn, Nat.mul_div_cancel_left _ (by positivity)]
  constructor
  · intro e
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    have t := countStep m l (by omega)
    rw [e, mul_comm] at t
    have p : 0 < choose2 (m+2) := by
      unfold choose2
      rw [show m+2-1 = m+1 by omega]
      exact Nat.div_pos (by nlinarith) (by decide)
    have := small m l (by omega) (by omega) (mul_left_cancel₀ p.ne' t.symm)
    omega
  · rintro ⟨rfl,rfl⟩
    decide

abbrev V := Fin 6
def digit (k : ℕ) (i : V) : V := ⟨k / 10^i.val % 10 % 6, by omega⟩

def col (i a b : V) : V :=
  digit (![![543210,324501,431052,250143,105324,12435],
           ![543210,235401,351042,420153,102534,14325],
           ![543210,352401,135042,410523,201354,24135],
           ![543210,425301,154032,210453,301524,32145],
           ![543210,432501,314052,150423,205134,21345],
           ![543210,254301,415032,120543,302154,31425]] i a) b

def dual (b : V) := digit (![543210,452301,120453,315042,34125,201534] b)

set_option maxHeartbeats 2000000 in
lemma table :
    (∀ i a, col i a a = 0) ∧ (∀ i b, col i 0 b = b) ∧
    (∀ i a b, col i a b = col i b a) ∧
    (∀ i a b c, col i a b = col i a c → b = c) ∧
    (∀ i j, (∀ a, col i 1 a = col j 1 a) → i = j) ∧
    (∀ b i, dual b (dual b i) = i) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma colsAct : ∀ b i a c : V,
    (col (dual b i) (swap 0 b a) (swap 0 b c) =
      col (dual b i) (swap 0 b 0) (swap 0 b (col i a c))) ∧
    (col (swap 0 b i) (dual b a) (dual b c) =
      col (swap 0 b i) (dual b 0) (dual b (col i a c))) := by
  decide +kernel

lemma ci (i a : V) : Function.Injective (col i a) := fun _ _ => table.2.2.2.1 i a _ _

def T (i : V) : OneFactorization6 :=
  fun a b c d => decide (a ≠ b ∧ col i a b = col i c d)

lemma valid (i : V) : IsOneFactorization6 (T i) := by
  have hn : ∀ a b c d, a ≠ b → col i a b = col i c d → c ≠ d := by
    intro a b c d h e g
    subst d
    exact h (ci i a (by rw [e,table.1,table.1]))
  unfold IsOneFactorization6 T
  simp only [decide_eq_true_eq, decide_eq_decide]
  refine ⟨fun a b c d h => ⟨h.1,hn _ _ _ _ h.1 h.2⟩,fun a b h => ⟨h,trivial⟩,
    ?_,?_,fun a b c d e f h g => ⟨h.1,h.2.trans g.2⟩,?_⟩
  · intro a b c d
    rw [table.2.2.1 i a b, ne_comm]
  · intro a b c d
    exact ⟨fun h => ⟨hn _ _ _ _ h.1 h.2,h.2.symm⟩,fun h => ⟨hn _ _ _ _ h.1 h.2,h.2.symm⟩⟩
  · intro a b x h
    obtain ⟨y,e⟩ := Finite.surjective_of_injective (ci i x) (col i a b)
    exact ⟨y,(hn _ _ _ _ h e.symm).symm,⟨h,e.symm⟩,fun z g => ci i x (g.2.symm.trans e.symm)⟩

lemma distinct : Function.Injective T := by
  intro i j h
  apply table.2.2.2.2.1 i j
  intro a
  by_cases ha : 1 = a
  · subst a
    rw [table.1,table.1]
  have e : T j 1 a 0 (col i 1 a) = true := by
    rw [← h]
    simp [T, ha,table.2.1]
  simp [T,ha,table.2.1] at e
  exact e.symm

def Rel (p q : P 6) := ∀ i, actOneFact6 (rep p) (T i) = T (q i)

lemma relCol (p q : P 6) (h : ∀ i a b, col (q i) (p a) (p b) =
    col (q i) (p 0) (p (col i a b))) : Rel p q := by
  intro i
  funext a b c d
  obtain ⟨a,rfl⟩ := p.surjective a
  obtain ⟨b,rfl⟩ := p.surjective b
  obtain ⟨c,rfl⟩ := p.surjective c
  obtain ⟨d,rfl⟩ := p.surjective d
  simp only [actOneFact6, rep, T, Equiv.symm_apply_apply]
  rw [h i a b, h i c d]
  simp only [(ci _ _).eq_iff,
    ne_eq,p.injective.eq_iff]

lemma relMul {p q r s : P 6} (hp : Rel p q) (hr : Rel r s) : Rel (p*r) (q*s) := by
  intro i
  exact (congrArg (actOneFact6 (rep p)) (hr i)).trans (hp (s i))

lemma both (p : P 6) : ∃ q, Rel p q ∧ Rel q p := by
  refine gen 0 (fun p => ∃ q, Rel p q ∧ Rel q p) ⟨1, fun _ => rfl, fun _ => rfl⟩ ?_ ?_ p
  · rintro p r ⟨q,h,g⟩ ⟨s,u,v⟩
    exact ⟨q*s,relMul h u,relMul g v⟩
  · intro b
    let q : P 6 := ⟨dual b, dual b, table.2.2.2.2.2 b, table.2.2.2.2.2 b⟩
    exact ⟨q,relCol _ _ (fun i a c => (colsAct b i a c).1),
      relCol _ _ (fun i a c => (colsAct b i a c).2)⟩

lemma uniqueRel {p q r : P 6} (hq : Rel p q) (hr : Rel p r) : q = r :=
  Equiv.ext fun i => distinct ((hq i).symm.trans (hr i))

noncomputable def outer (p : P 6) := (both p).choose
lemma outerInv (p : P 6) : outer (outer p) = p :=
  uniqueRel (both (outer p)).choose_spec.1 (both p).choose_spec.2

noncomputable def phi : PermAut 6 where
  toFun p := rep (outer (eqv p))
  invFun p := rep (outer (eqv p))
  left_inv p := congrArg rep (outerInv (eqv p))
  right_inv p := congrArg rep (outerInv (eqv p))
  map_mul p q := congrArg rep (uniqueRel (both (eqv p * eqv q)).choose_spec.1
    (relMul (both (eqv p)).choose_spec.1 (both (eqv q)).choose_spec.1))

lemma fixed : IsFixedPointFreeInvolution (phi.toFun (Perm.swap 0 1)) := by
  let q : P 6 := ⟨dual 1, dual 1, table.2.2.2.2.2 1, table.2.2.2.2.2 1⟩
  have e : outer (swap 0 1) = q :=
    uniqueRel (both (swap 0 1)).choose_spec.1 (relCol _ _ fun i a c => (colsAct 1 i a c).1)
  rw [← rs]
  change IsFixedPointFreeInvolution (rep (outer (swap 0 1)))
  rw [e]
  exact ⟨congrArg rep (show q*q = 1 from Equiv.ext (table.2.2.2.2.2 1)),
    show ∀ x, dual 1 x ≠ x by decide⟩

lemma noninner : ¬ IsInnerAut phi := by
  intro h
  obtain ⟨x,y,_,e⟩ := (holder _ _).mp h _ ⟨0,1,by decide,rfl⟩
  obtain ⟨z,hx,hy⟩ := (show ∀ x y : V, ∃ z, z ≠ x ∧ z ≠ y by decide) x y
  apply fixed.2 z
  rw [e]
  simp [Perm.swap,hx,hy]

open scoped Fin.CommRing
lemma twice (k : ℕ) : Function.Injective (fun x : Fin (2*k+1) => x+x) := by
  have e : (↑k+1 : Fin (2*k+1))*2 = 1 := by
    have h : ((↑(2*k+1) : Fin (2*k+1))) = 0 := Fin.natCast_self _
    push_cast at h
    linear_combination h
  intro x y h
  change x+x = y+y at h
  rw [← two_mul, ← two_mul] at h
  have t := congrArg (fun z : Fin (2*k+1) => (↑k+1)*z) h
  simpa only [← mul_assoc, e, one_mul] using t

lemma diffval [NeZero n] (a b : Fin n) :
    (a-b).val = (a.val+n-b.val)%n := by
  rw [Fin.val_sub, show n - b.val + a.val = a.val + n - b.val by omega]

lemma cyclicOdd (k : ℕ) : HasCyclicOrthomorphism (2*k+1) := by
  refine ⟨fun x => x+x, fun _ _ e => twice k e, Finite.surjective_of_injective (twice k), ?_, ?_⟩
  · intro x y h
    simp only [← diffval, add_sub_cancel_right] at h
    exact Fin.ext h
  · intro v
    exact ⟨v, by rw [← diffval, add_sub_cancel_right]⟩

lemma sumperm [NeZero n] (f : Fin n → Fin n) (h : Function.Injective f) :
    ∑ i, f i = ∑ i : Fin n, i :=
  Equiv.sum_comp (Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩) id

lemma cyclicEven (m : ℕ) (hm : 1 ≤ m) : ¬ HasCyclicOrthomorphism (2*m) := by
  let : NeZero (2*m) := ⟨by omega⟩
  rintro ⟨f,h,_,g,_⟩
  have hi : Function.Injective (fun x => f x - x) := by
    intro x y e
    apply g
    rw [← diffval,← diffval]
    exact congrArg Fin.val e
  have s := sumperm _ hi
  rw [Finset.sum_sub_distrib, sumperm f (fun {_ _} => h _ _), sub_self] at s
  have a : ((↑(∑ i : Fin (2*m), i.val) : Fin (2*m))) = 0 := by
    simpa using s.symm
  have d : 2*m ∣ ∑ i : Fin (2*m), i.val := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Fin.val_natCast, a]
    rfl
  rw [← Finset.sum_range (fun i : ℕ => i), Finset.sum_range_id,
    mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_comm 2 m] at d
  have := Nat.dvd_of_mul_dvd_mul_left hm d
  omega

abbrev Sq (n : ℕ) := Fin n → Fin n → Fin n

lemma latin (L : Sq n)
    (r : ∀ i j k, L i j = L i k → j = k)
    (c : ∀ j i k, L i j = L k j → i = k) : IsLatinSquare n L :=
  ⟨fun i => ⟨r i,Finite.surjective_of_injective (f := L i) (fun {_ _} => r i _ _)⟩,
   fun j => ⟨c j,Finite.surjective_of_injective (f := fun i => L i j) (fun {_ _} => c j _ _)⟩⟩

lemma make (L M : Sq n) (l : IsLatinSquare n L) (m : IsLatinSquare n M)
    (h : ∀ i j a b, L i j = L a b → M i j = M a b → i = a ∧ j = b) :
    HasGraecoLatin n := by
  refine ⟨L,M,l,m,h,fun u v => ?_⟩
  let f : Fin n × Fin n → Fin n × Fin n := fun p => (L p.1 p.2,M p.1 p.2)
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨a,b⟩ e
    exact Prod.ext_iff.mpr (h i j a b (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨⟨i,j⟩,e⟩ := Finite.surjective_of_injective hi (u,v)
  exact ⟨i,j,congrArg Prod.fst e,congrArg Prod.snd e⟩

lemma noTwo : ¬ HasGraecoLatin 2 := by
  rintro ⟨L,M,h,g,f,_⟩
  have t : ∀ A : Sq 2, IsLatinSquare 2 A → A 0 0 = A 1 1 := by
    intro A a
    have e : A 0 0 ≠ A 0 1 := fun e => absurd ((a.1 0).1 _ _ e) (by decide)
    have d : A 1 1 ≠ A 0 1 := fun d => absurd ((a.2 1).1 _ _ d) (by decide)
    omega
  exact absurd (f 0 0 1 1 (t L h) (t M g)).1 (by decide)

lemma oddGL (k : ℕ) : HasGraecoLatin (2*k+1) := by
  refine make (fun x y => x+y) (fun x y => x+(y+y))
    (latin _ (fun _ _ _ => add_left_cancel) (fun _ _ _ => add_right_cancel))
    (latin _ (fun _ _ _ e => twice k (add_left_cancel e)) (fun _ _ _ => add_right_cancel)) ?_
  intro i j a b h g
  rw [← add_assoc,← add_assoc,h] at g
  have e := add_left_cancel g
  exact ⟨add_right_cancel (e ▸ h : i+b = a+b),e⟩

variable {m : ℕ}
def combine (A : Sq m) (B : Sq n) : Sq (m*n) :=
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  fun i j => e (A (e.symm i).1 (e.symm j).1,B (e.symm i).2 (e.symm j).2)

lemma prodLatin {A : Sq m} {B : Sq n} (a : IsLatinSquare m A) (b : IsLatinSquare n B) :
    IsLatinSquare (m*n) (combine A B) := by
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  apply latin
  · intro i j k h
    obtain ⟨u,v⟩ := Prod.ext_iff.mp (e.injective h)
    exact e.symm.injective (Prod.ext ((a.1 _).1 _ _ u) ((b.1 _).1 _ _ v))
  · intro j i k h
    obtain ⟨u,v⟩ := Prod.ext_iff.mp (e.injective h)
    exact e.symm.injective (Prod.ext ((a.2 _).1 _ _ u) ((b.2 _).1 _ _ v))

lemma prodGL (m n : ℕ) : HasGraecoLatin m → HasGraecoLatin n → HasGraecoLatin (m*n) := by
  rintro ⟨A,C,a,c,h,_⟩ ⟨B,D,b,d,g,_⟩
  refine make _ _ (prodLatin a b) (prodLatin c d) ?_
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  intro i j x y p q
  obtain ⟨u,v⟩ := Prod.ext_iff.mp (e.injective p)
  obtain ⟨w,z⟩ := Prod.ext_iff.mp (e.injective q)
  obtain ⟨h₁,h₂⟩ := h _ _ _ _ u w
  obtain ⟨g₁,g₂⟩ := g _ _ _ _ v z
  exact ⟨e.symm.injective (Prod.ext h₁ g₁),e.symm.injective (Prod.ext h₂ g₂)⟩

def readSq [NeZero n] (r : Fin n → ℕ) (s : ℕ) : Sq n :=
  fun i j => ⟨r i / (100^j.val * s) % 10 % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma packed [NeZero n] (r : Fin n → ℕ)
    (test : (∀ s : ℕ, s = 1 ∨ s = 10 →
        (∀ i j k, readSq r s i j = readSq r s i k → j = k) ∧
        (∀ j i k, readSq r s i j = readSq r s k j → i = k)) ∧
      (∀ i j a b, readSq r 1 i j = readSq r 1 a b →
        readSq r 10 i j = readSq r 10 a b → i = a ∧ j = b)) :
    HasGraecoLatin n := by
  have a := test.1 1 (Or.inl rfl)
  have b := test.1 10 (Or.inr rfl)
  exact make _ _ (latin _ a.1 a.2) (latin _ b.1 b.2) test.2

lemma four : HasGraecoLatin 4 := by
  apply packed ![13322100,2233011,31100322,20011233]
  constructor
  · rintro _ (rfl|rfl) <;> decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
lemma eight : HasGraecoLatin 8 := by
  apply packed ![5776153463422100,4667042572533011,7554371641600322,6445260750711233,
    1332517027066544,223406136177455,3110735205244766,2001624314355677]
  constructor
  · rintro _ (rfl|rfl) <;> decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
lemma ten : HasGraecoLatin 10 := by
  apply packed ![35624194198328765700,46035229843870671195,50146385487107229639,
    61250458721733904986,2361573274491598068,13402637559269810874,
    24513066930982187547,89987710066554433221,97798801605645342312,78879942312016056453]
  constructor
  · rintro _ (rfl|rfl) <;> decide +kernel
  · decide +kernel

lemma generalGL (n : ℕ) (h : n % 4 ≠ 2) : HasGraecoLatin n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact make (fun x _ => x) (fun x _ => x)
        ⟨(fun x => Fin.elim0 x),(fun x => Fin.elim0 x)⟩ ⟨(fun x => Fin.elim0 x),(fun x => Fin.elim0 x)⟩ (fun x => Fin.elim0 x)
    by_cases ho : n % 2 = 1
    · rw [show n = 2*(n/2)+1 by omega]
      exact oddGL _
    by_cases he : n/4 % 4 = 2
    · rw [show n = 8*(2*(n/16)+1) by omega]
      exact prodGL _ _ eight (oddGL _)
    rw [show n = 4*(n/4) by omega]
    exact prodGL _ _ four (ih _ (by omega) he)

end GLS

open GLS

theorem OMA.solution : type_of% @OMA.S_mo_330429.main := by
  exact ⟨holder, arith,
    ⟨T, phi, valid, fun _ _ h => distinct h, fun p => (both (eqv p)).choose_spec.1,
      phi.left_inv, fixed, noninner⟩,
    ⟨noTwo, prodGL, generalGL, ten⟩, cyclicOdd, cyclicEven⟩
