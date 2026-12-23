import OMAStatements.S_mo_196229
import Mathlib
open OMA.S_mo_196229
namespace Lifting
noncomputable section
variable {m d n : ℕ} [NeZero m]

local instance : CommRing (Fin m) := Fin.instCommRing m
local instance : CommRing (Vec m d) := inferInstanceAs (CommRing (Fin d → Fin m))

lemma va (h : 0 < m) (x y : Vec m d) : vecAdd h x y = x + y := rfl
lemma vz (h : 0 < m) : vecZero (d := d) h = 0 := rfl
lemma vs (h : 0 < m) (x y : Vec m d) : vecSub h x y = x - y := by
  rw [sub_eq_add_neg]
  funext i
  change x i + finNeg h (y i) = x i + -y i
  congr 1
  apply Fin.ext
  dsimp [finNeg]
  rw [Nat.mod_eq_of_lt (y i).isLt]
  rfl

lemma fs (h : 0 < m) (f : Fin n → Fin m) : finSum h f = ∑ i, f i := by
  suffices ∀ k (hk : k ≤ n), finSumAux h k n hk f =
      ∑ i : Fin k, f (i.castLE hk) from this n le_rfl
  intro k hk
  induction k with
  | zero => simp [finSumAux]; rfl
  | succ k ih =>
    rw [finSumAux, ih, Fin.sum_univ_castSucc]
    rfl

lemma addHom {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
    (h : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  simpa using (h 0 0).symm

def ah {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
    (h : ∀ a b, f (a + b) = f a + f b) : X →+ Y :=
  ⟨⟨f, addHom f h⟩, h⟩

section
variable (h : 0 < m)

def red (h : 0 < m) : Fin (m*m) →+* Fin m where
  toFun x := ⟨x.val % m, Nat.mod_lt _ h⟩
  map_zero' := by apply Fin.ext; simp
  map_one' := by
    apply Fin.ext
    change 1 % (m*m) % m = 1 % m
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m m)]
  map_add' x y := by
    apply Fin.ext
    change (x.val + y.val) % (m*m) % m = (x.val % m + y.val % m) % m
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m m), Nat.add_mod]
  map_mul' x y := by
    apply Fin.ext
    change (x.val * y.val) % (m*m) % m = (x.val % m * (y.val % m)) % m
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m m), Nat.mul_mod]

def R (h : 0 < m) : Vec (m*m) d →+ Vec m d :=
  ah (vecMod h) fun x y => funext fun i => map_add (red h) (x i) (y i)

lemma rl (x : Vec m d) : R h (vecLift h x) = x :=
  funext fun i => Fin.ext (Nat.mod_eq_of_lt (x i).isLt)

lemma scale (x : Vec (m*m) d) : vecMulM h (R h x) = m • x := by
  funext i
  change _ = m • x i
  rw [nsmul_eq_mul]
  apply Fin.ext
  change m * ((x i).val % m) = (m % (m*m) * (x i).val) % (m*m)
  rw [Nat.mod_mul_mod, Nat.mul_mod_mul_left]

lemma ra (x y : Vec m d) : vecMulM h (x + y) = vecMulM h x + vecMulM h y := by
  have t := scale h (vecLift h x + vecLift h y)
  rwa [map_add, rl, rl, smul_add, ← scale h, ← scale h, rl, rl] at t

def J (h : 0 < m) : Vec m d →+ Vec (m*m) d := ah (vecMulM h) (ra h)

lemma ji : Function.Injective (J (d := d) h) := by
  intro x y e
  funext i
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left h (congrArg Fin.val (congrFun e i)))

lemma rj (x : Vec m d) : R h (J h x) = 0 :=
  funext fun i => Fin.ext (Nat.mul_mod_right m (x i).val)

lemma ker (x : Vec (m*m) d) (e : R h x = 0) : J h (vecDivM h x) = x := by
  funext i
  have t : (x i).val % m = 0 := congrArg Fin.val (congrFun e i)
  apply Fin.ext
  exact (by simpa [t] using Nat.mod_add_div (x i).val m : m * ((x i).val / m) = (x i).val)

lemma desc (f : Vec (m*m) d → Vec (m*m) d)
    (a : ∀ x y, f (x+y) = f x + f y) (b : ∀ x, R h (f x) = 0)
    (x : Vec (m*m) d) : f (vecLift h (R h x)) = f x := by
  let g := ah f a
  change g _ = g _
  rw [← sub_eq_zero, ← map_sub]
  let u := vecLift h (R h x) - x
  have e : R h u = 0 := by simp [u, rl]
  change g u = 0
  rw [← ker h u e]
  generalize vecDivM h u = v
  have t : J h v = m • vecLift h v := by rw [← scale h, rl]; rfl
  rw [t, map_nsmul]
  change m • f _ = _
  rw [← scale h, b]
  exact map_zero (J h)

lemma jr (x : Vec (m*m) d) : J h (R h x) = m • x := scale h x
end

section
variable {hm : 1 < m} {A : FinAlg m d hm} (L : BilinLift A)
abbrev pos (hm : 1 < m) := Nat.lt_trans Nat.zero_lt_one hm

lemma rm (x y : Vec (m*m) d) :
    R (pos hm) (L.mul0 x y) = A.mul (R (pos hm) x) (R (pos hm) y) := L.mod_eq x y

lemma ml (x y z : Vec (m*m) d) : L.mul0 (x+y) z = L.mul0 x z + L.mul0 y z :=
  L.mul0_add_left x y z
lemma mr (x y z : Vec (m*m) d) : L.mul0 x (y+z) = L.mul0 x y + L.mul0 x z :=
  L.mul0_add_right x y z

lemma jl (x : Vec m d) (y : Vec (m*m) d) :
    J (pos hm) (A.mul x (R (pos hm) y)) = L.mul0 (J (pos hm) x) y := by
  let h := pos hm
  have t := map_nsmul (ah (fun a => L.mul0 a y) (fun a b => ml L a b y)) m (vecLift h x)
  change L.mul0 (m • vecLift h x) y = m • L.mul0 (vecLift h x) y at t
  rw [← jr h, ← jr h, rm, rl] at t
  exact t.symm

lemma jright (x : Vec (m*m) d) (y : Vec m d) :
    J (pos hm) (A.mul (R (pos hm) x) y) = L.mul0 x (J (pos hm) y) := by
  let h := pos hm
  have t := map_nsmul (ah (L.mul0 x) (mr L x)) m (vecLift h y)
  change L.mul0 x (m • vecLift h y) = m • L.mul0 x (vecLift h y) at t
  rw [← jr h, ← jr h, rm, rl] at t
  exact t.symm

def asr (x y z : Vec (m*m) d) := L.mul0 (L.mul0 x y) z - L.mul0 x (L.mul0 y z)
lemma az (x y z : Vec (m*m) d) : R (pos hm) (asr L x y z) = 0 := by
  simp only [asr, map_sub, rm, A.mul_assoc, sub_self]
lemma a1 (x y z w : Vec (m*m) d) : asr L (x+y) z w = asr L x z w + asr L y z w := by
  simp only [asr, ml]; abel
lemma a2 (x y z w : Vec (m*m) d) : asr L x (y+z) w = asr L x y w + asr L x z w := by
  simp only [asr, ml, mr]; abel
lemma a3 (x y z w : Vec (m*m) d) : asr L x y (z+w) = asr L x y z + asr L x y w := by
  simp only [asr, mr]; abel

lemma obs (x y z : Vec (m*m) d) :
    J (pos hm) (liftObstructionFn L (R (pos hm) x) (R (pos hm) y) (R (pos hm) z)) =
    asr L x y z := by
  let h := pos hm
  simp only [liftObstructionFn, vs]
  change J h (vecDivM h (asr L _ _ _)) = _
  rw [ker h _ (az L _ _ _)]
  rw [desc h (fun u => asr L u _ _) (fun a b => a1 L a b _ _) (fun a => az L a _ _) x,
      desc h (fun u => asr L x u _) (fun a b => a2 L x a b _) (fun a => az L x a _) y,
      desc h (asr L x y) (a3 L x y) (az L x y) z]

lemma cov (h : 0 < m) (P : Vec m d → Prop) (q : ∀ x, P (R h x)) : ∀ x, P x :=
  fun x => rl h x ▸ q (vecLift h x)

def omegaL : Hoch3 A where
  fn := liftObstructionFn L
  add_1 := by
    iterate 4 apply cov (pos hm); intro
    apply ji (pos hm)
    simp only [va, ← map_add (R (pos hm)), map_add (J (pos hm)), obs, a1]
  add_2 := by
    iterate 4 apply cov (pos hm); intro
    apply ji (pos hm)
    simp only [va, ← map_add (R (pos hm)), map_add (J (pos hm)), obs, a2]
  add_3 := by
    iterate 4 apply cov (pos hm); intro
    apply ji (pos hm)
    simp only [va, ← map_add (R (pos hm)), map_add (J (pos hm)), obs, a3]

lemma coc : IsHoch3Cocycle A (omegaL L) := by
  unfold IsHoch3Cocycle
  iterate 4 apply cov (pos hm); intro
  apply ji (pos hm)
  simp only [hochDiff3, omegaL, va, vs, vz, map_add, map_sub, map_zero,
    ← rm L, jl L, jright L, obs]
  unfold asr
  rw [show ∀ x y z, L.mul0 x (y-z) = L.mul0 x y - L.mul0 x z from
    fun x y z => map_sub (ah (L.mul0 x) (mr L x)) y z,
    show ∀ x y z, L.mul0 (x-y) z = L.mul0 x z - L.mul0 y z from
    fun x y z => map_sub (ah (fun a => L.mul0 a z) (fun a b => ml L a b z)) x y]
  abel

lemma pf (μ : Hoch2 A) (x y : Vec (m*m) d) :
    perturbLiftFn L μ x y =
      L.mul0 x y + J (pos hm) (μ.fn (R (pos hm) x) (R (pos hm) y)) := rfl

def pert (μ : Hoch2 A) : BilinLift A where
  mul0 := perturbLiftFn L μ
  mul0_add_left := by
    intro x y z
    have e : ∀ a b c, μ.fn (a+b) c = μ.fn a c + μ.fn b c := μ.add_left
    simp only [va, pf, ml, map_add, e]
    abel
  mul0_add_right := by
    intro x y z
    have e : ∀ a b c, μ.fn a (b+c) = μ.fn a b + μ.fn a c := μ.add_right
    simp only [va, pf, mr, map_add, e]
    abel
  mod_eq := by
    intro x y
    change R (pos hm) _ = _
    rw [pf, map_add, rj, add_zero, rm]
    rfl

lemma shift (μ : Hoch2 A) (K : BilinLift A)
    (e : ∀ x y, K.mul0 x y = perturbLiftFn L μ x y) :
    ∀ x y z, liftObstructionFn K x y z =
      vecSub (pos hm) ((omegaL L).fn x y z) (hochDiff2 A μ x y z) := by
  iterate 3 apply cov (pos hm); intro
  apply ji (pos hm)
  simp only [vs, omegaL, obs, hochDiff2, va, map_sub, map_add, jl L, jright L, asr,
    e, pf, ml, mr, rj, rm, add_zero]
  abel

lemma diff (K : BilinLift A) :
    ∃ μ : Hoch2 A, ∀ x y, K.mul0 x y = perturbLiftFn L μ x y := by
  let h := pos hm
  let f := fun x y => K.mul0 x y - L.mul0 x y
  have b : ∀ x y, R h (f x y) = 0 := by intro x y; simp only [f, map_sub, rm, sub_self]
  have l : ∀ x y z, f (x+y) z = f x z + f y z := by
    intros; simp only [f, ml]; abel
  have r : ∀ x y z, f x (y+z) = f x y + f x z := by
    intros; simp only [f, mr]; abel
  let g := fun x y => vecDivM h (f (vecLift h x) (vecLift h y))
  have eq (x y) : J h (g (R h x) (R h y)) = f x y := by
    unfold g
    rw [ker h _ (b _ _), desc h (fun u => f u _) (fun a c => l a c _) (fun a => b a _) x,
      desc h (f x) (r x) (b x) y]
  refine ⟨⟨g, ?_, ?_⟩, ?_⟩
  · iterate 3 apply cov h; intro
    apply ji h
    simp only [va, ← map_add (R h), map_add (J h), eq, l]
  · iterate 3 apply cov h; intro
    apply ji h
    simp only [va, ← map_add (R h), map_add (J h), eq, r]
  · intro x y
    rw [pf]
    change _ = _ + J h (g (R h x) (R h y))
    rw [eq, add_comm, sub_add_cancel]

lemma flat : IsFlatAssocLift L ↔ ∀ x y z, liftObstructionFn L x y z = 0 := by
  constructor
  · intro e
    iterate 3 apply cov (pos hm); intro
    apply ji (pos hm)
    rw [obs, map_zero, asr, e, sub_self]
  · intro e x y z
    apply sub_eq_zero.mp
    change asr L x y z = _
    rw [← obs, e, map_zero]

lemma criterion : (∃ K : BilinLift A, IsFlatAssocLift K) ↔ IsHoch3Coboundary A (omegaL L) := by
  constructor
  · rintro ⟨K, hk⟩
    obtain ⟨μ, e⟩ := diff L K
    refine ⟨μ, fun x y z => ?_⟩
    have t := shift L μ K e x y z
    rw [(flat K).mp hk, vs] at t
    exact (sub_eq_zero.mp t.symm).symm
  · rintro ⟨μ, e⟩
    refine ⟨pert L μ, (flat _).mpr fun x y z => ?_⟩
    rw [shift L μ _ (fun _ _ => rfl), vs, e, sub_self]
end

section
variable (hn : 0 < n)

def row (hn : 0 < n) (k : Fin (n*n)) : Fin n :=
  ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩
def col (hn : 0 < n) (k : Fin (n*n)) : Fin n :=
  ⟨k.val % n, Nat.mod_lt _ hn⟩

lemma ri (i j : Fin n) : row hn (matIdx i j) = i := by
  apply Fin.ext
  change (i.val*n+j.val)/n = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, zero_add]
lemma ci (i j : Fin n) : col hn (matIdx i j) = j := by
  apply Fin.ext
  change (i.val*n+j.val)%n = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

include hn in
lemma entries {X : Type} {a b : Fin (n*n) → X}
    (e : ∀ i j, a (matIdx i j) = b (matIdx i j)) : a = b := by
  funext k
  have t : matIdx (row hn k) (col hn k) = k := Fin.ext (Nat.div_add_mod' k.val n)
  rw [← t]; exact e _ _

lemma mm (h : 0 < m) (a b : Vec m (n*n)) (i j : Fin n) :
    matMul h hn a b (matIdx i j) = ∑ r, a (matIdx i r) * b (matIdx r j) := by
  change finSum h (fun r => a (matIdx (row hn (matIdx i j)) r) *
    b (matIdx r (col hn (matIdx i j)))) = _
  rw [ri, ci, fs]

lemma im (a b : Fin (n*n) → ℤ) (i j : Fin n) :
    intMatMul hn a b (matIdx i j) = ∑ r, a (matIdx i r) * b (matIdx r j) := by
  have t (f : Fin n → ℤ) (k) (hk : k ≤ n) :
      intSumAux k n hk f = ∑ i : Fin k, f (i.castLE hk) := by
    induction k with
    | zero => simp [intSumAux]
    | succ k ih =>
      rw [intSumAux, ih, Fin.sum_univ_castSucc]
      rfl
  change intSumAux n n le_rfl (fun r => a (matIdx (row hn (matIdx i j)) r) *
    b (matIdx r (col hn (matIdx i j)))) = _
  rw [ri, ci, t]
  rfl

lemma plus (x y : Vec m d) (i) : (x+y) i = x i + y i := rfl
lemma minus (x y : Vec m d) (i) : (x-y) i = x i - y i := rfl

def ma (hm : 1 < m) (hn : 0 < n) : FinAlg m (n*n) hm where
  mul := matMul (pos hm) hn
  mul_add_left := by
    intro a b c
    apply entries hn
    intros; simp only [mm, va, plus, add_mul, Finset.sum_add_distrib]
  mul_add_right := by
    intro a b c
    apply entries hn
    intros; simp only [mm, va, plus, mul_add, Finset.sum_add_distrib]
  mul_assoc := by
    intro a b c
    apply entries hn
    intros; simp only [mm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

lemma redEntry (h : 0 < m) (a : Vec (m*m) d) (i) : vecMod h a i = red h (a i) := rfl

def maLift (hm : 1 < m) (hn : 0 < n) : BilinLift (ma hm hn) where
  mul0 := matMul (Nat.mul_pos (pos hm) (pos hm)) hn
  mul0_add_left := (ma (one_lt_mul_of_lt_of_le hm hm.le) hn).mul_add_left
  mul0_add_right := (ma (one_lt_mul_of_lt_of_le hm hm.le) hn).mul_add_right
  mod_eq := by
    intro x y
    apply entries hn
    intros; simp only [ma, redEntry, mm, map_sum, map_mul]

lemma intEntry (h : 0 < m) (a : Fin d → ℤ) (i) : intVecMod h a i = (a i : Fin m) :=
  Fin.ext (Fin.val_intCast (a i) |>.symm)

lemma intL (hm : 1 < m) (a b c : Fin (n*n) → ℤ) :
    intMatMul hn (intMatMul hn a b) c = intMatMul hn a (intMatMul hn b c) ∧
    intVecMod (pos hm) (intMatMul hn a b) =
      (ma hm hn).mul (intVecMod (pos hm) a) (intVecMod (pos hm) b) := by
  constructor <;> apply entries hn <;> intros
  · simp only [im, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  · simp only [ma, mm, intEntry, im, Int.cast_sum, Int.cast_mul]

variable (hm : 1 < m)

def unitRow (hn : 0 < n) (i : Fin n) : Vec m (n*n) :=
  fun k => if row hn k = ⟨0, hn⟩ ∧ col hn k = i then 1 else 0
lemma ue (i r s : Fin n) :
    unitRow (m := m) hn i (matIdx r s) = if r = ⟨0,hn⟩ ∧ s = i then 1 else 0 := by
  simp only [unitRow, ri, ci]

lemma sm (a : Fin m) (x : Vec m d) (k) : (a.val • x) k = a * x k := by
  change a.val • x k = _
  rw [nsmul_eq_mul, Fin.cast_val_eq_self]

lemma evsum (x : Fin n → Vec m d) (k) : (∑ i, x i) k = ∑ i, x i k :=
  map_sum (ah (fun y : Vec m d => y k) (fun _ _ => rfl)) x Finset.univ

lemma expandRow (i : Fin n) (x : Vec m (n*n)) :
    (ma hm hn).mul (unitRow hn i) x =
      ∑ r : Fin n, (x (matIdx i r)).val • unitRow hn r := by
  apply entries hn
  intro r s
  simp only [ma, mm, ue, evsum, sm]
  by_cases e : r = ⟨0,hn⟩ <;> simp [e, ite_mul, mul_ite]

def contract (w : Hoch3 (ma hm hn)) : Hoch2 (ma hm hn) where
  fn x y k := w.fn (unitRow hn (row hn k)) x y (matIdx ⟨0,hn⟩ (col hn k))
  add_left := by intros; funext k; rw [w.add_2]; rfl
  add_right := by intros; funext k; rw [w.add_3]; rfl

lemma ce (w : Hoch3 (ma hm hn)) (x y) (i j : Fin n) :
    (contract hn hm w).fn x y (matIdx i j) =
    w.fn (unitRow hn i) x y (matIdx ⟨0,hn⟩ j) := by
  simp only [contract, ri, ci]

lemma van : VanishesHH3 (ma hm hn) := by
  intro w hw
  refine ⟨contract hn hm w, fun x y z => ?_⟩
  apply entries hn
  intro i j
  have e := congrFun (hw (unitRow hn i) x y z) (matIdx ⟨0,hn⟩ j)
  let f := ah (fun u => w.fn u y z) (fun a b => w.add_1 a b y z)
  have ex : w.fn ((ma hm hn).mul (unitRow hn i) x) y z =
      ∑ r : Fin n, (x (matIdx i r)).val • w.fn (unitRow hn r) y z := by
    change f _ = _
    rw [expandRow, map_sum]
    simp only [map_nsmul]; rfl
  simp only [hochDiff3, va, vs, plus, minus, ex, evsum, sm] at e
  have prod (u v) (r s : Fin n) : (ma hm hn).mul u v (matIdx r s) =
      ∑ k, u (matIdx r k) * v (matIdx k s) := mm hn _ _ _ _ _
  simp only [prod, ue, true_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  change _ = (0 : Fin m) at e
  simp only [hochDiff2, va, vs, plus, minus, prod, ce]
  rw [← sub_eq_zero]
  convert congrArg Neg.neg e using 1 <;> abel
end

section
open PowerSeries
def cut (m : ℕ) [NeZero m] (f : PowerSeries (Fin m)) : Vec m m :=
  fun i => coeff i.val f

lemma cover (P : Vec m m → Prop) (q : ∀ f, P (cut m f)) : ∀ x, P x := by
  intro x
  let f := PowerSeries.mk (fun i => if h : i < m then x ⟨i,h⟩ else 0)
  have e : cut m f = x := by funext i; simp [cut, f, i.isLt]
  rw [← e]; exact q _

lemma ca (f g : PowerSeries (Fin m)) : cut m (f+g) = cut m f + cut m g := by
  funext i
  exact map_add (coeff i.val) f g
lemma cz : cut m 0 = 0 := by funext i; exact map_zero (coeff i.val)

variable (hm : 1 < m)

lemma cm (f g : PowerSeries (Fin m)) :
    truncPolyMul m hm (cut m f) (cut m g) = cut m (f*g) := by
  funext k
  simp only [truncPolyMul, fs, cut, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g)]
  let F := fun r : ℕ => coeff r f * coeff (k.val-r) g
  trans ∑ r : Fin m, if r.val ≤ k.val then F r.val else 0
  · apply Finset.sum_congr rfl
    intro i _
    split <;> rfl
  change (∑ r : Fin m, (fun i : ℕ => if i ≤ k.val then F i else 0) r.val) =
    ∑ i ∈ Finset.range (k.val+1), F i
  rw [← Finset.sum_range (fun i => if i ≤ k.val then F i else 0), ← Finset.sum_range_add_sum_Ico _ k.isLt]
  have z : ∑ i ∈ Finset.Ico (k.val+1) m, (if i ≤ k.val then F i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (Nat.not_le.mpr (Finset.mem_Ico.mp hi).1)
  rw [z, add_zero]
  exact Finset.sum_congr rfl fun i hi => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma cd (f : PowerSeries (Fin m)) :
    truncPolyDeriv m hm (cut m f) = cut m (derivative (Fin m) f) := by
  funext k
  simp only [truncPolyDeriv, cut, coeff_derivative]
  split
  next h =>
    change (⟨k.val+1,h⟩ : Fin m) * coeff (k.val+1) f = _
    rw [mul_comm]
    congr 1
    apply Fin.ext
    rw [← Nat.cast_succ, Fin.val_natCast]
    exact (Nat.mod_eq_of_lt h).symm
  next h =>
    have e : k.val.succ = m := by omega
    have t : ((↑k.val : Fin m) + 1) = 0 := by
      rw [← Nat.cast_succ, e]; simp
    rw [t, mul_zero]; rfl

def vg (m : ℕ) [NeZero m] : AbGrp (Vec m m) :=
  ⟨0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel⟩

def ga (m : ℕ) [NeZero m] : ∀ i, AbGrp (truncDeRhamDeg m i)
  | 0 => vg m
  | 1 => vg m
  | _+2 => ⟨(), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ => rfl⟩

def gm (hm : 1 < m) : ∀ i j, truncDeRhamDeg m i → truncDeRhamDeg m j →
    truncDeRhamDeg m (i+j)
  | 0, 0, x, y => truncPolyMul m hm x y
  | 0, 1, x, y => truncPolyMul m hm x y
  | 1, 0, x, y => truncPolyMul m hm x y
  | _, _, _, _ => (ga m _).zero

def gd (hm : 1 < m) : ∀ i, truncDeRhamDeg m i → truncDeRhamDeg m (i+1)
  | 0, x => truncPolyDeriv m hm x
  | _+1, _ => ()

omit [NeZero m] in
lemma high {i : ℕ} (h : 2 ≤ i) (x y : truncDeRhamDeg m i) : x = y := by
  rcases i with _|(_|i) <;> first | omega | rfl


lemma tl : ∀ a b c : Vec m m, truncPolyMul m hm (a+b) c =
    truncPolyMul m hm a c + truncPolyMul m hm b c := by
  iterate 3 apply cover; intro
  rw [← ca, cm, cm, cm, add_mul, ca]
lemma tr : ∀ a b c : Vec m m, truncPolyMul m hm a (b+c) =
    truncPolyMul m hm a b + truncPolyMul m hm a c := by
  iterate 3 apply cover; intro
  rw [← ca, cm, cm, cm, mul_add, ca]
lemma tu : ∀ a : Vec m m, truncPolyMul m hm (cut m 1) a = a := by
  apply cover; intro; rw [cm, one_mul]
lemma ta : ∀ a b c : Vec m m, truncPolyMul m hm (truncPolyMul m hm a b) c =
    truncPolyMul m hm a (truncPolyMul m hm b c) := by
  iterate 3 apply cover; intro
  simp only [cm, mul_assoc]
lemma tc : ∀ a b : Vec m m, truncPolyMul m hm a b = truncPolyMul m hm b a := by
  iterate 2 apply cover; intro
  rw [cm, cm, mul_comm]
lemma td : ∀ a b : Vec m m, truncPolyDeriv m hm (a+b) =
    truncPolyDeriv m hm a + truncPolyDeriv m hm b := by
  iterate 2 apply cover; intro
  rw [← ca, cd, cd, cd, map_add, ca]
lemma tp : ∀ a b : Vec m m, truncPolyDeriv m hm (truncPolyMul m hm a b) =
    truncPolyMul m hm (truncPolyDeriv m hm a) b + truncPolyMul m hm a (truncPolyDeriv m hm b) := by
  iterate 2 apply cover; intro
  simp only [cm, cd, Derivation.leibniz, smul_eq_mul, ← ca, add_comm, mul_comm]

def dg (hm : 1 < m) : CommDGAlg where
  deg := truncDeRhamDeg m
  ab := ga m
  one := cut m 1
  mul := fun {i j} => gm hm i j
  mul_add_left := by
    rintro (_|(_|i)) (_|(_|j)) a b c <;> first | apply high; omega | exact tl hm a b c
  mul_add_right := by
    rintro (_|(_|i)) (_|(_|j)) a b c <;> first | apply high; omega | exact tr hm a b c
  one_mul := by
    rintro (_|(_|j)) a <;> first | apply high; omega | exact tu hm a
  mul_assoc := by
    rintro (_|(_|i)) (_|(_|j)) (_|(_|k)) a b c <;> first | apply high; omega | exact ta hm a b c
  mul_comm := by
    rintro (_|(_|i)) (_|(_|j)) a b <;> first | apply high; omega | exact tc hm a b
  d := gd hm
  d_add := by
    rintro (_|i) a b
    · exact td hm a b
    · rfl
  d_sq := by intros; rfl
  leibniz := by
    rintro (_|i) (_|j) a b <;> first | apply high; omega | exact tp hm a b
end

section
variable {U V : Type} {G : AbGrp U} {H : AbGrp V}

lemma cancelG (G : AbGrp U) {a b c} (e : G.add a b = G.add a c) : b = c := by
  have t := congrArg (G.add (G.neg a)) e
  rwa [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a), G.add_neg_cancel,
    G.zero_add, G.zero_add] at t

lemma zeroG (G : AbGrp U) (H : AbGrp V) (f : U → V)
    (e : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  apply cancelG H (a := f G.zero)
  rw [← e, G.zero_add, H.add_comm _ H.zero, H.zero_add]

lemma mapN (G : AbGrp U) (H : AbGrp V) (f : U → V)
    (e : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (n : ℕ) (x : U) :
    f (abGrpNsmul G n x) = abGrpNsmul H n (f x) := by
  induction n with
  | zero => exact zeroG G H f e
  | succ n ih => rw [abGrpNsmul, e, ih, abGrpNsmul]

lemma eqN (G : AbGrp U) (H : AbGrp V) (f : U → V)
    (e : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (n : ℕ)
    (k : ∀ x, abGrpNsmul G n x = G.zero → f x = H.zero)
    (x y : U) (t : abGrpNsmul G n x = abGrpNsmul G n y) : f x = f y := by
  have a (b c : U) : abGrpNsmul G n (G.add b c) =
      G.add (abGrpNsmul G n b) (abGrpNsmul G n c) := by
    clear k t
    induction n with
    | zero => exact (G.zero_add _).symm
    | succ n ih =>
      rw [abGrpNsmul, ih, abGrpNsmul, abGrpNsmul, G.add_assoc,
        G.add_assoc, ← G.add_assoc _ b c, G.add_comm _ b, G.add_assoc]
  have z : abGrpNsmul G n G.zero = G.zero := zeroG G G _ a
  have s := k (G.add (G.neg y) x) (by rw [a, t, ← a, G.add_comm, G.add_neg_cancel, z])
  rw [e] at s
  apply cancelG H (a := f (G.neg y))
  rw [s, ← e, G.add_comm, G.add_neg_cancel, zeroG G H f e]
end

section
variable (T : CommDGAlg)
def powG (x : T.deg 0) : ℕ → T.deg 0
  | 0 => T.one
  | n+1 => T.mul (powG x n) x

lemma derivG (x : T.deg 0) (n : ℕ) :
    T.d 0 (powG T x (n+1)) =
      abGrpNsmul (T.ab 1) (n+1) (T.mul (powG T x n) (T.d 0 x)) := by
  induction n with
  | zero =>
    have u (a : T.deg 0) : T.mul T.one a = a := T.one_mul a
    have v (a : T.deg 1) : T.mul T.one a = a := T.one_mul a
    simp only [powG, u, v, abGrpNsmul, (T.ab 1).zero_add]
  | succ n ih =>
    have l (a b : T.deg 0) : T.d 0 (T.mul a b) =
        (T.ab 1).add (T.mul (T.d 0 a) b) (T.mul a (T.d 0 b)) := T.leibniz a b
    have r (a : T.deg 0) (b : T.deg 1) :
        T.mul (T.mul a b) x = T.mul (T.mul a x) b := by
      have c : T.mul b x = T.mul x b := T.mul_comm b x
      exact (T.mul_assoc a b x).trans ((congrArg (T.mul a) c).trans (T.mul_assoc a x b).symm)
    have t := mapN (T.ab 1) (T.ab 1) (fun u => T.mul u x)
      (fun a b => T.mul_add_left a b x) (n+1) (T.mul (powG T x n) (T.d 0 x))
    rw [powG, l, ih, t, r]
    rfl

lemma noLift {A : CommDGAlg} (π : CommDGAlgHom T A) (n : ℕ) (u : A.deg 0)
    (sur : ∀ a, ∃ x, π.map 0 x = a)
    (kern : ∀ x, π.map 0 x = (A.ab 0).zero →
      ∃ y, x = abGrpNsmul (T.ab 0) (n+1) y)
    (tors : ∀ x, abGrpNsmul (T.ab 1) (n+1) x = (T.ab 1).zero →
      π.map 1 x = (A.ab 1).zero)
    (nilp : powG A u (n+1) = (A.ab 0).zero)
    (ne : ¬ IsDGCoboundary A 0 (A.mul (powG A u n) (A.d 0 u))) : False := by
  obtain ⟨x, e⟩ := sur u
  have p (k : ℕ) : π.map 0 (powG T x k) = powG A u k := by
    induction k with
    | zero => exact π.map_one
    | succ k ih =>
      exact (π.map_mul (powG T x k) x).trans (by rw [ih, e]; rfl)
  obtain ⟨y, hy⟩ := kern _ ((p _).trans nilp)
  have t := congrArg (T.d 0) hy
  rw [derivG, mapN _ _ _ (T.d_add 0)] at t
  have s := eqN _ _ _ (π.map_add 1) _ tors _ _ t
  apply ne
  refine ⟨π.map 0 y, ?_⟩
  rw [← π.map_d, ← s]
  rw [show π.map 1 (T.mul (powG T x n) (T.d 0 x)) =
    A.mul (π.map 0 (powG T x n)) (π.map 1 (T.d 0 x)) from π.map_mul (powG T x n) (T.d 0 x), p,
    show π.map 1 (T.d 0 x) = A.d 0 (π.map 0 x) from π.map_d 0 x, e]

open PowerSeries
variable (hm : 1 < m)

def gen (hm : 1 < m) : (dg hm).deg 0 := cut m X

lemma pg (k : ℕ) : powG (dg hm) (gen hm) k = cut m (X^k) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [powG, ih, pow_succ]
    exact cm hm _ _

lemma nilG : powG (dg hm) (gen hm) m = ((dg hm).ab 0).zero := by
  rw [pg]
  change cut m (X^m) = 0
  funext i
  simp only [cut, coeff_X_pow, if_neg (ne_of_lt i.isLt)]
  rfl

lemma notExact : ¬ IsDGCoboundary (dg hm) 0
    ((dg hm).mul (powG (dg hm) (gen hm) (m-1)) ((dg hm).d 0 (gen hm))) := by
  rw [pg]
  rintro ⟨y, e⟩
  change truncPolyDeriv m hm y =
    truncPolyMul m hm (cut m (X^(m-1))) (truncPolyDeriv m hm (cut m X)) at e
  rw [cd, cm, derivative_X, mul_one] at e
  have t := congrFun e ⟨m-1, by omega⟩
  have h : ¬ m-1+1 < m := by omega
  simp only [truncPolyDeriv, h, ↓reduceDIte, cut, coeff_X_pow, if_true] at t
  have q : (0 : Fin m).val = (1 : Fin m).val := congrArg Fin.val t
  change 0 = 1 % m at q
  rw [Nat.mod_eq_of_lt hm] at q
  contradiction

lemma charG (x : (dg hm).deg 1) :
    abGrpNsmul ((dg hm).ab 1) m x = ((dg hm).ab 1).zero := by
  change Vec m m at x
  change abGrpNsmul (vg m) m x = (0 : Vec m m)
  have e (k : ℕ) (y : Vec m m) : abGrpNsmul (vg m) k y = k • y := by
    induction k with
    | zero => rw [zero_smul]; rfl
    | succ k ih => rw [abGrpNsmul, ih, succ_nsmul]; rfl
  rw [e]
  funext i
  change m • x i = (0 : Fin m)
  rw [nsmul_eq_mul]; simp

lemma impossible (π : CommDGAlgHom T (dg hm))
    (sur : ∀ a, ∃ x, π.map 0 x = a)
    (kern : ∀ x, π.map 0 x = ((dg hm).ab 0).zero →
      ∃ y, x = abGrpNsmul (T.ab 0) m y)
    (tors : ∀ x, abGrpNsmul (T.ab 1) m x = (T.ab 1).zero →
      π.map 1 x = ((dg hm).ab 1).zero) : False := by
  apply noLift T π (m-1) (gen hm) sur _ _ _ (notExact hm)
  all_goals rw [Nat.sub_add_cancel hm.le]
  · exact kern
  · exact tors
  · exact nilG hm
end

lemma odd (T : CommDGAlg) (π : CommDGAlgHom T oddSqDGAlg)
    (h : ∀ c : T.deg 2, IsDGCocycle T 2 c →
      IsDGCoboundary T 1 (abGrpNsmul (T.ab 2) 2 c) → IsDGCoboundary T 1 c) :
    ¬ ∃ x : T.deg 1, IsDGCocycle T 1 x ∧ π.map 1 x = ⟨1, by omega⟩ := by
  rintro ⟨x, hx, e⟩
  have a : T.mul x x = (T.ab 2).neg (T.mul x x) := T.mul_comm x x
  have b : abGrpNsmul (T.ab 2) 2 (T.mul x x) = (T.ab 2).zero := by
    change (T.ab 2).add ((T.ab 2).add (T.ab 2).zero (T.mul x x)) (T.mul x x) = _
    rw [(T.ab 2).zero_add]
    exact (congrArg ((T.ab 2).add (T.mul x x)) a).trans ((T.ab 2).add_neg_cancel _)
  have c : IsDGCocycle T 2 (T.mul x x) := by
    have l : T.d 2 (T.mul x x) = (T.ab 3).add (T.mul (T.d 1 x) x)
        ((T.ab 3).neg (T.mul x (T.d 1 x))) := T.leibniz x x
    have u : T.mul (T.d 1 x) x = T.mul x (T.d 1 x) := T.mul_comm (T.d 1 x) x
    exact l.trans ((congrArg (fun y => (T.ab 3).add y ((T.ab 3).neg (T.mul x (T.d 1 x)))) u).trans
      ((T.ab 3).add_neg_cancel _))
  obtain ⟨y, hy⟩ := h _ c ⟨(T.ab 1).zero,
    (zeroG _ _ _ (T.d_add 1)).trans b.symm⟩
  have t := (π.map_d 1 y).symm.trans ((congrArg (π.map 2) hy).trans (π.map_mul x x))
  rw [e] at t
  exact Nat.zero_ne_one (congrArg (@Fin.val 2) t)

end
end Lifting
open Lifting

theorem OMA.solution : type_of% @OMA.S_mo_196229.main := by
  refine ⟨?_, ?_, ?_, odd⟩
  · intro m d hm A L
    let : NeZero m := ⟨(pos hm).ne'⟩
    exact ⟨omegaL L, fun _ _ _ => rfl, coc L, shift L, criterion L⟩
  · intro m n hm hn
    let : NeZero m := ⟨(pos hm).ne'⟩
    exact ⟨ma hm hn, fun _ _ => rfl, van hn hm,
      ⟨maLift hm hn, (ma (one_lt_mul_of_lt_of_le hm hm.le) hn).mul_assoc⟩, intL hn hm⟩
  · intro m hm
    let : NeZero m := ⟨(pos hm).ne'⟩
    refine ⟨dg hm, rfl, fun _ _ => rfl, fun _ => rfl, ⟨_, rfl, notExact hm⟩, ?_, ?_⟩
    · intro T L
      apply impossible T hm L.proj (L.proj_surj 0) (L.proj_ker 0)
      intro x hx
      obtain ⟨y, rfl⟩ := L.flat_p 1 x hx
      exact (mapN _ _ _ (L.proj.map_add 1) m y).trans (charG hm _)
    · intro T L
      apply impossible T hm L.proj (L.proj_surj 0) (L.proj_ker 0)
      intro x hx
      rw [L.p_torsion_free 1 x hx]
      exact zeroG _ _ _ (L.proj.map_add 1)
