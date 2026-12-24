import OMAStatements.S_oeis_a000373

/-!
Disproof of the dimension prediction at seven generators.
The mathematical construction follows Grishkov and Shestakov,
Commutative Moufang loops and alternative algebras, arXiv:0811.3787, §§2–3, cited by Matthew House at https://oeis.org/A000373.

We take three exterior letters per generator, with diagonal derivation
weights 0, 1, 2. Alternating coordinates separate the leading terms of
derived words. Each block is checked by multiplying the coordinate matrix
by an explicit inverse. The base-four key distinguishes the enumerated
multiplicity profiles. Distinct keys suffice, so no uniqueness of arbitrary
base-four expansions is assumed. The last section verifies freeness and
the identification of the derived subloop in the statement.
-/
namespace MoufangBound

def multiplicity (n singles doubles triples : ℕ) : ℕ :=
  n.choose singles * (n - singles).choose doubles * (n - singles - doubles).choose triples

def lower (n : ℕ) : ℕ :=
  (∑ s ∈ Finset.range 5, multiplicity n 3 s 0) +
  4 * multiplicity n 5 0 0 + 5 * multiplicity n 5 1 0 +
  6 * multiplicity n 5 2 0 + 20 * multiplicity n 7 0 0 +
  multiplicity n 6 0 1

example : lower 7 = 1007 := by decide

end MoufangBound

namespace MoufangBound
open OMA.S_oeis_a000373

theorem smith_seven : smith 7 = 1000 := by
  have b1 : bessel 1 = 1 := by rw [bessel]; simp [bessel]
  have b2 : bessel 2 = 3 := by
    rw [bessel, Fin.sum_univ_two]
    change (-1 : ℤ)^1 * 1^2 * bessel 0 + (-1)^0 * 2^2 * bessel 1 = 3
    rw [b1, bessel]; norm_num
  have b3 : bessel 3 = 19 := by
    rw [bessel, Fin.sum_univ_three]
    change (-1 : ℤ)^2 * 1^2 * bessel 0 + (-1)^1 * 3^2 * bessel 1 +
      (-1)^0 * 3^2 * bessel 2 = 19
    rw [b2, b1, bessel]; norm_num
  unfold smith
  rw [show Finset.Icc 1 ((7-1)/2 : ℕ) = {1,2,3} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, b1, b2, b3]
  decide

theorem disprove_of_embedding (f : (Fin 1007 → Fin 3) ↪ derived 7) : ¬ prediction := by
  intro h
  obtain ⟨m,hm,hc⟩ := h 7 (by decide)
  rw [smith_seven] at hm
  have eq : m = 1000 := by omega
  subst m
  have : Finite (derived 7) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  have hle := Nat.card_le_card_of_injective f f.injective
  rw [hc, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hle
  exact (Nat.pow_lt_pow_right (by decide : 1 < 3) (by decide : 1000 < 1007)).not_ge hle

end MoufangBound

namespace MoufangBound
open OMA.S_oeis_a000373

abbrev F := ZMod 3
abbrev Letter := Fin 7 × F
abbrev W := List Letter
def wt (u : W) := (u.map Prod.snd).sum
def oddW (u : W) : Bool := u.length % 2 == 1
def twist (u v : W) : F := if oddW u && oddW v then wt u - wt v else 1
def sgn (u v : W) : F := if oddW u && oddW v then -1 else 1

@[simp] theorem wt_append (u v : W) : wt (u ++ v) = wt u + wt v := by
  simp [wt]
@[simp] theorem odd_append (u v : W) : oddW (u ++ v) = xor (oddW u) (oddW v) := by
  unfold oddW
  simp only [List.length_append]
  apply Bool.eq_iff_iff.mpr; simp; omega

/-- Alternating tests implement the exterior relations in arbitrary contexts. -/
def Skew (t : W → F) : Prop :=
  ∀ a u v b : W, t (a ++ u ++ v ++ b) = sgn u v * t (a ++ v ++ u ++ b)

abbrev Test := {t : W → F // Skew t}
abbrev A := Test → F

def rightTest (t : Test) (u : W) : Test :=
  ⟨fun v => twist u v * t.val (u ++ v), by
    intro a p q b
    have h := t.property (u ++ a) p q b
    simp only [List.append_assoc] at h ⊢
    rw [h]
    have ht : twist u (a ++ (p ++ (q ++ b))) = twist u (a ++ (q ++ (p ++ b))) := by
      simp only [twist, oddW, List.length_append, wt_append]
      rw [add_left_comm p.length q.length, add_left_comm (wt p) (wt q)]
    rw [ht]; ring⟩

def atom (u : W) : A := fun t => t.val u
def B : Submodule F A := Submodule.span F (atom '' {u | u ≠ []})

theorem span_ind {P : A → Prop} {x : A} (hx : x ∈ B)
    (a : ∀ u : W, u ≠ [] → P (atom u)) (z : P 0)
    (p : ∀ x y, P x → P y → P (x+y))
    (s : ∀ (r : F) x, P x → P (r • x)) : P x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨u,hu,rfl⟩ := hy; exact a u hu
  | zero => exact z
  | add x y _ _ h k => exact p x y h k
  | smul r x _ h => exact s r x h

def leftTest (t : Test) (y : B) : Test :=
  ⟨fun u => y.val (rightTest t u), by
    apply span_ind (P := fun z => Skew (fun u => z (rightTest t u))) y.property
    · intro v _ a p q b
      have h := t.property a p q (b ++ v)
      simp only [atom, rightTest, List.append_assoc] at h ⊢
      rw [h]
      have ht : twist (a ++ (p ++ (q ++ b))) v = twist (a ++ (q ++ (p ++ b))) v := by
        simp only [twist, oddW, List.length_append, wt_append]
        rw [add_left_comm p.length q.length, add_left_comm (wt p) (wt q)]
      rw [ht]; ring
    · intro a p q b; simp
    · intro x y hx hy a p q b
      simp only [Pi.add_apply, hx a p q b, hy a p q b, mul_add]
    · intro r x hx a p q b
      simp only [Pi.smul_apply, smul_eq_mul, hx a p q b]; ring⟩

def prodA (x y : B) : B :=
  ⟨fun t => x.val (leftTest t y), by
    apply span_ind (P := fun z => (fun t => z (leftTest t y)) ∈ B) x.property
    · intro u hu
      apply span_ind (P := fun z => (fun t => z (rightTest t u)) ∈ B) y.property
      · intro v _
        exact B.smul_mem (twist u v) (Submodule.subset_span
          (show atom (u ++ v) ∈ atom '' {w | w ≠ []} from ⟨_, by simp [hu], rfl⟩))
      · exact B.zero_mem
      · exact fun _ _ => B.add_mem
      · exact fun r _ => B.smul_mem r
    · exact B.zero_mem
    · exact fun _ _ => B.add_mem
    · exact fun r _ => B.smul_mem r⟩

noncomputable section

def mono (u : W) (h : u ≠ []) : B :=
  ⟨atom u, Submodule.subset_span ⟨u,h,rfl⟩⟩

theorem b_ind {P : B → Prop} (x : B)
    (a : ∀ u : W, ∀ h : u ≠ [], P (mono u h)) (z : P 0)
    (p : ∀ x y, P x → P y → P (x+y))
    (s : ∀ (r : F) x, P x → P (r • x)) : P x := by
  obtain ⟨x,h⟩ := x
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨u,hu,rfl⟩ := hy; exact a u hu
  | zero => exact z
  | add x y _ _ h k => exact p _ _ h k
  | smul r x _ h => exact s r _ h

instance : Mul ↥B := ⟨prodA⟩

@[simp] theorem mono_prod (u v : W) (hu hv) :
    mono u hu * mono v hv = twist u v • mono (u ++ v) (by simp [hu]) := rfl

@[simp] theorem add_prod (x y z : B) : (x+y)*z = x*z + y*z := rfl
@[simp] theorem zero_prod (x : B) : 0*x = 0 := rfl
@[simp] theorem smul_prod (r : F) (x y : B) : (r • x)*y = r • (x*y) := rfl

theorem rotate (t : Test) (u v : W) : t.val (u ++ v) = sgn u v * t.val (v ++ u) := by
  simpa using t.property [] u v []

@[simp] theorem prod_add (x y z : B) : x*(y+z) = x*y + x*z := by
  induction x using b_ind with
  | a => rfl
  | z => rfl
  | p _ _ h k => simp only [add_prod,h,k]; abel
  | s _ _ h => simp only [smul_prod,h,smul_add]

@[simp] theorem prod_zero (x : B) : x*0 = 0 := by
  induction x using b_ind with
  | a => rfl
  | z => rfl
  | p _ _ h k => simp [h,k]
  | s _ _ h => simp [h]

@[simp] theorem prod_smul (r : F) (x y : B) : x*(r • y) = r • (x*y) := by
  induction x using b_ind with
  | a => rfl
  | z => simp
  | p _ _ h k => simp [h,k,smul_add]
  | s _ _ h => rw [smul_prod,h,smul_prod,smul_comm]

theorem prod_comm (x y : B) : x*y = y*x := by
  induction x using b_ind with
  | z => simp
  | p _ _ h k => simp [h,k]
  | s _ _ h => simp [h]
  | a u hu =>
    induction y using b_ind with
    | z => simp
    | p _ _ h k => simp [h,k]
    | s _ _ h => simp [h]
    | a v hv =>
      apply Subtype.ext; funext t
      change twist u v * t.val (u ++ v) = twist v u * t.val (v ++ u)
      rw [rotate t u v]
      unfold twist sgn
      cases oddW u <;> cases oddW v <;> simp <;> ring

theorem scalar_jac (u v w : W) :
    twist u v * twist (u ++ v) w +
    twist v w * twist (v ++ w) u * sgn (v ++ w) u +
    twist w u * twist (w ++ u) v * sgn w (u ++ v) = 0 := by
  have h : (3 : F) = 0 := by decide
  simp only [twist, sgn, odd_append, wt_append]
  cases oddW u <;> cases oddW v <;> cases oddW w <;> simp <;> ring_nf <;> simp [h]

theorem jac (x y z : B) : x*y*z + y*z*x + z*x*y = 0 := by
  induction x using b_ind with
  | z => simp
  | p _ _ h k => simp only [prod_add,add_prod]; abel_nf at *; grind
  | s _ _ h => simp only [prod_smul,smul_prod,← smul_add,h,smul_zero]
  | a u hu =>
    induction y using b_ind with
    | z => simp
    | p _ _ h k => simp only [prod_add,add_prod]; abel_nf at *; grind
    | s _ _ h => simp only [prod_smul,smul_prod,← smul_add,h,smul_zero]
    | a v hv =>
      induction z using b_ind with
      | z => simp
      | p _ _ h k => simp only [prod_add,add_prod]; abel_nf at *; grind
      | s _ _ h => simp only [prod_smul,smul_prod,← smul_add,h,smul_zero]
      | a w hw =>
        apply Subtype.ext; funext t
        change twist u v * (twist (u ++ v) w * t.val ((u ++ v) ++ w)) +
          twist v w * (twist (v ++ w) u * t.val ((v ++ w) ++ u)) +
          twist w u * (twist (w ++ u) v * t.val ((w ++ u) ++ v)) = 0
        rw [rotate t (v ++ w) u, List.append_assoc w u v, rotate t w (u ++ v),
          List.append_assoc u v w]
        linear_combination t.val (u ++ (v ++ w)) * scalar_jac u v w

theorem triple (x : B) : x + x + x = 0 := by
  have h : (3 : F) = 0 := by decide
  simpa [show (3 : F) = 1+1+1 by decide, add_smul] using
    (show (3 : F) • x = 0 by rw [h,zero_smul])

theorem alt (x y : B) : x*x*y = x*(x*y) := by
  have h := jac x x y
  rw [prod_comm y x, prod_comm (x*y) x] at h
  exact add_right_cancel (b := x*(x*y) + x*(x*y)) (by
    rw [← add_assoc,h,← add_assoc,triple])

theorem mono_square (u : W) (hu : u ≠ []) : mono u hu * mono u hu = 0 := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil hu
  apply Subtype.ext; funext t
  change twist (a::l) (a::l) * t.val ((a::l) ++ (a::l)) = 0
  have hh := t.property [] [a] [a] (l ++ l)
  have hs : sgn [a] [a] = -1 := rfl
  rw [hs] at hh
  simp only [List.nil_append,List.cons_append,neg_one_mul] at hh
  have hz : t.val (a::a::(l ++ l)) = 0 := by
    have eq := congrArg (fun c : F => c + c) hh
    generalize t.val (a::a::(l ++ l)) = c at hh ⊢
    revert hh; clear eq; revert c; decide
  have h := t.property [a] l [a] l
  simp only [List.append_assoc,List.cons_append,List.nil_append,hz,mul_zero] at h
  simp only [List.cons_append,h,mul_zero]

theorem cube (x : B) : x*x*x = 0 := by
  induction x using b_ind with
  | z => simp
  | a u hu => rw [mono_square,zero_prod]
  | s _ _ h => simp only [smul_prod,prod_smul,h,smul_zero]
  | p x y h k =>
    simp only [add_prod,prod_add]
    calc
      _ = x*x*x + y*y*y + (x*x*y + x*y*x + y*x*x) + (y*y*x + y*x*y + x*y*y) := by abel
      _ = 0 := by rw [h,k,jac,jac]; simp

theorem double_neg (x : B) : x + x = -x := eq_neg_of_add_eq_zero_left (triple x)

theorem four (x y z : B) : x*y*(x*z) = x*x*(y*z) := by
  have a := jac (x*y) x z
  rw [prod_comm (x*y) x, ← alt, prod_comm (x*z) (x*y),prod_comm z (x*y)] at a
  have b := jac (x*z) x y
  rw [prod_comm (x*z) x, ← alt, prod_comm y (x*z)] at b
  have c := jac (x*x) y z
  rw [prod_comm (y*z) (x*x),prod_comm z (x*x)] at c
  have d := congrArg (fun w : B => w*x) (jac x y z)
  simp only [add_prod,zero_prod] at d
  rw [prod_comm z x,prod_comm (y*z) x,prod_comm (x*(y*z)) x,← alt] at d
  have e : (x*y*(x*z) + x*y*(x*z)) - (x*x*(y*z) + x*x*(y*z)) = 0 := by
    calc
      _ = (x*x*y + 0)*z + x*y*(x*z) + x*y*z*x +
          (x*x*z*y + x*y*(x*z) + x*z*y*x) -
          (x*x*y*z + x*x*(y*z) + x*x*z*y) -
          (x*y*z*x + x*x*(y*z) + x*z*y*x) := by rw [add_zero]; abel
      _ = 0 := by rw [add_zero,a,b,c,d]; simp
  rw [double_neg,double_neg,sub_eq_zero,neg_inj] at e
  exact e

theorem sandwich (x y z : B) : x*(y*(x*z)) = x*x*y*z := by
  have a := jac (x*z) x y
  rw [prod_comm (x*z) x, ← alt, four,prod_comm ((y*(x*z))) x] at a
  have b := jac (x*x) z y
  rw [prod_comm (z*y) (x*x),prod_comm z y,prod_comm y (x*x)] at b
  exact add_left_cancel (a.trans b.symm)

theorem nil (x y : B) : x*(x*(x*y)) = 0 := by rw [sandwich,cube,zero_prod]

def op (x y : B) := x+y+x*y
def solve (x y : B) := (y-x) - x*(y-x) + x*(x*(y-x))

@[simp] theorem prod_sub (x y z : B) : x*(y-z) = x*y - x*z := by
  apply eq_sub_of_add_eq
  rw [← prod_add,sub_add_cancel]

theorem solves (x y : B) : op x (solve x y) = y := by
  unfold op solve
  simp only [prod_add,prod_sub,nil]
  abel

theorem cancels (x y : B) : solve x (op x y) = y := by
  unfold op solve
  simp only [prod_add,prod_sub,nil]
  abel

theorem op_moufang (x y z : B) : op x (op y (op x z)) = op (op (op x y) x) z := by
  unfold op
  simp only [prod_add,add_prod,sandwich]
  rw [prod_comm y x,prod_comm (x*y) x,alt x y,alt x z]
  have h := jac x y z
  rw [prod_comm (y*z) x,prod_comm z x,prod_comm (x*z) y] at h
  have k : y*(x*z) = x*y*z + x*y*z - x*(y*z) := by
    apply eq_sub_of_add_eq
    rw [double_neg,eq_neg_iff_add_eq_zero]; exact (by rw [← h]; abel)
  rw [k]; abel

def loopModel : CML B where
  e := 0
  mul := op
  div := solve
  unit := by intro x; simp [op]
  comm := by intro x y; unfold op; rw [prod_comm,add_comm x y]
  solve := solves
  cancel := cancels
  moufang := op_moufang

def High (k : ℕ) (x : B) : Prop :=
  ∀ t : Test, (∀ u : W, k ≤ u.length → t.val u = 0) → x.val t = 0

variable {x y z : B} {i j : ℕ}
theorem High.weaken (h : High i x) (hji : j ≤ i) : High j x :=
  fun t ht => h t (fun u hu => ht u (hji.trans hu))

theorem High.add (h : High i x) (k : High i y) : High i (x+y) := by
  intro t ht
  change x.val t + y.val t = 0
  rw [h t ht,k t ht,add_zero]

theorem High.sub (h : High i x) (k : High i y) : High i (x-y) := by
  intro t ht
  change x.val t - y.val t = 0
  rw [h t ht,k t ht,sub_zero]

theorem High.mul (h : High i x) (k : High j y) : High (i+j) (x*y) := by
  intro t ht
  apply h (leftTest t y)
  intro u hu
  apply k (rightTest t u)
  intro v hv
  change twist u v * t.val (u ++ v) = 0
  rw [ht _ (by simp only [List.length_append]; omega),mul_zero]

theorem positive (x : B) : High 1 x := by
  intro t ht
  apply span_ind (P := fun a => a t = 0) x.property
  · intro u h; exact ht u (List.length_pos_of_ne_nil h)
  · rfl
  · intro x y h k; simp [h,k]
  · intro r x h; simp [h]

def bracket (x y z : B) := x*y*z - x*(y*z)
def commutator (x y z : B) := solve (op x (op y z)) (op (op x y) z)

theorem high_bracket (h : High i x) (y z : B) : High (i+2) (bracket x y z) :=
  ((h.mul (positive y)).mul (positive z)).sub (h.mul ((positive y).mul (positive z)))

theorem leading (h : High i x) (y z : B) :
    High (i+3) (commutator x y z - bracket x y z) := by
  have diff : op (op x y) z - op x (op y z) = bracket x y z := by
    simp only [op,bracket,prod_add,add_prod]; abel
  let a := op x (op y z)
  have k := (high_bracket h y z).mul (positive a)
  rw [prod_comm] at k
  unfold commutator solve
  rw [diff]
  change High _ (bracket x y z - a*bracket x y z + a*(a*bracket x y z) - bracket x y z)
  rw [show bracket x y z - a*bracket x y z + a*(a*bracket x y z) - bracket x y z =
    a*(a*bracket x y z) - a*bracket x y z by abel]
  exact (((positive a).mul k).weaken (by omega)).sub k

theorem high_zero (i : ℕ) : High i 0 := fun _ _ => rfl

theorem High.smul (h : High i x) (r : F) : High i (r • x) := by
  intro t ht
  change r * x.val t = 0
  rw [h t ht,mul_zero]

theorem high_commutator (h : High i x) (y z : B) :
    High (i+2) (commutator x y z) := by
  have g := ((leading h y z).weaken (show i+2 ≤ i+3 by omega)).add (high_bracket h y z)
  rwa [sub_add_cancel] at g

theorem leading_step {b : B} (h : High i x) (k : High (i+1) (x-b)) (y z : B) :
    High (i+3) (commutator x y z - bracket b y z) := by
  have hb : bracket (x-b) y z = bracket x y z - bracket b y z := by
    have sub : ∀ a b c : B, (a-b)*c = a*c - b*c := by
      intro a b c; rw [prod_comm, prod_sub, prod_comm c a, prod_comm c b]
    simp only [bracket,sub]; abel
  have g := (leading h y z).add (high_bracket k y z)
  rwa [hb,sub_add_sub_cancel] at g

abbrev Index := Fin 7
abbrev Path := List (Index × Index)
def chain (i : Index) : Path → Word 7
  | [] => .gen i
  | (a,b)::p => assoc (chain i p) (.gen a) (.gen b)

def tensor (g : Index → B) (i : Index) : Path → B
  | [] => g i
  | (a,b)::p => bracket (tensor g i p) (g a) (g b)

def deg (p : Path) := 1 + 2 * p.length

theorem chain_lead (g : Index → B) (i : Index) (p : Path) :
    High (deg p) (eval loopModel g (chain i p)) ∧
    High (deg p + 1) (eval loopModel g (chain i p) - tensor g i p) := by
  induction p with
  | nil =>
    change High 1 (g i) ∧ High 2 (g i - g i)
    rw [sub_self]; exact ⟨positive _,high_zero _⟩
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    rw [show deg ((a,b)::p) = deg p + 2 by simp [deg]; omega]
    exact ⟨high_commutator ih.1 (g a) (g b),leading_step ih.1 ih.2 (g a) (g b)⟩

theorem chain_derived (i : Index) (p : Path) (h : p ≠ []) :
    Derived 7 (chain i p) := by
  obtain ⟨⟨a,b⟩,p,rfl⟩ := List.exists_cons_of_ne_nil h
  exact Derived.basic _ _ _

/-- A linear combination of leading terms can be realized by a derived word. -/
def Realizes (g : Index → B) (d : ℕ) (x : B) : Prop :=
  ∃ w : Word 7, Derived 7 w ∧ High d (eval loopModel g w) ∧
    High (d+1) (eval loopModel g w - x)

variable {g : Index → B} {d : ℕ}

theorem realizes_zero (g : Index → B) (d : ℕ) : Realizes g d 0 :=
  ⟨.one,.one,high_zero _,by change High _ ((0:B)-0); rw [sub_zero]; exact high_zero _⟩

theorem Realizes.add (h : Realizes g d x) (k : Realizes g d y) :
    Realizes g d (x+y) := by
  obtain ⟨u,hu,au,bu⟩ := h
  obtain ⟨v,hv,av,bv⟩ := k
  refine ⟨.prod u v,.prod hu hv,(au.add av).add ((positive _ |>.mul av).weaken
    (by omega)),?_⟩
  have r := (au.mul (positive (eval loopModel g v)))
  change High _ (op (eval loopModel g u) (eval loopModel g v) - (x+y))
  unfold op
  convert (bu.add bv).add r using 1
  abel

theorem Realizes.smul (h : Realizes g d x) (r : F) : Realizes g d (r • x) := by
  have : r = 0 ∨ r = 1 ∨ r = 1+1 := by revert r; decide
  rcases this with rfl | rfl | rfl
  · rw [zero_smul]; exact realizes_zero _ _
  · rw [one_smul]; exact h
  · rw [add_smul,one_smul]; exact h.add h

theorem realizes_sum {α : Type} (s : Finset α) (f : α → B)
    (h : ∀ i, Realizes g d (f i)) : Realizes g d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact realizes_zero _ _
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- The chosen leading forms are independent modulo higher degree. -/
def Layer (g : Index → B) (d n : ℕ) : Prop :=
  ∃ t : Fin n → B, (∀ i, Realizes g d (t i)) ∧
    ∀ c : Fin n → F, High (d+1) (∑ i, c i • t i) → c = 0

/-- The evaluation already distinguishes the indicated number of derived words. -/
def Many (g : Index → B) (d n : ℕ) : Prop :=
  ∃ (α : Type) (_ : Finite α), Nat.card α = 3^n ∧
    ∃ f : α → Word 7, (∀ i, Derived 7 (f i)) ∧
      (∀ i, High d (eval loopModel g (f i))) ∧
      Function.Injective (fun i => eval loopModel g (f i))

theorem many_empty (g : Index → B) (d : ℕ) : Many g d 0 :=
  ⟨Unit,inferInstance,by simp,fun _ => .one,fun _ => .one,fun _ => high_zero _,
    fun _ _ _ => Subsingleton.elim _ _⟩

theorem extend {m n e : ℕ} (lay : Layer g d n) (rest : Many g e m)
    (de : d < e) : Many g d (n+m) := by
  classical
  obtain ⟨t,ht,li⟩ := lay
  obtain ⟨α,ha,hc,f,hf,af,inj⟩ := rest
  have exists_word : ∀ c : Fin n → F, Realizes g d (∑ i, c i • t i) :=
    fun c => realizes_sum _ _ (fun i => (ht i).smul (c i))
  unfold Realizes at exists_word
  choose w hw aw bw using exists_word
  refine ⟨(Fin n → F) × α,inferInstance,?_,fun p => .prod (w p.1) (f p.2),
    fun p => .prod (hw _) (hf _),?_,?_⟩
  · rw [Nat.card_prod,hc,pow_add,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
  · intro p
    exact ((aw p.1).add ((af p.2).weaken de.le)).add
      (((aw p.1).mul (af p.2)).weaken (by omega))
  · have lead : ∀ (c : Fin n → F) (a : α), High (d+1)
        (op (eval loopModel g (w c)) (eval loopModel g (f a)) - ∑ i, c i • t i) := by
      intro c a
      unfold op
      convert ((bw c).add ((af a).weaken de)).add (((aw c).mul (af a)).weaken
        (show d+1 ≤ d+e by omega)) using 1
      abel
    rintro ⟨c,a⟩ ⟨b,u⟩ he
    change op (eval loopModel g (w c)) (eval loopModel g (f a)) =
      op (eval loopModel g (w b)) (eval loopModel g (f u)) at he
    have diff := (lead b u).sub (lead c a)
    rw [he,sub_sub_sub_cancel_left] at diff
    have eq : c = b := by
      apply sub_eq_zero.mp
      apply li
      rw [← Finset.sum_sub_distrib] at diff
      have hh : ∀ i, (c-b) i • t i = c i • t i - b i • t i := fun i => sub_smul (c i) (b i) (t i)
      simpa only [hh] using diff
    subst b
    have h := congrArg (solve (eval loopModel g (w c))) he
    rw [cancels,cancels] at h
    exact Prod.ext rfl (inj h)

theorem finish (h : Many g 3 1007) : ¬ prediction := by
  classical
  obtain ⟨α,ha,hc,f,hf,_,hi⟩ := h
  let emb : α ↪ derived 7 :=
    ⟨fun i => ⟨Quotient.mk _ (f i), f i, hf i, rfl⟩,by
      intro i j h
      apply hi
      have eq : Quotient.mk (laws 7) (f i) = Quotient.mk (laws 7) (f j) :=
        congrArg Subtype.val h
      exact Quotient.exact eq _ loopModel g⟩
  let _ := Fintype.ofFinite α
  have eq : Fintype.card (Fin 1007 → Fin 3) = Fintype.card α := by
    rw [← Nat.card_eq_fintype_card (α := α),hc,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin]
  exact disprove_of_embedding ((Fintype.equivOfCardEq eq).toEmbedding.trans emb)

theorem combine (l3 : Layer g 3 35) (l5 : Layer g 5 224) (l7 : Layer g 7 440)
    (l9 : Layer g 9 273) (l11 : Layer g 11 35) : ¬ prediction := by
  let h11 := extend l11 (many_empty g 12) (by decide)
  let h9 := extend l9 h11 (by decide)
  let h7 := extend l7 h9 (by decide)
  let h5 := extend l5 h7 (by decide)
  have h3 := extend l3 h5 (by decide)
  exact finish (g := g) h3

def Adj (t : W → F) : Prop :=
  ∀ (p : W) (a b : Letter) (q : W), t (p ++ a::b::q) = -t (p ++ b::a::q)

theorem sign_cons (a : Letter) (u v : W) :
    sgn (a::u) v = sgn [a] v * sgn u v := by
  change sgn ([a] ++ u) v = _
  simp only [sgn, odd_append,show oddW [a] = true by rfl]
  cases oddW u <;> cases oddW v <;> simp

theorem sign_symm (u v : W) : sgn u v = sgn v u := by
  simp [sgn,Bool.and_comm]

theorem Adj.move {t : W → F} (h : Adj t) (a : Letter) (v p q : W) :
    t (p ++ a::(v ++ q)) = sgn [a] v * t (p ++ v ++ a::q) := by
  induction v generalizing p with
  | nil => simp [sgn,oddW]
  | cons b v ih =>
    rw [List.cons_append,h,sign_symm,sign_cons,sign_symm v [a]]
    have e := ih (p ++ [b])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e ⊢
    rw [e,show sgn [b] [a] = -1 by rfl]; ring

theorem Adj.skew {t : W → F} (h : Adj t) : Skew t := by
  intro p u v q
  induction u generalizing p with
  | nil => simp [sgn,oddW]
  | cons a u ih =>
    have e := ih (p ++ [a])
    have m := h.move a v p (u ++ q)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e m ⊢
    rw [e,m,sign_cons a u v]; ring

def removeOne (a : Letter) (t : W → F) : W → F
  | [] => 0
  | b::w => (if a = b then t w else 0) - removeOne a (fun v => t (b::v)) w

theorem Adj.shift {t : W → F} (h : Adj t) (a : Letter) : Adj (fun v => t (a::v)) :=
  fun p b c q => h (a::p) b c q

theorem Adj.remove {t : W → F} (h : Adj t) (a : Letter) : Adj (removeOne a t) := by
  intro p b c q
  induction p generalizing t with
  | nil =>
    have neg : ∀ (u v : W → F), (∀ w, u w = -v w) →
        removeOne a u q = -removeOne a v q := by
      clear h
      induction q with
      | nil => simp [removeOne]
      | cons l q ih =>
        intro u v e
        rw [removeOne,removeOne,ih _ (fun w => v (l::w)) (fun w => e _),e]
        split <;> ring
    simp only [List.nil_append,removeOne]
    rw [neg (fun w => t (b::c::w)) (fun w => t (c::b::w)) (fun w => h [] b c w)]
    ring
  | cons l p ih =>
    simp only [List.cons_append,removeOne]
    rw [ih (h.shift l),h p b c q]
    split <;> ring

def delta : W → W → F
  | [] => fun w => if w = [] then 1 else 0
  | a::u => removeOne a (delta u)

theorem delta_adj (u : W) : Adj (delta u) := by
  induction u with
  | nil => intro p a b q; simp [delta]
  | cons a u ih => exact ih.remove a

def coord (u : W) : Test := ⟨delta u, (delta_adj u).skew⟩

theorem remove_bound {t : W → F} {n : ℕ} (h : ∀ v : W, n < v.length → t v = 0)
    (a : Letter) (u : W) (hu : n+1 < u.length) : removeOne a t u = 0 := by
  induction u generalizing n t with
  | nil => simp at hu
  | cons b u ih =>
    simp only [List.length_cons] at hu
    rw [removeOne,h u (by omega),ite_self,zero_sub,neg_eq_zero]
    cases n with
    | succ k => exact ih (n := k) (fun v hv => h (b::v) (by simp; omega)) (by omega)
    | zero =>
      have zero : ∀ (w : W) (f : W → F), (∀ v, f v = 0) → removeOne a f w = 0 := by
        intro w
        induction w with
        | nil => simp [removeOne]
        | cons c w hw =>
          intro f hf
          rw [removeOne,hf,ite_self,hw _ (fun _ => hf _),sub_zero]
      exact zero _ _ (fun v => h _ (by simp))

theorem delta_bound (u v : W) (h : u.length < v.length) : delta u v = 0 := by
  induction u generalizing v with
  | nil => simp [delta, List.ne_nil_of_length_pos h]
  | cons a u ih => exact remove_bound ih a v h

theorem High.coord_zero (h : High i x) (u : W) (hu : u.length < i) :
    x.val (coord u) = 0 := h _ (fun v hv => delta_bound u v (hu.trans_le hv))

/-- Expansion of nested brackets as weighted exterior monomials. -/
abbrev Terms := List (W × F)
def single (u : W) : B := if h : u = [] then 0 else mono u h
def poly (p : Terms) : B := (p.map fun e => e.2 • single e.1).sum

def times (p q : Terms) : Terms :=
  p.flatMap fun a => q.map fun b => (a.1 ++ b.1,a.2*b.2*twist a.1 b.1)

theorem single_mul (u v : W) (h : u ≠ []) (k : v ≠ []) :
    single u * single v = twist u v • single (u ++ v) := by
  simp [single,h,k]

theorem poly_append (p q : Terms) : poly (p ++ q) = poly p + poly q := by
  simp [poly]

theorem poly_cons (u : W) (r : F) (p : Terms) :
    poly ((u,r)::p) = r • single u + poly p := by simp [poly]

def Valid (p : Terms) : Prop := ∀ a ∈ p, a.1 ≠ []

theorem times_poly {p q : Terms} (hp : Valid p) (hq : Valid q) :
    poly (times p q) = poly p * poly q := by
  induction p with
  | nil => simp [poly,times]
  | cons a p ih =>
    obtain ⟨u,r⟩ := a
    have hu : u ≠ [] := hp _ (List.mem_cons_self ..)
    rw [poly_cons,add_prod]
    simp only [times,List.flatMap_cons,poly_append]
    rw [show poly (List.flatMap _ p) = poly p * poly q from
      ih (fun a h => hp a (List.mem_cons_of_mem _ h))]
    congr 1
    clear ih
    induction q with
    | nil => simp [poly]
    | cons b q iq =>
      obtain ⟨v,s⟩ := b
      have hv : v ≠ [] := hq _ (List.mem_cons_self ..)
      rw [List.map_cons,poly_cons,poly_cons,prod_add,iq (fun a h => hq a (List.mem_cons_of_mem _ h))]
      simp only [smul_prod,prod_smul,single_mul u v hu hv,smul_smul,mul_assoc,mul_left_comm]

theorem times_valid {p q : Terms} (hp : Valid p) : Valid (times p q) := by
  intro e he
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  simp [hp a ha]

def minusTerms (p : Terms) := p.map fun a => (a.1,-a.2)

def tr (p q r : Terms) : Terms :=
  times (times p q) r ++ minusTerms (times p (times q r))

theorem tr_poly {p q r : Terms} (hp : Valid p) (hq : Valid q) (hr : Valid r) :
    poly (tr p q r) = bracket (poly p) (poly q) (poly r) := by
  have neg : ∀ s, poly (minusTerms s) = -poly s := by
    intro s
    induction s with
    | nil => simp [poly,minusTerms]
    | cons a s ih =>
      obtain ⟨u,b⟩ := a
      change poly ((u,-b)::minusTerms s) = _
      rw [poly_cons,poly_cons,ih,neg_smul b (single u)]; abel
  unfold tr bracket
  rw [poly_append,neg,times_poly (times_valid hp) hr,times_poly hp hq,
    times_poly hp (times_valid hq),times_poly hq hr,sub_eq_add_neg]

theorem tr_valid {p q r : Terms} (hp : Valid p) : Valid (tr p q r) := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact times_valid (times_valid hp) _ h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact times_valid hp b hb

def expand (G : Index → Terms) (i : Index) : Path → Terms
  | [] => G i
  | (a,b)::p => tr (expand G i p) (G a) (G b)

theorem expand_ok {G : Index → Terms} (h : ∀ i, Valid (G i)) (i : Index) (p : Path) :
    Valid (expand G i p) ∧ poly (expand G i p) = tensor (fun j => poly (G j)) i p := by
  induction p with
  | nil => exact ⟨h i,rfl⟩
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    rw [expand,tensor,tr_poly ih.1 (h a) (h b),ih.2]
    exact ⟨tr_valid ih.1,rfl⟩

def coeff (u : W) (p : Terms) := (p.map fun e => e.2 * delta u e.1).sum

theorem coeff_ok (u : W) (p : Terms) (h : Valid p) :
    (poly p).val (coord u) = coeff u p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨v,r⟩ := a
    have hv : v ≠ [] := h _ (List.mem_cons_self ..)
    rw [poly_cons, single, dif_neg hv]
    change r * delta u v + (poly p).val (coord u) = r * delta u v + coeff u p
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

def special (i : Index) : Terms :=
  if i = 6 then [([(i,0)],1), ([(i,1)],1), ([(i,2)],1)]
  else [([(i,if i = 0 then 1 else 0)],1)]

def target : W := [(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(6,1),(6,2)]
def path9 : Path := [(6,1),(4,3),(6,5),(6,0)]

set_option maxHeartbeats 1000000 in
theorem remove_sub (a : Letter) (f g : W → F) (w : W) :
    removeOne a (fun u => f u - g u) w = removeOne a f w - removeOne a g w := by
  induction w generalizing f g with
  | nil => simp [removeOne]
  | cons b w ih =>
    simp only [removeOne]
    rw [ih (fun v => f (b::v)) (fun v => g (b::v))]
    split <;> ring

theorem remove_zero (a : Letter) (w : W) : removeOne a (fun _ => 0) w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [removeOne,ih]

theorem commute_remove (a b : Letter) (u v : W) (f : W → W → F) :
    removeOne a (fun x => removeOne b (f x) v) u =
      removeOne b (fun y => removeOne a (fun x => f x y) u) v := by
  induction u generalizing f with
  | nil => simp [removeOne,remove_zero]
  | cons c u ih =>
    simp only [removeOne]
    rw [ih (fun x y => f (c::x) y)]
    rw [remove_sub b (fun y => if a = c then f u y else 0)
      (fun y => removeOne a (fun x => f (c::x) y) u)]
    by_cases h : a = c <;> simp [h,remove_zero]

theorem delta_cons (u : W) (a : Letter) (v : W) :
    delta u (a::v) = removeOne a (fun w => delta w v) u := by
  induction u generalizing v with
  | nil => simp [delta,removeOne]
  | cons b u ih =>
    simp only [delta,removeOne,ih]
    rw [commute_remove b a v u (fun y x => delta x y)]
    simp only [eq_comm]

theorem delta_symm (u v : W) : delta u v = delta v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a v => simp [delta,removeOne]
  | cons a u ih =>
    rw [delta_cons,delta]
    exact congrArg (fun f => removeOne a f v) (funext ih)

def cut (i : Index) (f : W → F) : W → F
  | [] => 0
  | a::u => (if i = a.1 then f u else 0) - cut i (fun w => f (a::w)) u

theorem cut_eq (i : Index) (f : W → F) (u : W) :
    cut i f u = removeOne (i,0) f u + removeOne (i,1) f u + removeOne (i,2) f u := by
  induction u generalizing f with
  | nil => simp [cut,removeOne]
  | cons a u ih =>
    obtain ⟨j,b⟩ := a
    have cases3 : b = 0 ∨ b = 1 ∨ b = 2 := by revert b; decide
    simp only [cut,removeOne,ih,Prod.mk.injEq]
    by_cases h : i = j
    · rcases cases3 with rfl|rfl|rfl <;> simp [h,show (2:F) ≠ 0 by decide,
        show (2:F) ≠ 1 by decide,show (1:F) ≠ 2 by decide,show (0:F) ≠ 2 by decide] <;> ring
    · simp [h]; ring

theorem cut_add (i : Index) (f g : W → F) (u : W) :
    cut i (fun w => f w + g w) u = cut i f u + cut i g u := by
  induction u generalizing f g with
  | nil => simp [cut]
  | cons a u ih =>
    simp only [cut]
    rw [ih (fun w => f (a::w)) (fun w => g (a::w))]
    split <;> ring

def fast (i : Index) : Path → W → F
  | [] => fun u => cut i (delta []) u
  | (a,b)::p => fun u => wt u * cut a (cut b (fast i p)) u

theorem fast9 : fast 2 path9 target = 1 := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem test9 : coeff target (expand special 2 path9) = 1 := by decide +kernel

theorem tangible (G : Index → Terms) (h : ∀ i, Valid (G i))
    (i : Index) (p : Path) (u : W) (hu : u.length = deg p) :
    (eval loopModel (fun j => poly (G j)) (chain i p)).val (coord u) =
      coeff u (expand G i p) := by
  obtain ⟨hv,hp⟩ := expand_ok h i p
  rw [← coeff_ok _ _ hv,hp]
  apply sub_eq_zero.mp
  exact (chain_lead (fun j => poly (G j)) i p).2.coord_zero u (by omega)

theorem special_valid (i : Index) : Valid (special i) := by
  unfold special Valid
  split <;> simp

theorem triple_argument_nontrivial :
    Quotient.mk (laws 7) (chain 2 path9) ≠ Quotient.mk (laws 7) .one := by
  intro eq
  have h := tangible special special_valid 2 path9 target rfl
  have he : eval loopModel (fun j => poly (special j)) (chain 2 path9) = 0 :=
    Quotient.exact eq _ loopModel (fun j => poly (special j))
  rw [he,test9] at h
  exact zero_ne_one (α := F) h

def observe (u : W) : B →ₗ[F] F where
  toFun x := x.val (coord u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_layer {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (count : Fintype.card α = n) (vectors : α → B) (forms : α → (B →ₗ[F] F))
    (real : ∀ i, Realizes g d (vectors i))
    (vanish : ∀ j x, High (d+1) x → forms j x = 0)
    (dual : ∀ i j, forms j (vectors i) = if i = j then 1 else 0) :
    Layer g d n := by
  let e : Fin n ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin,count])
  refine ⟨fun i => vectors (e i),fun i => real _,?_⟩
  intro c h
  funext j
  have hz := vanish (e j) _ h
  rw [map_sum] at hz
  simpa [map_smul,dual,e.injective.eq_iff] using hz

theorem block_layer {β : Type} [Fintype β] [DecidableEq β] (m : β → ℕ)
    {n : ℕ} (count : (∑ b, m b) = n)
    (v : ∀ b, Fin (m b) → B) (u : ∀ b, Fin (m b) → W)
    (inverse : ∀ b, Fin (m b) → Fin (m b) → F)
    (real : ∀ b i, Realizes g d (v b i))
    (len : ∀ b j, (u b j).length = d)
    (off : ∀ b c, b ≠ c → ∀ i k, observe (u c k) (v b i) = 0)
    (diag : ∀ b i j, ∑ k, inverse b k j * observe (u b k) (v b i) =
      if i = j then 1 else 0) :
    Layer g d n := by
  classical
  let dual : (Σ b, Fin (m b)) → (B →ₗ[F] F) :=
    fun ⟨b,j⟩ => ∑ k, inverse b k j • observe (u b k)
  apply dual_layer (α := Σ b, Fin (m b)) (by simpa [Fintype.card_sigma] using count)
    (fun a => v a.1 a.2) dual (fun a => real _ _)
  · rintro ⟨b,j⟩ x hx
    simp only [dual,LinearMap.sum_apply,LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hz : observe (u b k) x = 0 := hx.coord_zero _ (by rw [len]; omega)
    rw [hz,smul_zero]
  · rintro ⟨b,i⟩ ⟨c,j⟩
    simp only [dual,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases h : b = c
    · subst c; simpa using diag b i j
    · have ne : (⟨b,i⟩ : Σ b, Fin (m b)) ≠ ⟨c,j⟩ :=
        fun he => h (congrArg Sigma.fst he)
      simp [off b c h,ne]

def profile (w : W) : Multiset Index := ↑(w.map Prod.fst)

@[simp] theorem profile_append (u v : W) : profile (u++v) = profile u + profile v := by
  simp [profile]

theorem remove_support {t : W → F} {s : Multiset Index}
    (ht : ∀ v : W, t v ≠ 0 → profile v = s) (a : Letter) (w : W)
    (h : removeOne a t w ≠ 0) : profile w = {a.1} + s := by
  suffices ∀ (v : W) (f : W → F), removeOne a f v ≠ 0 →
      ∃ u, f u ≠ 0 ∧ profile v = {a.1} + profile u by
    obtain ⟨u,k,e⟩ := this w t h
    rw [e,ht _ k]
  intro v
  induction v with
  | nil => simp [removeOne]
  | cons b v ih =>
    intro f hf
    rw [removeOne] at hf
    by_cases e : (if a = b then f v else 0) = 0
    · rw [e,zero_sub,neg_ne_zero] at hf
      obtain ⟨u,k,r⟩ := ih _ hf
      refine ⟨b::u,k,?_⟩
      change profile ([b] ++ v) = _ + profile ([b] ++ u)
      rw [profile_append,profile_append,r,add_left_comm]
    · split at e
      · subst b; exact ⟨v,e,by simp [profile]⟩
      · contradiction

theorem delta_support (u v : W) (h : delta u v ≠ 0) : profile v = profile u := by
  induction u generalizing v with
  | nil =>
    simp [delta] at h
    subst v; rfl
  | cons a u ih =>
    rw [delta] at h
    rw [remove_support ih a v h]
    simp [profile]

def Pure (p : Terms) (s : Multiset Index) := ∀ a ∈ p, profile a.1 = s

theorem Pure.mul {p q : Terms} {s t : Multiset Index} (hp : Pure p s) (hq : Pure q t) :
    Pure (times p q) (s+t) := by
  intro e he
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact (profile_append a.1 b.1).trans (congrArg₂ (· + ·) (hp _ ha) (hq _ hb))

theorem Pure.br {p q r : Terms} {s t u : Multiset Index} (hp : Pure p s)
    (hq : Pure q t) (hr : Pure r u) : Pure (tr p q r) (s+t+u) := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact ((hp.mul hq).mul hr) _ h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    rw [add_assoc]; exact (hp.mul (hq.mul hr)) b hb

def shape (i : Index) : Path → Multiset Index
  | [] => {i}
  | (a,b)::p => shape i p + {a} + {b}

theorem pure_expand {G : Index → Terms} (h : ∀ i, Pure (G i) {i}) (i : Index) (p : Path) :
    Pure (expand G i p) (shape i p) := by
  induction p with
  | nil => exact h i
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    exact ih.br (h a) (h b)

theorem off_block {G : Index → Terms} (h : ∀ i, Valid (G i)) (k : ∀ i, Pure (G i) {i})
    (i : Index) (p : Path) (u : W) (ne : shape i p ≠ profile u) :
    observe u (tensor (fun j => poly (G j)) i p) = 0 := by
  obtain ⟨hv,he⟩ := expand_ok h i p
  rw [← he]
  change (poly _).val (coord u) = 0
  rw [coeff_ok _ _ hv]
  unfold coeff
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have hd : delta u a.1 = 0 := by
    by_contra hh
    exact ne ((pure_expand k i p a ha).symm.trans (delta_support _ _ hh))
  rw [hd,mul_zero]

def uniform (i : Index) : Terms :=
  [([(i,0)],1), ([(i,1)],1), ([(i,2)],1)]

theorem uniform_valid (i : Index) : Valid (uniform i) := by simp [uniform,Valid]
theorem uniform_pure (i : Index) : Pure (uniform i) {i} := by
  intro a ha
  simp only [uniform,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> rfl

theorem remove_wt {t : W → F} {s : F}
    (ht : ∀ v : W, t v ≠ 0 → wt v = s) (a : Letter) (w : W)
    (h : removeOne a t w ≠ 0) : wt w = a.2 + s := by
  suffices ∀ (v : W) (f : W → F), removeOne a f v ≠ 0 →
      ∃ u, f u ≠ 0 ∧ wt v = a.2 + wt u by
    obtain ⟨u,k,e⟩ := this w t h
    rw [e,ht _ k]
  intro v
  induction v with
  | nil => simp [removeOne]
  | cons b v ih =>
    intro f hf
    rw [removeOne] at hf
    by_cases e : (if a = b then f v else 0) = 0
    · rw [e,zero_sub,neg_ne_zero] at hf
      obtain ⟨u,k,r⟩ := ih _ hf
      refine ⟨b::u,k,?_⟩
      change wt ([b] ++ v) = _ + wt ([b] ++ u)
      rw [wt_append,wt_append,r,add_left_comm]
    · split at e
      · subst b; exact ⟨v,e,by simp [wt]⟩
      · contradiction

theorem delta_wt (u v : W) (h : delta u v ≠ 0) : wt v = wt u := by
  induction u generalizing v with
  | nil =>
    simp [delta] at h
    subst v; rfl
  | cons a u ih =>
    rw [delta] at h
    rw [remove_wt ih a v h]
    simp [wt]

def letter (a : Letter) := mono [a] (by simp)
def generators (i : Index) := poly (uniform i)

theorem gen_eq (i : Index) :
    generators i = letter (i,0) + letter (i,1) + letter (i,2) := by
  simp [generators,uniform,poly,letter,single,add_assoc]

theorem mono_obs (v : W) (hv : v ≠ []) (ho : oddW v = true) (a b : Letter) (u : W) :
    observe u (bracket (mono v hv) (letter a) (letter b)) =
      wt u * delta u (a::b::v) := by
  change twist v [a] * (twist (v ++ [a]) [b] * delta u ((v ++ [a]) ++ [b])) -
    twist [a] [b] * (twist v ([a] ++ [b]) * delta u (v ++ ([a] ++ [b]))) = _
  have e := rotate (coord u) v [a,b]
  change delta u (v ++ [a,b]) = sgn v [a,b] * delta u (a::b::v) at e
  rw [show sgn v [a,b] = 1 by simp [sgn,oddW],one_mul] at e
  simp only [List.append_assoc,List.cons_append,List.nil_append,e]
  have oa : oddW [a] = true := rfl
  have ob : oddW [b] = true := rfl
  have oab : oddW [a,b] = false := by simp [oddW]
  simp only [twist,odd_append,ho,oa,ob,oab]
  by_cases h : delta u (a::b::v) = 0
  · simp [h]
  rw [← delta_wt _ _ h]
  have h3 : (3:F) = 0 := by decide
  simp [wt]; linear_combination -a.2 * delta u (a::b::v) * h3

theorem cut_delta (i : Index) (v u : W) :
    cut i (fun w => delta w v) u = delta u ((i,0)::v) + delta u ((i,1)::v) +
      delta u ((i,2)::v) := by rw [cut_eq,delta_cons,delta_cons,delta_cons]

theorem cut_smul (i : Index) (c : F) (f : W → F) (u : W) :
    cut i (fun w => c * f w) u = c * cut i f u := by
  induction u generalizing f with
  | nil => simp [cut]
  | cons a u ih =>
    simp only [cut]
    rw [ih (fun w => f (a::w))]
    split <;> ring

theorem cut_zero (i : Index) (w : W) : cut i (fun _ => 0) w = 0 := by
  rw [cut_eq,remove_zero,remove_zero,remove_zero]; simp

theorem br_add_left (x y z t : B) : bracket (x+y) z t = bracket x z t + bracket y z t := by
  simp only [bracket,add_prod]; abel
theorem br_add_middle (x y z t : B) : bracket x (y+z) t = bracket x y t + bracket x z t := by
  simp only [bracket,prod_add,add_prod]; abel
theorem br_add_right (x y z t : B) : bracket x y (z+t) = bracket x y z + bracket x y t := by
  simp only [bracket,prod_add]; abel
theorem br_smul (c : F) (x y z : B) : bracket (c • x) y z = c • bracket x y z := by
  simp only [bracket,smul_prod,smul_sub]

theorem cut_mono (v : W) (hv : v ≠ []) (ho : oddW v = true) (a b : Index) (u : W) :
    observe u (bracket (mono v hv) (generators a) (generators b)) =
    wt u * cut a (cut b (fun w => delta w v)) u := by
  rw [funext (cut_delta b v)]
  simp only [gen_eq,br_add_middle,br_add_right,map_add,mono_obs v hv ho,cut_add,cut_delta]
  ring

theorem cut_poly (p : Terms) (h : ∀ e ∈ p, oddW e.1 = true) (a b : Index) (u : W) :
    observe u (bracket (poly p) (generators a) (generators b)) =
    wt u * cut a (cut b (fun w => observe w (poly p))) u := by
  induction p with
  | nil =>
    simp only [show poly [] = 0 by rfl,bracket,zero_prod,sub_zero,map_zero]
    rw [funext (cut_zero b),cut_zero,mul_zero]
  | cons e p ih =>
    obtain ⟨v,r⟩ := e
    have ho : oddW v = true := h _ (List.mem_cons_self ..)
    have hv : v ≠ [] := by intro he; subst v; contradiction
    have hm : ∀ w, observe w (mono v hv) = delta w v := fun _ => rfl
    rw [poly_cons, single, dif_neg hv,br_add_left,br_smul,map_add,map_smul,
      cut_mono v hv ho,ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    simp only [map_add,map_smul,smul_eq_mul,hm]
    rw [funext (cut_add b (fun w => r * delta w v) (fun w => observe w (poly p))),
      funext (cut_smul b r (fun w => delta w v)),cut_add,cut_smul]; ring

theorem shape_card (i : Index) (p : Path) : (shape i p).card = deg p := by
  induction p with
  | nil => simp [shape,deg]
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    simp [shape,ih,deg]; omega

theorem obs_fast (i : Index) (p : Path) (u : W) :
    observe u (tensor generators i p) = fast i p u := by
  induction p generalizing u with
  | nil =>
    rw [tensor,gen_eq,fast,map_add,map_add]
    have nil : delta [] = fun w => delta w [] := funext fun w => delta_symm [] w
    rw [nil]; exact (cut_delta i [] u).symm
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    have h : ∀ e ∈ expand uniform i p, oddW e.1 = true := by
      intro e he
      have hc := congrArg Multiset.card (pure_expand uniform_pure i p e he)
      rw [shape_card] at hc
      simp [profile,deg] at hc
      simp only [oddW,hc]; simp [Nat.add_mod]
    have eq : poly (expand uniform i p) = tensor generators i p :=
      (expand_ok uniform_valid i p).2
    rw [tensor,← eq,cut_poly _ h,fast,eq,funext ih]

def relabel (r : Index → Index) (u : W) : W := u.map fun a => (r a.1,a.2)
def reroute (r : Index → Index) (p : Path) : Path := p.map fun a => (r a.1,r a.2)

theorem cut_rename {r : Index → Index} (hr : Function.Injective r)
    (i : Index) (u : W) (f g : W → F) (h : ∀ w, f (relabel r w) = g w) :
    cut (r i) f (relabel r u) = cut i g u := by
  induction u generalizing f g with
  | nil => rfl
  | cons a u ih =>
    change cut (r i) f ((r a.1,a.2)::relabel r u) = _
    rw [cut,cut,ih _ (fun w => g (a::w)) (fun w => h (a::w)),h]
    simp [hr.eq_iff]

theorem fast_rename {r : Index → Index} (hr : Function.Injective r)
    (i : Index) (p : Path) (u : W) :
    fast (r i) (reroute r p) (relabel r u) = fast i p u := by
  induction p generalizing u with
  | nil =>
    exact cut_rename hr i u (delta []) (delta []) (by intro w; simp [delta,relabel])
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    have hw : wt (relabel r u) = wt u := by simp [wt,relabel,Function.comp_def]
    change fast _ ((r a,r b)::reroute r p) _ = _
    simp only [fast]; rw [hw,cut_rename hr _ _ _ (cut b (fast i p))
      (fun w => cut_rename hr b w _ _ ih)]

def score (s : Multiset Index) : ℕ := (s.map (fun i => 4^i.val)).sum
def key (i : Index) : Path → ℕ
  | [] => 4^i.val
  | (a,b)::p => key i p + 4^a.val + 4^b.val
def addr (u : W) := (u.map fun a => 4^a.1.val : List ℕ).sum

theorem score_shape (i : Index) (p : Path) : score (shape i p) = key i p := by
  induction p with
  | nil => simp [shape,score,key]
  | cons ab p ih =>
    obtain ⟨a,b⟩ := ab
    simp [shape,score,key] at ih ⊢
    rw [ih]

theorem score_profile (u : W) : score (profile u) = addr u := by
  simp [score,profile,addr,Function.comp_def]

structure Block (d : ℕ) where
  size : ℕ
  code : ℕ
  word : Fin size → Index × Path
  test : Fin size → W
  inv : Fin size → Fin size → F
  source : ∀ i, let w := word i
                w.2 ≠ [] ∧ deg w.2 = d ∧ key w.1 w.2 = code
  dest : ∀ j, (test j).length = d ∧ addr (test j) = code
  dual : ∀ i j, ∑ k, inv k j * fast (word i).1 (word i).2 (test k) =
    if i = j then 1 else 0

theorem assemble (bs : List (Block d)) {n : ℕ}
    (count : (bs.map Block.size).sum = n)
    (distinct : (bs.map Block.code).Nodup) :
    Layer generators d n := by
  let m := fun b => (bs.get b).size
  let v : ∀ b, Fin (m b) → B := fun b i =>
    tensor generators ((bs.get b).word i).1 ((bs.get b).word i).2
  have cnt : (∑ b, m b) = n := by
    rw [← List.sum_ofFn]
    have e : List.ofFn m = bs.map Block.size := by
      simpa [m,Function.comp_def] using (List.map_ofFn (f := bs.get) (g := Block.size)).symm
    rw [e,count]
  apply block_layer m cnt v (fun b => (bs.get b).test) (fun b => (bs.get b).inv)
  · intro b i
    obtain ⟨h,k,_⟩ := (bs.get b).source i
    rw [← k]
    exact ⟨_,chain_derived _ _ h,chain_lead generators _ _⟩
  · exact fun b j => ((bs.get b).dest j).1
  · intro b c ne i j
    apply off_block uniform_valid uniform_pure
    intro eq
    have he := congrArg score eq
    rw [score_shape,score_profile,((bs.get b).source i).2.2,((bs.get c).dest j).2] at he
    have inj := List.nodup_iff_injective_get.mp distinct
    have hbc := @inj ⟨b.val,by simp⟩ ⟨c.val,by simp⟩ (by simpa using he)
    exact ne (Fin.ext (congrArg (fun x : Fin (bs.map Block.code).length => x.val) hbc))
  · intro b i j
    simp only [v,obs_fast]
    exact (bs.get b).dual i j

structure Pattern (d : ℕ) where
  size : ℕ
  word : Fin size → Index × Path
  test : Fin size → W
  inv : Fin size → Fin size → F
  dual : ∀ i j, ∑ k, inv k j * fast (word i).1 (word i).2 (test k) =
    if i = j then 1 else 0

def build (P : Pattern d) (r : Index → Index) (code : ℕ)
    (hr : ∀ i j, r i = r j → i = j)
    (hs : ∀ i, let w := P.word i;
                w.2 ≠ [] ∧ deg w.2 = d ∧ key (r w.1) (reroute r w.2) = code)
    (ht : ∀ j, (P.test j).length = d ∧ addr (relabel r (P.test j)) = code) : Block d where
  size := P.size
  code := code
  word := fun i => (r (P.word i).1, reroute r (P.word i).2)
  test := fun j => relabel r (P.test j)
  inv := P.inv
  source := by
    intro i
    simpa [reroute,deg] using hs i
  dest := by
    intro j
    simpa [relabel] using ht j
  dual := by
    intro i j
    simp only [fast_rename (show Function.Injective r from fun _ _ => hr _ _)]
    exact P.dual i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p300 : Pattern 3 where
  size := 1
  word := ![(0,[(1,2)])]
  test := ![[(0,1),(1,2),(2,1)]]
  inv := ![![1]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def blocks3 : List (Block 3) := [
  build p300 ![0,1,2,3,4,5,6] 21 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,1,3,2,4,5,6] 69 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,2,3,1,4,5,6] 81 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,2,3,0,4,5,6] 84 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,1,4,2,3,5,6] 261 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,2,4,1,3,5,6] 273 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,2,4,0,3,5,6] 276 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,3,4,1,2,5,6] 321 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,3,4,0,2,5,6] 324 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![2,3,4,0,1,5,6] 336 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,1,5,2,3,4,6] 1029 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,2,5,1,3,4,6] 1041 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,2,5,0,3,4,6] 1044 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,3,5,1,2,4,6] 1089 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,3,5,0,2,4,6] 1092 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![2,3,5,0,1,4,6] 1104 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,4,5,1,2,3,6] 1281 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,4,5,0,2,3,6] 1284 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![2,4,5,0,1,3,6] 1296 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![3,4,5,0,1,2,6] 1344 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,1,6,2,3,4,5] 4101 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,2,6,1,3,4,5] 4113 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,2,6,0,3,4,5] 4116 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,3,6,1,2,4,5] 4161 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,3,6,0,2,4,5] 4164 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![2,3,6,0,1,4,5] 4176 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,4,6,1,2,3,5] 4353 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,4,6,0,2,3,5] 4356 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![2,4,6,0,1,3,5] 4368 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![3,4,6,0,1,2,5] 4416 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![0,5,6,1,2,3,4] 5121 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![1,5,6,0,2,3,4] 5124 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![2,5,6,0,1,3,4] 5136 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![3,5,6,0,1,2,4] 5184 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p300 ![4,5,6,0,1,2,3] 5376 (by decide +kernel) (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem layer3 : Layer generators 3 35 :=
  assemble blocks3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p310 : Pattern 5 where
  size := 1
  word := ![(0,[(3,1),(3,2)])]
  test := ![[(0,2),(1,1),(2,1),(3,1),(3,2)]]
  inv := ![![2]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p320 : Pattern 7 where
  size := 1
  word := ![(4,[(4,3),(3,0),(2,1)])]
  test := ![[(0,0),(1,0),(2,2),(3,1),(3,2),(4,0),(4,2)]]
  inv := ![![2]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p330 : Pattern 9 where
  size := 1
  word := ![(0,[(5,4),(4,1),(2,3),(3,5)])]
  test := ![[(0,2),(1,0),(2,0),(3,0),(3,2),(4,1),(4,2),(5,1),(5,2)]]
  inv := ![![2]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p340 : Pattern 11 where
  size := 1
  word := ![(3,[(5,6),(3,4),(6,0),(2,1),(4,5)])]
  test := ![[(0,2),(1,2),(2,0),(3,0),(3,1),(4,1),(4,2),(5,0),(5,1),(6,0),(6,1)]]
  inv := ![![1]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p500 : Pattern 5 where
  size := 4
  word := ![(4,[(0,3),(2,1)]),(0,[(2,4),(3,1)]),(2,[(1,3),(0,4)]),(1,[(4,0),(3,2)])]
  test := ![[(0,1),(1,0),(2,0),(3,0),(4,1)],[(0,1),(1,0),(2,0),(3,2),(4,2)],[(0,2),(1,0),(2,1),(3,0),(4,2)],[(0,2),(1,1),(2,0),(3,0),(4,2)]]
  inv := ![![1,2,2,2],![0,2,2,2],![1,0,2,2],![2,2,0,1]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p510 : Pattern 7 where
  size := 5
  word := ![(5,[(1,3),(0,5),(2,4)]),(5,[(5,3),(2,0),(4,1)]),(5,[(2,0),(5,3),(1,4)]),(5,[(0,3),(5,2),(4,1)]),(3,[(1,5),(4,5),(0,2)])]
  test := ![[(0,1),(1,0),(2,1),(3,0),(4,2),(5,1),(5,2)],[(0,0),(1,2),(2,1),(3,0),(4,0),(5,0),(5,2)],[(0,1),(1,0),(2,2),(3,1),(4,1),(5,1),(5,2)],[(0,2),(1,2),(2,1),(3,1),(4,2),(5,0),(5,2)],[(0,2),(1,2),(2,2),(3,1),(4,1),(5,1),(5,2)]]
  inv := ![![0,2,2,0,0],![1,1,1,0,2],![2,0,0,2,2],![1,2,0,0,1],![2,0,1,2,0]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p520 : Pattern 9 where
  size := 6
  word := ![(6,[(5,1),(0,5),(6,3),(4,2)]),(0,[(6,3),(2,1),(5,4),(6,5)]),(6,[(6,3),(5,1),(4,0),(5,2)]),(0,[(1,2),(5,4),(3,6),(5,6)]),(5,[(4,6),(6,0),(5,3),(2,1)]),(5,[(3,0),(5,1),(4,6),(6,2)])]
  test := ![[(0,0),(1,2),(2,0),(3,0),(4,2),(5,0),(5,1),(6,1),(6,2)],[(0,0),(1,2),(2,1),(3,1),(4,2),(5,1),(5,2),(6,0),(6,1)],[(0,1),(1,2),(2,1),(3,1),(4,2),(5,1),(5,2),(6,0),(6,1)],[(0,1),(1,1),(2,0),(3,2),(4,0),(5,0),(5,1),(6,1),(6,2)],[(0,1),(1,0),(2,2),(3,2),(4,2),(5,1),(5,2),(6,0),(6,1)],[(0,2),(1,1),(2,2),(3,0),(4,0),(5,0),(5,1),(6,0),(6,1)]]
  inv := ![![1,0,2,0,2,1],![1,2,0,0,0,2],![2,2,2,0,1,1],![1,2,1,1,0,1],![2,2,2,1,0,1],![1,1,2,2,2,1]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p700 : Pattern 7 where
  size := 20
  word := ![(5,[(1,3),(6,4),(0,2)]),(3,[(4,2),(1,6),(5,0)]),(6,[(5,0),(1,2),(3,4)]),(6,[(1,5),(0,2),(4,3)]),(2,[(5,3),(0,4),(1,6)]),(5,[(4,1),(3,6),(0,2)]),(6,[(3,0),(4,1),(5,2)]),(4,[(6,5),(1,0),(3,2)]),(5,[(4,1),(0,6),(2,3)]),(3,[(0,4),(5,1),(6,2)]),(4,[(6,5),(2,3),(0,1)]),(0,[(1,4),(2,6),(5,3)]),(1,[(3,0),(4,5),(2,6)]),(4,[(5,2),(3,0),(6,1)]),(0,[(3,6),(2,4),(1,5)]),(5,[(2,0),(6,4),(1,3)]),(3,[(5,6),(2,1),(0,4)]),(1,[(3,2),(5,4),(0,6)]),(4,[(5,6),(2,0),(1,3)]),(2,[(1,6),(0,4),(5,3)])]
  test := ![[(0,1),(1,2),(2,0),(3,0),(4,1),(5,2),(6,2)],[(0,1),(1,1),(2,1),(3,0),(4,2),(5,2),(6,0)],[(0,2),(1,2),(2,1),(3,2),(4,2),(5,0),(6,2)],[(0,2),(1,2),(2,1),(3,0),(4,1),(5,0),(6,1)],[(0,2),(1,2),(2,0),(3,0),(4,1),(5,1),(6,2)],[(0,1),(1,1),(2,2),(3,1),(4,2),(5,2),(6,1)],[(0,1),(1,0),(2,2),(3,1),(4,1),(5,2),(6,0)],[(0,1),(1,0),(2,1),(3,1),(4,1),(5,2),(6,2)],[(0,2),(1,1),(2,1),(3,0),(4,1),(5,0),(6,0)],[(0,1),(1,0),(2,0),(3,0),(4,2),(5,0),(6,1)],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,1),(6,1)],[(0,2),(1,2),(2,2),(3,1),(4,1),(5,0),(6,2)],[(0,1),(1,0),(2,2),(3,1),(4,0),(5,1),(6,0)],[(0,0),(1,1),(2,2),(3,2),(4,2),(5,1),(6,0)],[(0,1),(1,2),(2,1),(3,2),(4,2),(5,0),(6,0)],[(0,1),(1,1),(2,0),(3,1),(4,2),(5,1),(6,2)],[(0,0),(1,2),(2,1),(3,0),(4,1),(5,0),(6,1)],[(0,2),(1,1),(2,0),(3,0),(4,0),(5,1),(6,1)],[(0,0),(1,1),(2,1),(3,2),(4,2),(5,0),(6,2)],[(0,0),(1,0),(2,0),(3,1),(4,2),(5,1),(6,0)]]
  inv := ![![1,1,1,0,1,2,2,0,1,2,2,1,0,1,0,2,1,2,1,2],![0,1,2,1,0,0,2,2,0,2,0,0,0,1,1,1,1,2,2,2],![0,0,0,1,1,1,0,0,0,1,1,1,1,0,2,2,2,0,1,2],![1,0,2,0,1,2,0,0,0,2,1,2,1,0,0,0,1,0,2,0],![1,1,2,1,0,0,1,0,0,2,2,0,2,0,1,0,1,0,0,1],![1,1,1,0,1,2,2,1,1,2,0,1,2,2,2,0,1,2,2,0],![0,2,1,2,2,2,0,2,2,2,1,0,1,2,1,1,2,1,0,1],![2,0,2,2,1,0,2,2,2,0,1,2,0,0,0,1,2,1,2,1],![0,1,0,0,1,0,2,0,0,2,0,0,1,0,2,0,2,0,0,1],![2,1,0,0,0,2,0,2,0,2,1,0,0,1,1,1,1,1,1,1],![2,0,1,1,1,1,1,1,1,0,0,0,1,2,0,1,1,1,1,1],![0,0,2,2,1,1,1,0,1,1,0,2,1,1,2,0,2,2,2,0],![2,1,0,1,2,2,0,1,2,1,2,1,2,2,1,0,2,2,0,1],![2,0,2,2,0,1,0,1,0,1,0,1,2,2,1,1,1,1,0,1],![2,2,0,0,0,2,1,0,1,2,0,2,0,1,2,2,1,2,2,2],![0,2,2,0,0,1,2,1,1,2,0,2,2,0,1,0,0,2,2,2],![0,0,0,0,0,0,1,2,0,0,1,0,0,1,2,2,2,0,1,2],![0,1,1,2,0,2,1,1,1,1,0,0,1,0,1,0,2,2,1,1],![1,0,2,1,1,1,1,0,1,0,2,1,2,0,0,1,2,2,1,2],![0,0,1,0,2,0,0,2,1,0,0,1,1,0,1,1,0,1,1,2]]
  dual := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def p601 : Pattern 9 where
  size := 1
  word := ![(1,[(5,6),(0,6),(3,4),(6,2)])]
  test := ![[(0,2),(1,2),(2,0),(3,0),(4,2),(5,2),(6,0),(6,1),(6,2)]]
  inv := ![![2]]
  dual := by decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def blocks5 : List (Block 5) := [
  build p310 ![1,2,3,0,4,5,6] 86 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,3,1,4,5,6] 89 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,3,2,4,5,6] 101 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,2,3,4,5,6] 149 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,4,0,3,5,6] 278 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,4,1,3,5,6] 281 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,4,2,3,5,6] 293 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,4,0,2,5,6] 326 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,4,1,2,5,6] 329 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,4,0,1,5,6] 338 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,2,3,4,5,6] 341 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,4,1,0,5,6] 344 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,4,2,1,5,6] 353 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,4,2,0,5,6] 356 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,4,3,2,5,6] 389 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,4,3,1,5,6] 401 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,4,3,0,5,6] 404 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,2,4,3,5,6] 533 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,3,4,2,5,6] 581 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,3,4,1,5,6] 593 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,3,4,0,5,6] 596 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,5,0,3,4,6] 1046 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,5,1,3,4,6] 1049 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,5,2,3,4,6] 1061 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,5,0,2,4,6] 1094 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,5,1,2,4,6] 1097 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,5,0,1,4,6] 1106 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,2,3,5,4,6] 1109 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,5,1,0,4,6] 1112 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,5,2,1,4,6] 1121 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,5,2,0,4,6] 1124 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,5,3,2,4,6] 1157 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,5,3,1,4,6] 1169 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,5,3,0,4,6] 1172 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,5,0,2,3,6] 1286 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,5,1,2,3,6] 1289 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,5,0,1,3,6] 1298 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,2,4,5,3,6] 1301 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,5,1,0,3,6] 1304 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,5,2,1,3,6] 1313 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,5,2,0,3,6] 1316 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,5,0,1,2,6] 1346 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,3,4,5,2,6] 1349 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,5,1,0,2,6] 1352 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,2,3,4,5,1,6] 1361 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![1,2,3,4,5,0,6] 1364 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,5,2,0,1,6] 1376 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,5,3,1,2,6] 1409 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,5,3,0,2,6] 1412 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,5,3,0,1,6] 1424 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,5,4,2,3,6] 1541 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,5,4,1,3,6] 1553 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,5,4,0,3,6] 1556 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,5,4,1,2,6] 1601 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,5,4,0,2,6] 1604 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,5,4,0,1,6] 1616 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,2,5,3,4,6] 2069 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,3,5,2,4,6] 2117 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,3,5,1,4,6] 2129 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,3,5,0,4,6] 2132 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,4,5,2,3,6] 2309 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,4,5,1,3,6] 2321 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,4,5,0,3,6] 2324 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,4,5,1,2,6] 2369 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,4,5,0,2,6] 2372 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,4,5,0,1,6] 2384 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,6,0,3,4,5] 4118 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,6,1,3,4,5] 4121 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,6,2,3,4,5] 4133 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,6,0,2,4,5] 4166 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,6,1,2,4,5] 4169 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,6,0,1,4,5] 4178 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,2,3,6,4,5] 4181 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,6,1,0,4,5] 4184 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,6,2,1,4,5] 4193 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,6,2,0,4,5] 4196 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,6,3,2,4,5] 4229 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,6,3,1,4,5] 4241 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,6,3,0,4,5] 4244 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,6,0,2,3,5] 4358 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,6,1,2,3,5] 4361 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,6,0,1,3,5] 4370 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,2,4,6,3,5] 4373 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,6,1,0,3,5] 4376 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,6,2,1,3,5] 4385 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,6,2,0,3,5] 4388 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,6,0,1,2,5] 4418 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,3,4,6,2,5] 4421 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,6,1,0,2,5] 4424 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,2,3,4,6,1,5] 4433 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![1,2,3,4,6,0,5] 4436 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,6,2,0,1,5] 4448 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,6,3,1,2,5] 4481 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,6,3,0,2,5] 4484 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,6,3,0,1,5] 4496 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,6,4,2,3,5] 4613 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,6,4,1,3,5] 4625 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,6,4,0,3,5] 4628 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,6,4,1,2,5] 4673 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,6,4,0,2,5] 4676 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,6,4,0,1,5] 4688 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,5,6,0,2,3,4] 5126 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,5,6,1,2,3,4] 5129 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,5,6,0,1,3,4] 5138 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,2,5,6,3,4] 5141 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,5,6,1,0,3,4] 5144 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,5,6,2,1,3,4] 5153 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,5,6,2,0,3,4] 5156 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,5,6,0,1,2,4] 5186 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,3,5,6,2,4] 5189 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,5,6,1,0,2,4] 5192 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,2,3,5,6,1,4] 5201 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![1,2,3,5,6,0,4] 5204 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,5,6,2,0,1,4] 5216 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,5,6,3,1,2,4] 5249 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,5,6,3,0,2,4] 5252 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,5,6,3,0,1,4] 5264 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![4,5,6,0,1,2,3] 5378 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,1,4,5,6,2,3] 5381 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![4,5,6,1,0,2,3] 5384 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,2,4,5,6,1,3] 5393 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![1,2,4,5,6,0,3] 5396 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![4,5,6,2,0,1,3] 5408 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![0,3,4,5,6,1,2] 5441 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![1,3,4,5,6,0,2] 5444 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p500 ![2,3,4,5,6,0,1] 5456 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![4,5,6,3,0,1,2] 5504 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,5,6,4,1,2,3] 5633 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,5,6,4,0,2,3] 5636 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,5,6,4,0,1,3] 5648 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,5,6,4,0,1,2] 5696 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,6,5,2,3,4] 6149 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,6,5,1,3,4] 6161 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,6,5,0,3,4] 6164 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,6,5,1,2,4] 6209 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,6,5,0,2,4] 6212 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,6,5,0,1,4] 6224 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,6,5,1,2,3] 6401 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,6,5,0,2,3] 6404 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,6,5,0,1,3] 6416 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,6,5,0,1,2] 6464 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,2,6,3,4,5] 8213 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,3,6,2,4,5] 8261 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,3,6,1,4,5] 8273 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,3,6,0,4,5] 8276 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,4,6,2,3,5] 8453 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,4,6,1,3,5] 8465 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,4,6,0,3,5] 8468 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,4,6,1,2,5] 8513 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,4,6,0,2,5] 8516 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,4,6,0,1,5] 8528 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,1,5,6,2,3,4] 9221 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,2,5,6,1,3,4] 9233 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,2,5,6,0,3,4] 9236 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,3,5,6,1,2,4] 9281 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,3,5,6,0,2,4] 9284 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,3,5,6,0,1,4] 9296 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![0,4,5,6,1,2,3] 9473 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![1,4,5,6,0,2,3] 9476 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![2,4,5,6,0,1,3] 9488 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p310 ![3,4,5,6,0,1,2] 9536 (by decide +kernel) (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem layer5 : Layer generators 5 224 :=
  assemble blocks5 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def blocks7 : List (Block 7) := [
  build p320 ![2,3,4,0,1,5,6] 346 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,4,0,2,5,6] 358 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,4,1,2,5,6] 361 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,4,0,3,5,6] 406 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,4,1,3,5,6] 409 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,4,2,3,5,6] 421 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,3,0,4,5,6] 598 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,3,1,4,5,6] 601 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,3,2,4,5,6] 613 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,2,3,4,5,6] 661 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,5,0,1,4,6] 1114 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,5,0,2,4,6] 1126 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,5,1,2,4,6] 1129 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,5,0,3,4,6] 1174 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,5,1,3,4,6] 1177 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,5,2,3,4,6] 1189 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,5,0,1,3,6] 1306 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,5,0,2,3,6] 1318 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,5,1,2,3,6] 1321 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,5,0,1,2,6] 1354 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,3,4,5,0,6] 1366 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,3,4,5,1,6] 1369 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,5,0,2,1,6] 1378 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,3,4,5,2,6] 1381 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,5,1,2,0,6] 1384 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,5,0,3,2,6] 1414 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,5,1,3,2,6] 1417 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,5,0,3,1,6] 1426 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,4,5,3,6] 1429 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,5,1,3,0,6] 1432 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,5,2,3,1,6] 1441 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,5,2,3,0,6] 1444 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,5,0,4,3,6] 1558 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,5,1,4,3,6] 1561 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,5,2,4,3,6] 1573 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,5,0,4,2,6] 1606 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,5,1,4,2,6] 1609 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,5,0,4,1,6] 1618 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,3,5,4,6] 1621 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,5,1,4,0,6] 1624 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,5,2,4,1,6] 1633 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,5,2,4,0,6] 1636 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,5,3,4,2,6] 1669 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,5,3,4,1,6] 1681 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,5,3,4,0,6] 1684 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,3,0,5,4,6] 2134 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,3,1,5,4,6] 2137 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,3,2,5,4,6] 2149 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,2,3,5,4,6] 2197 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,4,0,5,3,6] 2326 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,4,1,5,3,6] 2329 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,4,2,5,3,6] 2341 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,4,0,5,2,6] 2374 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,4,1,5,2,6] 2377 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,4,0,5,1,6] 2386 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,3,4,5,6] 2389 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,4,1,5,0,6] 2392 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,4,2,5,1,6] 2401 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,4,2,5,0,6] 2404 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,4,3,5,2,6] 2437 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,4,3,5,1,6] 2449 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,4,3,5,0,6] 2452 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,2,4,5,3,6] 2581 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,3,4,5,2,6] 2629 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,3,4,5,1,6] 2641 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,3,4,5,0,6] 2644 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,6,0,1,4,5] 4186 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,6,0,2,4,5] 4198 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,6,1,2,4,5] 4201 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,6,0,3,4,5] 4246 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,6,1,3,4,5] 4249 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,6,2,3,4,5] 4261 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,6,0,1,3,5] 4378 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,6,0,2,3,5] 4390 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,6,1,2,3,5] 4393 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,6,0,1,2,5] 4426 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,3,4,6,0,5] 4438 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,3,4,6,1,5] 4441 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,6,0,2,1,5] 4450 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,3,4,6,2,5] 4453 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,6,1,2,0,5] 4456 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,6,0,3,2,5] 4486 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,6,1,3,2,5] 4489 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,6,0,3,1,5] 4498 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,4,6,3,5] 4501 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,6,1,3,0,5] 4504 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,6,2,3,1,5] 4513 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,6,2,3,0,5] 4516 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,6,0,4,3,5] 4630 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,6,1,4,3,5] 4633 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,6,2,4,3,5] 4645 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,6,0,4,2,5] 4678 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,6,1,4,2,5] 4681 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,6,0,4,1,5] 4690 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,3,6,4,5] 4693 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,6,1,4,0,5] 4696 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,6,2,4,1,5] 4705 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,6,2,4,0,5] 4708 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,6,3,4,2,5] 4741 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,6,3,4,1,5] 4753 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,6,3,4,0,5] 4756 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,5,6,0,1,3,4] 5146 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,5,6,0,2,3,4] 5158 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,5,6,1,2,3,4] 5161 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,5,6,0,1,2,4] 5194 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,3,5,6,0,4] 5206 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,3,5,6,1,4] 5209 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,5,6,0,2,1,4] 5218 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,3,5,6,2,4] 5221 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,5,6,1,2,0,4] 5224 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,5,6,0,3,2,4] 5254 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,5,6,1,3,2,4] 5257 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,5,6,0,3,1,4] 5266 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,5,6,3,4] 5269 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,5,6,1,3,0,4] 5272 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,5,6,2,3,1,4] 5281 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,5,6,2,3,0,4] 5284 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![4,5,6,0,1,2,3] 5386 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,4,5,6,0,3] 5398 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,4,5,6,1,3] 5401 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![4,5,6,0,2,1,3] 5410 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,4,5,6,2,3] 5413 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![4,5,6,1,2,0,3] 5416 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,3,4,5,6,0,2] 5446 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,3,4,5,6,1,2] 5449 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![2,3,4,5,6,0,1] 5458 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p700 ![0,1,2,3,4,5,6] 5461 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![2,3,4,5,6,1,0] 5464 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,3,4,5,6,2,1] 5473 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,3,4,5,6,2,0] 5476 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![4,5,6,0,3,1,2] 5506 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,4,5,6,3,2] 5509 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![4,5,6,1,3,0,2] 5512 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,4,5,6,3,1] 5521 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,4,5,6,3,0] 5524 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![4,5,6,2,3,0,1] 5536 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,5,6,0,4,2,3] 5638 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,5,6,1,4,2,3] 5641 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,5,6,0,4,1,3] 5650 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,5,6,4,3] 5653 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,5,6,1,4,0,3] 5656 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,5,6,2,4,1,3] 5665 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,5,6,2,4,0,3] 5668 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,5,6,0,4,1,2] 5698 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,3,5,6,4,2] 5701 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,5,6,1,4,0,2] 5704 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,3,5,6,4,1] 5713 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,3,5,6,4,0] 5716 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,5,6,2,4,0,1] 5728 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,5,6,3,4,1,2] 5761 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,5,6,3,4,0,2] 5764 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,5,6,3,4,0,1] 5776 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,6,0,5,3,4] 6166 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,6,1,5,3,4] 6169 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,6,2,5,3,4] 6181 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,6,0,5,2,4] 6214 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,6,1,5,2,4] 6217 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,6,0,5,1,4] 6226 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,3,6,5,4] 6229 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,6,1,5,0,4] 6232 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,6,2,5,1,4] 6241 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,6,2,5,0,4] 6244 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,6,3,5,2,4] 6277 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,6,3,5,1,4] 6289 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,6,3,5,0,4] 6292 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,6,0,5,2,3] 6406 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,6,1,5,2,3] 6409 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,6,0,5,1,3] 6418 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,4,6,5,3] 6421 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,6,1,5,0,3] 6424 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,6,2,5,1,3] 6433 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,6,2,5,0,3] 6436 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,6,0,5,1,2] 6466 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,3,4,6,5,2] 6469 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,6,1,5,0,2] 6472 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,3,4,6,5,1] 6481 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,3,4,6,5,0] 6484 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,6,2,5,0,1] 6496 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,6,3,5,1,2] 6529 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,6,3,5,0,2] 6532 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,6,3,5,0,1] 6544 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,6,4,5,2,3] 6661 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,6,4,5,1,3] 6673 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,6,4,5,0,3] 6676 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,6,4,5,1,2] 6721 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,6,4,5,0,2] 6724 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,6,4,5,0,1] 6736 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,3,0,6,4,5] 8278 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,3,1,6,4,5] 8281 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,3,2,6,4,5] 8293 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,2,3,6,4,5] 8341 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,4,0,6,3,5] 8470 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,4,1,6,3,5] 8473 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,4,2,6,3,5] 8485 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,4,0,6,2,5] 8518 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,4,1,6,2,5] 8521 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,4,0,6,1,5] 8530 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,3,4,6,5] 8533 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,4,1,6,0,5] 8536 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,4,2,6,1,5] 8545 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,4,2,6,0,5] 8548 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,4,3,6,2,5] 8581 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,4,3,6,1,5] 8593 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,4,3,6,0,5] 8596 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,2,4,6,3,5] 8725 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,3,4,6,2,5] 8773 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,3,4,6,1,5] 8785 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,3,4,6,0,5] 8788 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,5,0,6,3,4] 9238 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,5,1,6,3,4] 9241 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,5,2,6,3,4] 9253 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,5,0,6,2,4] 9286 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,5,1,6,2,4] 9289 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,5,0,6,1,4] 9298 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,3,5,6,4] 9301 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,5,1,6,0,4] 9304 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,5,2,6,1,4] 9313 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,5,2,6,0,4] 9316 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,5,3,6,2,4] 9349 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,5,3,6,1,4] 9361 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,5,3,6,0,4] 9364 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,5,0,6,2,3] 9478 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,5,1,6,2,3] 9481 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,5,0,6,1,3] 9490 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,2,4,5,6,3] 9493 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,5,1,6,0,3] 9496 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,5,2,6,1,3] 9505 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,5,2,6,0,3] 9508 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,5,0,6,1,2] 9538 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,1,3,4,5,6,2] 9541 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,5,1,6,0,2] 9544 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![0,2,3,4,5,6,1] 9553 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p510 ![1,2,3,4,5,6,0] 9556 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![3,4,5,2,6,0,1] 9568 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,4,5,3,6,1,2] 9601 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,4,5,3,6,0,2] 9604 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,4,5,3,6,0,1] 9616 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,5,4,6,2,3] 9733 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,5,4,6,1,3] 9745 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,5,4,6,0,3] 9748 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,5,4,6,1,2] 9793 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,5,4,6,0,2] 9796 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,5,4,6,0,1] 9808 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,2,5,6,3,4] 10261 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,3,5,6,2,4] 10309 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,3,5,6,1,4] 10321 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,3,5,6,0,4] 10324 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,1,4,5,6,2,3] 10501 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,2,4,5,6,1,3] 10513 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,2,4,5,6,0,3] 10516 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![0,3,4,5,6,1,2] 10561 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![1,3,4,5,6,0,2] 10564 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p320 ![2,3,4,5,6,0,1] 10576 (by decide +kernel) (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem layer7 : Layer generators 7 440 :=
  assemble blocks7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def blocks9 : List (Block 9) := [
  build p330 ![3,4,5,0,1,2,6] 1386 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,5,0,1,3,6] 1434 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,5,0,2,3,6] 1446 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,5,1,2,3,6] 1449 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,5,0,1,4,6] 1626 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,5,0,2,4,6] 1638 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,5,1,2,4,6] 1641 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,5,0,3,4,6] 1686 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,5,1,3,4,6] 1689 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,5,2,3,4,6] 1701 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,4,0,1,5,6] 2394 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,4,0,2,5,6] 2406 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,4,1,2,5,6] 2409 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,4,0,3,5,6] 2454 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,4,1,3,5,6] 2457 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,4,2,3,5,6] 2469 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,3,0,4,5,6] 2646 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,3,1,4,5,6] 2649 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,3,2,4,5,6] 2661 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,2,3,4,5,6] 2709 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,6,0,1,2,5] 4458 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,6,0,1,3,5] 4506 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,6,0,2,3,5] 4518 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,6,1,2,3,5] 4521 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,6,0,1,4,5] 4698 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,6,0,2,4,5] 4710 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,6,1,2,4,5] 4713 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,6,0,3,4,5] 4758 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,6,1,3,4,5] 4761 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,6,2,3,4,5] 4773 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,5,6,0,1,2,4] 5226 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,5,6,0,1,3,4] 5274 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,5,6,0,2,3,4] 5286 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,5,6,1,2,3,4] 5289 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![4,5,6,0,1,2,3] 5418 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![1,2,3,4,5,6,0] 5463 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![2,3,4,5,6,0,1] 5466 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![0,2,3,4,5,6,1] 5469 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![1,3,4,5,6,0,2] 5478 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,3,4,5,6,1,2] 5481 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![0,1,3,4,5,6,2] 5493 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![4,5,6,0,1,3,2] 5514 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![1,2,4,5,6,0,3] 5526 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,2,4,5,6,1,3] 5529 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![4,5,6,0,2,3,1] 5538 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,4,5,6,2,3] 5541 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![4,5,6,1,2,3,0] 5544 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![0,1,2,4,5,6,3] 5589 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,5,6,0,1,4,3] 5658 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,5,6,0,2,4,3] 5670 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,5,6,1,2,4,3] 5673 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,5,6,0,1,4,2] 5706 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![1,2,3,5,6,0,4] 5718 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,2,3,5,6,1,4] 5721 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,5,6,0,2,4,1] 5730 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,3,5,6,2,4] 5733 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,5,6,1,2,4,0] 5736 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,5,6,0,3,4,2] 5766 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,5,6,1,3,4,2] 5769 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,5,6,0,3,4,1] 5778 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,2,5,6,3,4] 5781 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,5,6,1,3,4,0] 5784 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,5,6,2,3,4,1] 5793 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,5,6,2,3,4,0] 5796 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![0,1,2,3,5,6,4] 5973 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,6,0,1,5,4] 6234 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,6,0,2,5,4] 6246 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,6,1,2,5,4] 6249 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,6,0,3,5,4] 6294 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,6,1,3,5,4] 6297 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,6,2,3,5,4] 6309 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,6,0,1,5,3] 6426 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,6,0,2,5,3] 6438 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,6,1,2,5,3] 6441 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,6,0,1,5,2] 6474 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![1,2,3,4,6,0,5] 6486 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,2,3,4,6,1,5] 6489 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,6,0,2,5,1] 6498 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,3,4,6,2,5] 6501 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,6,1,2,5,0] 6504 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,6,0,3,5,2] 6534 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,6,1,3,5,2] 6537 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,6,0,3,5,1] 6546 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,2,4,6,3,5] 6549 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,6,1,3,5,0] 6552 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,6,2,3,5,1] 6561 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,6,2,3,5,0] 6564 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,6,0,4,5,3] 6678 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,6,1,4,5,3] 6681 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,6,2,4,5,3] 6693 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,6,0,4,5,2] 6726 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,6,1,4,5,2] 6729 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,6,0,4,5,1] 6738 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,2,3,6,4,5] 6741 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,6,1,4,5,0] 6744 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,6,2,4,5,1] 6753 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,6,2,4,5,0] 6756 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,6,3,4,5,2] 6789 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,6,3,4,5,1] 6801 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,6,3,4,5,0] 6804 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![0,1,2,3,4,6,5] 7509 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,4,0,1,6,5] 8538 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,4,0,2,6,5] 8550 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,4,1,2,6,5] 8553 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,4,0,3,6,5] 8598 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,4,1,3,6,5] 8601 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,4,2,3,6,5] 8613 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,3,0,4,6,5] 8790 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,3,1,4,6,5] 8793 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,3,2,4,6,5] 8805 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,2,3,4,6,5] 8853 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,5,0,1,6,4] 9306 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,5,0,2,6,4] 9318 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,5,1,2,6,4] 9321 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,5,0,3,6,4] 9366 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,5,1,3,6,4] 9369 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,5,2,3,6,4] 9381 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,5,0,1,6,3] 9498 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,5,0,2,6,3] 9510 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,5,1,2,6,3] 9513 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,5,0,1,6,2] 9546 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![1,2,3,4,5,0,6] 9558 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,2,3,4,5,1,6] 9561 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,5,0,2,6,1] 9570 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,3,4,5,2,6] 9573 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![3,4,5,1,2,6,0] 9576 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,5,0,3,6,2] 9606 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,5,1,3,6,2] 9609 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,5,0,3,6,1] 9618 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,2,4,5,3,6] 9621 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,4,5,1,3,6,0] 9624 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,4,5,2,3,6,1] 9633 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,4,5,2,3,6,0] 9636 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,5,0,4,6,3] 9750 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,5,1,4,6,3] 9753 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,5,2,4,6,3] 9765 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,5,0,4,6,2] 9798 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,5,1,4,6,2] 9801 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,5,0,4,6,1] 9810 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,2,3,5,4,6] 9813 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,5,1,4,6,0] 9816 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,5,2,4,6,1] 9825 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,5,2,4,6,0] 9828 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,5,3,4,6,2] 9861 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,5,3,4,6,1] 9873 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,5,3,4,6,0] 9876 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,3,0,5,6,4] 10326 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,3,1,5,6,4] 10329 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,3,2,5,6,4] 10341 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,2,3,5,6,4] 10389 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,4,0,5,6,3] 10518 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,4,1,5,6,3] 10521 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,4,2,5,6,3] 10533 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,4,0,5,6,2] 10566 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,4,1,5,6,2] 10569 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,4,0,5,6,1] 10578 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p520 ![0,1,2,3,4,5,6] 10581 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![2,3,4,1,5,6,0] 10584 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,3,4,2,5,6,1] 10593 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,3,4,2,5,6,0] 10596 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,4,3,5,6,2] 10629 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,4,3,5,6,1] 10641 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,4,3,5,6,0] 10644 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,2,4,5,6,3] 10773 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,1,3,4,5,6,2] 10821 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![0,2,3,4,5,6,1] 10833 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p330 ![1,2,3,4,5,6,0] 10836 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p601 ![0,1,2,3,4,5,6] 13653 (by decide +kernel) (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem layer9 : Layer generators 9 273 :=
  assemble blocks9 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def blocks11 : List (Block 11) := [
  build p340 ![4,5,6,0,1,2,3] 5546 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![3,5,6,0,1,2,4] 5738 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![2,5,6,0,1,3,4] 5786 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,5,6,0,2,3,4] 5798 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,5,6,1,2,3,4] 5801 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![3,4,6,0,1,2,5] 6506 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![2,4,6,0,1,3,5] 6554 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,4,6,0,2,3,5] 6566 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,4,6,1,2,3,5] 6569 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![2,3,6,0,1,4,5] 6746 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,3,6,0,2,4,5] 6758 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,3,6,1,2,4,5] 6761 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,2,6,0,3,4,5] 6806 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,2,6,1,3,4,5] 6809 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,1,6,2,3,4,5] 6821 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![3,4,5,0,1,2,6] 9578 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![2,4,5,0,1,3,6] 9626 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,4,5,0,2,3,6] 9638 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,4,5,1,2,3,6] 9641 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![2,3,5,0,1,4,6] 9818 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,3,5,0,2,4,6] 9830 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,3,5,1,2,4,6] 9833 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,2,5,0,3,4,6] 9878 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,2,5,1,3,4,6] 9881 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,1,5,2,3,4,6] 9893 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![2,3,4,0,1,5,6] 10586 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,3,4,0,2,5,6] 10598 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,3,4,1,2,5,6] 10601 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,2,4,0,3,5,6] 10646 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,2,4,1,3,5,6] 10649 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,1,4,2,3,5,6] 10661 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![1,2,3,0,4,5,6] 10838 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,2,3,1,4,5,6] 10841 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,1,3,2,4,5,6] 10853 (by decide +kernel) (by decide +kernel) (by decide +kernel),
  build p340 ![0,1,2,3,4,5,6] 10901 (by decide +kernel) (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem layer11 : Layer generators 11 35 :=
  assemble blocks11 (by decide +kernel) (by decide +kernel)

theorem refutation : ¬ prediction :=
  combine layer3 layer5 layer7 layer9 layer11

namespace Universal

variable {n : ℕ}

def mulQ : Free n → Free n → Free n :=
  Quotient.lift₂ (fun u v => Quotient.mk (laws n) (.prod u v))
    (by
      intro u v a b h k
      apply Quotient.sound
      intro α L x
      exact congrArg₂ L.mul (h α L x) (k α L x))

def divQ : Free n → Free n → Free n :=
  Quotient.lift₂ (fun u v => Quotient.mk (laws n) (.div u v))
    (by
      intro u v a b h k
      apply Quotient.sound
      intro α L x
      exact congrArg₂ L.div (h α L x) (k α L x))

def freeLoop (n : ℕ) : CML (Free n) where
  e := Quotient.mk _ .one
  mul := mulQ
  div := divQ
  unit := by
    intro x
    induction x using Quotient.inductionOn with
    | _ u => exact Quotient.sound (fun _ L g => L.unit (eval L g u))
  comm := by
    intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ u v => exact Quotient.sound (fun _ L g => L.comm (eval L g u) (eval L g v))
  solve := by
    intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ u v => exact Quotient.sound (fun _ L g => L.solve (eval L g u) (eval L g v))
  cancel := by
    intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ u v => exact Quotient.sound (fun _ L g => L.cancel (eval L g u) (eval L g v))
  moufang := by
    intro x y z
    induction x,y,z using Quotient.inductionOn₃ with
    | _ u v w => exact Quotient.sound (fun _ L g => L.moufang (eval L g u) (eval L g v) (eval L g w))

theorem universal {α : Type} (L : CML α) (g : Fin n → α) :
    ∃! f : Free n → α, f (freeLoop n).e = L.e ∧
      (∀ i, f (Quotient.mk (laws n) (.gen i)) = g i) ∧
      (∀ x y, f (mulQ x y) = L.mul (f x) (f y)) ∧
      (∀ x y, f (divQ x y) = L.div (f x) (f y)) := by
  refine ⟨Quotient.lift (eval L g) (fun _ _ h => h α L g),
    ⟨rfl,fun _ => rfl,?_,?_⟩,?_⟩
  · intro x y
    induction x,y using Quotient.inductionOn₂ with | _ u v => rfl
  · intro x y
    induction x,y using Quotient.inductionOn₂ with | _ u v => rfl
  · rintro f ⟨he,hg,hm,hd⟩
    funext x
    refine Quotient.inductionOn x ?_
    intro w
    change f (Quotient.mk (laws n) w) = eval L g w
    induction w with
    | one => exact he
    | gen i => exact hg i
    | prod u v a b => exact (hm (Quotient.mk _ u) (Quotient.mk _ v)).trans (congrArg₂ _ a b)
    | div u v a b => exact (hd (Quotient.mk _ u) (Quotient.mk _ v)).trans (congrArg₂ _ a b)

/-- In the term quotient the specified subset is precisely the least subloop
containing every associator. -/
theorem derived_iff (q : Free n) : q ∈ derived n ↔
    ∀ S : Set (Free n), (freeLoop n).e ∈ S →
    (∀ x y z, divQ (mulQ x (mulQ y z)) (mulQ (mulQ x y) z) ∈ S) →
    (∀ x ∈ S, ∀ y ∈ S, mulQ x y ∈ S) →
    (∀ x ∈ S, ∀ y ∈ S, divQ x y ∈ S) → q ∈ S := by
  constructor
  · rintro ⟨w,hw,rfl⟩ S he ha hm hd
    induction hw with
    | one => exact he
    | basic x y z => exact ha (Quotient.mk _ x) (Quotient.mk _ y) (Quotient.mk _ z)
    | prod _ _ ih ik => exact hm _ ih _ ik
    | div _ _ ih ik => exact hd _ ih _ ik
  · intro h
    apply h (derived n)
    · exact ⟨.one,.one,rfl⟩
    · intro x y z
      refine Quotient.inductionOn₃ x y z ?_
      intro a b c
      exact ⟨assoc a b c,.basic _ _ _,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨.prod x y,.prod hx hy,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨.div x y,.div hx hy,rfl⟩

end Universal

end

end MoufangBound

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000373.main) :=
  MoufangBound.refutation
