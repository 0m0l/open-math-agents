import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic

/-! # A finite, exact certificate for the H2 step of the Erdős #128 three-color reduction.
This is a proof of the indicated case, not of the unrestricted sparse-half conjecture.
It uses 400 certified moment inequalities (up to six sampled vertices) and triangular
neighborhood tests under a random global color permutation. The fractional-to-integral
rounding theorem is reused from the merged ancestor reduction. -/

namespace Sparse128Quarter

/-- Raw required-edge moment, with increasing-pair triangular bit numbering. -/
structure Pattern where
  colors : List (Fin 3)
  mask : ℕ
  deriving DecidableEq, BEq, Repr, Inhabited

def bitIndex (i j : Nat) := (max i j) * ((max i j) - 1) / 2 + min i j
def edgeBit (i j : Nat) := 2 ^ bitIndex i j
def allIndices (n : Nat) : List Nat := List.range (n*(n-1)/2)
def edgePairs (n : Nat) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range i).map fun j => (i,j)
def colorMask (cl : List (Fin 3)) : Nat :=
  ((edgePairs cl.length).map fun (i,j) => if cl[i]! != cl[j]! then edgeBit i j else 0).sum
def reqAdj (p : Pattern) (i j : Fin p.colors.length) : Prop :=
  i ≠ j ∧ p.mask.testBit (bitIndex i.val j.val) = true
def forbBits (p : Pattern) (mask : Nat) : List Nat :=
  (allIndices p.colors.length).filter fun z => mask.testBit z && !(p.mask.testBit z)

/-- Inclusion–exclusion on intentionally absent adjacency bits. Each new edge is ORed
into the required pattern. No vertex-disjointness restriction on the sampled graph. -/
def ieFold (X : Pattern → ℚ) (cl : List (Fin 3)) (req : Nat) : List Nat → ℚ
  | [] => X ⟨cl,req⟩
  | z :: zs => ieFold X cl req zs - ieFold X cl (req ||| 2^z) zs
def I (X : Pattern → ℚ) (p : Pattern) (mask : Nat) : ℚ := ieFold X p.colors p.mask (forbBits p mask)
def host (X : Pattern → ℚ) (p : Pattern) : ℚ := I X p (colorMask p.colors)

structure Probe where
  col : Fin 3
  bits : Nat
  val : ℚ
  deriving DecidableEq, BEq, Repr, Inhabited

inductive Row where
  | addMarg (r : Pattern)
  | host (r : Pattern)
  | mass (r : Pattern) (k : Fin 3) (upper : Bool)
  | density (r : Pattern) (upper : Bool)
  | union2 (r : Pattern) (i j : Nat)
  | harmonic (r : Pattern) (B : Fin 3) (k : Nat) (T : ℚ)
  | profile (r : Pattern) (table : List Probe) (radius : ℚ)
  | square (r : Pattern) (flags : List (Pattern × ℚ)) (factor : Option (Nat × Nat))
  deriving Repr, Inhabited

/-- A factor in the linear expansion. Positive and negative coefficients are allowed. -/
structure Term where
  coeff : ℚ
  required : Pattern
  absent : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def termsEval (X : Pattern → ℚ) (t : List Term) : ℚ :=
  (t.map fun e => e.coeff * I X e.required e.absent).sum

@[simp] theorem eval_nil (X : Pattern → ℚ) : termsEval X [] = 0 := rfl
@[simp] theorem eval_cons (X : Pattern → ℚ) (e : Term) (es : List Term) :
  termsEval X (e :: es) = e.coeff * I X e.required e.absent + termsEval X es := rfl
@[simp] theorem eval_append (X : Pattern → ℚ) (a b : List Term) :
  termsEval X (a++b) = termsEval X a + termsEval X b := by simp [termsEval]

end Sparse128Quarter

namespace Sparse128Quarter

def colors3 : List (Fin 3) := [0,1,2]
def append (r : Pattern) (p : List (Fin 3)) (g : Nat) : Pattern := ⟨r.colors ++ p, g⟩
def atom (k : ℚ) (p : Pattern) (mask : Nat) : Term := ⟨k,p,mask⟩
def scaleTerms (s : ℚ) : List Term → List Term := List.map fun t => {t with coeff := s*t.coeff}
def dropBit (mask pos : Nat) : Nat := if mask.testBit pos then mask-2^pos else mask

def uterms (r : Pattern) (mask i j : Nat) : List Term :=
  let n := r.colors.length
  [atom (3/2) r mask] ++ colors3.flatMap fun col =>
    [atom (-1) (append r [col] (r.mask ||| edgeBit n i)) mask,
     atom (-1) (append r [col] (r.mask ||| edgeBit n j)) mask,
     atom 1 (append r [col] (r.mask ||| edgeBit n i ||| edgeBit n j)) mask]

def words (alphabet : List (Fin 3)) : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun x => (words alphabet n).map (x :: ·)

def harmonicTerms (r : Pattern) (B : Fin 3) (k : Nat) (T : ℚ) : List Term :=
  let a := colors3.filter (· != B)
  let t := r.colors.length
  let mask := colorMask r.colors
  [atom (-(2/25)) r mask] ++
    a.map (fun x => atom (1/9) (append r [B,x] (r.mask ||| edgeBit (t+1) t)) mask) ++
    (List.range k).flatMap fun n =>
      (words a (n+2)).map fun w =>
        let coef : ℚ := -( (-1 : ℚ)^n * (k.choose (n+1)) / (T^(n+1) * 3^(n+3)))
        let m := ((List.range w.length).map fun i => edgeBit (t+i+1) t).sum
        atom (if w[0]? == w[1]? then coef else -coef) (append r (B::w) (r.mask ||| m)) mask

def profileTerms (r : Pattern) (tab : List Probe) (R : ℚ) : List Term :=
  let t := r.colors.length
  tab.flatMap fun u => tab.flatMap fun v =>
    let k := r.mask ||| (u.bits * 2^(t*(t-1)/2)) ||| (v.bits * 2^((t+1)*t/2))
    let p := append r [u.col,v.col] k
    let mask := dropBit (colorMask p.colors) (bitIndex (t+1) t)
    let w : ℚ := -4*(4/25)*u.val*v.val + ((1/4)-(4/25))/R*(2*u.val-1-R)*(2*v.val-1-R)
    [atom w p mask] ++ (if u.col = v.col then [] else [atom (4*u.val*v.val) {p with mask := k ||| edgeBit (t+1) t} mask])

/-- In a square flag the stored colors are new slots only; the edge numbering
is relative to the concatenated list of roots followed by those new slots. -/
def sqTerms (r : Pattern) (flags : List (Pattern × ℚ)) (factor : Option (Nat × Nat)) : List Term :=
  let t := r.colors.length
  let mask := colorMask r.colors
  flags.flatMap fun (p,z) => flags.flatMap fun (q,w) =>
    let extras := p.colors.length
    let code := ((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIndex i j)).foldl
      (fun a (i,j) => a ||| edgeBit (i+extras) (if j<t then j else j+extras)) (r.mask ||| p.mask)
    let joint := append r (p.colors++q.colors) code
    match factor with
    | none => [atom (z*w) joint mask]
    | some (i,j) => scaleTerms (z*w) (uterms joint mask i j)

def terms : Row → List Term
  | .addMarg r =>
    [atom (-3) r 0] ++ colors3.map fun col => atom 1 (append r [col] r.mask) 0
  | .host r => [atom 1 r (colorMask r.colors)]
  | .mass r c upper =>
    let mask := colorMask r.colors
    [atom (if upper then -1 else 1) (append r [c] r.mask) mask,
     atom (if upper then 213/200 else -(87/100)) r mask]
  | .density r upper =>
    let t := r.colors.length
    let mask := colorMask r.colors
    [atom (if upper then 1/4 else -(6/25)) r mask] ++ colors3.flatMap fun i =>
      (colors3.filter (· != i)).map fun j =>
        atom (if upper then -(1/9) else 1/9) (append r [i,j] (r.mask ||| edgeBit (t+1) t)) mask
  | .union2 r i j => uterms r (colorMask r.colors) i j
  | .harmonic r B k T => harmonicTerms r B k T
  | .profile r p T => profileTerms r p T
  | .square r f u => sqTerms r f u

end Sparse128Quarter

namespace Sparse128Quarter

/-- Duplicate entries are interpreted additively, so expanding by appending
inclusion and exclusion children does not presuppose any canonical labeling. -/
abbrev IntExpr := List (ℤ × Pattern)
def intEval (X : Pattern → ℚ) (e : IntExpr) : ℚ := (e.map fun p => (p.1 : ℚ) * X p.2).sum
theorem intEval_append (X : Pattern → ℚ) (u v : IntExpr) :
    intEval X (u++v) = intEval X u + intEval X v := by simp [intEval]
def expandIE (c : List (Fin 3)) (g : Nat) (a : ℤ) : List Nat → IntExpr
  | [] => [(a, ⟨c,g⟩)]
  | i::is => expandIE c g a is ++ expandIE c (g ||| 2^i) (-a) is
theorem expandIE_eval (X : Pattern → ℚ) (c : List (Fin 3)) (g : Nat) (a : ℤ) (is : List Nat) :
    intEval X (expandIE c g a is) = (a : ℚ) * ieFold X c g is := by
  induction is generalizing a g with
  | nil => simp [intEval, expandIE, ieFold]
  | cons i is ih => simp only [expandIE, intEval_append, ih, Int.cast_neg, ieFold]; ring

/-- Each induced-event value is nonnegative, so directed rounding before expanding
the missing-edge factors gives a valid integer upper envelope. -/
def roundedTerms (M : ℤ) (ts : List Term) : IntExpr := ts.flatMap fun t =>
  expandIE t.required.colors t.required.mask ⌈(M : ℚ) * t.coeff⌉ (forbBits t.required t.absent)
theorem roundedTerms_bound (X : Pattern → ℚ)
    (hi : ∀ t : Term, 0 ≤ I X t.required t.absent) (M : ℤ) (ts : List Term) :
    (M : ℚ) * termsEval X ts ≤ intEval X (roundedTerms M ts) := by
  induction ts with
  | nil => simp [roundedTerms, termsEval, intEval]
  | cons t ts ih =>
    change (M:ℚ) * (t.coeff * I X t.required t.absent + termsEval X ts) ≤
      intEval X (expandIE t.required.colors t.required.mask ⌈(M:ℚ)*t.coeff⌉
        (forbBits t.required t.absent) ++ roundedTerms M ts)
    rw [mul_add, ← mul_assoc, intEval_append, expandIE_eval]
    exact add_le_add (mul_le_mul_of_nonneg_right (Int.le_ceil _) (hi t)) ih

def capped (C : List (ℤ × Row)) : IntExpr :=
  C.flatMap fun r => roundedTerms (10*r.1) (terms r.2)
theorem capped_nonneg (X : Pattern → ℚ) (C : List (ℤ × Row))
    (hi : ∀ t : Term, 0 ≤ I X t.required t.absent)
    (hrow : ∀ r ∈ C, 0 ≤ (r.1 : ℚ) * termsEval X (terms r.2)) :
    0 ≤ intEval X (capped C) := by
  induction C with
  | nil => simp [capped,intEval]
  | cons p tail ih =>
    change 0 ≤ intEval X (roundedTerms (10*p.1) (terms p.2) ++ capped tail)
    rw [intEval_append]
    apply add_nonneg
    · apply LE.le.trans _ (roundedTerms_bound X hi (10*p.1) (terms p.2))
      simpa [mul_assoc] using mul_nonneg (by norm_num : (0:ℚ) ≤ 10) (hrow p (by simp))
    · exact ih (fun r hr => hrow r (by simp [hr]))

end Sparse128Quarter

namespace SparseHalfSample

variable {V : Type} [Fintype V] {I K : Type} [Fintype I] [Fintype K]

/-- Expectation over independent, identically weighted samples. Slots may coincide. -/
noncomputable def E (w : V → ℚ) (F : (I → V) → ℚ) : ℚ := by
  classical
  exact ∑ x : I → V, (∏ i : I, w (x i)) * F x

theorem E_nonneg (w : V → ℚ) (hw : ∀ x, 0 ≤ w x) (F : (I → V) → ℚ)
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ E w F := by
  classical
  exact Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw (x i)) (hF x)

theorem E_mono (w : V → ℚ) (hw : ∀ x, 0 ≤ w x) (F G : (I → V) → ℚ)
    (h : ∀ x, F x ≤ G x) : E w F ≤ E w G := by
  classical
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (Finset.prod_nonneg fun i _ => hw (x i))

theorem E_add (w : V → ℚ) (F G : (I → V) → ℚ) :
    E w (fun x => F x + G x) = E w F + E w G := by
  classical
  simp [E, mul_add, Finset.sum_add_distrib]

theorem E_mul_const (w : V → ℚ) (F : (I → V) → ℚ) (a : ℚ) :
    E w (fun x => F x * a) = E w F * a := by
  classical
  simp only [E, Finset.sum_mul, mul_assoc]

theorem E_relabel (w : V → ℚ) (e : I ≃ K) (F : (I → V) → ℚ) :
    E w F = E w (fun x : K → V => F (x ∘ e)) := by
  classical
  unfold E
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl V))
  intro x
  have he : (e.arrowCongr (Equiv.refl V)) x = x ∘ e.symm := rfl
  rw [he]
  have hinv : (x ∘ e.symm) ∘ e = x := by ext i; simp
  dsimp only
  rw [hinv]
  congr 1
  exact (e.symm.prod_comp (fun i => w (x i))).symm

/-- Fubini with common rooted slots kept separate from independent fresh slots. -/
theorem E_split (w : V → ℚ) (F : (I → V) → (K → V) → ℚ) :
    E w (fun x : I ⊕ K → V => F (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      E w (fun a : I → V => E w (F a)) := by
  classical
  unfold E
  let : DecidableEq (I ⊕ K) := Classical.decEq _
  let e := Equiv.sumArrowEquivProdArrow I K V
  calc
    _ = ∑ p : (I → V) × (K → V),
        ((∏ i, w (p.1 i)) * (∏ k, w (p.2 k))) * F p.1 p.2 := by
      apply Fintype.sum_equiv e
      intro x
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.mul_sum, mul_assoc]

theorem E_prod (w : V → ℚ) (P : I → V → ℚ) :
    E w (fun x => ∏ i : I, P i (x i)) = ∏ i : I, ∑ v : V, w v * P i v := by
  classical
  unfold E
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v => w v * P i v)).symm

/-- The probability of an event on n ordered samples with prescribed colors,
times 3^n. The names of the colors are globally randomized, not independently
at each slot. All sums use the original vertex measure. -/
noncomputable def moment (w : V → ℚ) (color : V → Fin 3)
    (adj : V → V → Prop) (lab : I → Fin 3) (edge : I → I → Prop) : ℚ := by
  classical
  exact 3^(Fintype.card I) / 6 *
    ∑ σ : Equiv.Perm (Fin 3), E w (fun x =>
      if (∀ i, color (x i) = σ (lab i)) ∧ (∀ i j, edge i j → adj (x i) (x j))
      then 1 else 0)

theorem moment_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (lab : I → Fin 3) (edge : I → I → Prop) :
    0 ≤ moment w color adj lab edge := by
  classical
  unfold moment
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun σ _ => E_nonneg w hw _ fun _ => by split <;> norm_num

theorem moment_upper (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (lab : I → Fin 3) (edge : I → I → Prop) (b : ℚ)
    (hmass : ∀ c, (∑ v, if color v = c then w v else 0) ≤ b) :
    moment w color adj lab edge ≤ (3*b)^(Fintype.card I) := by
  classical
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by rw [Fintype.card_perm]; decide
  unfold moment
  calc
    _ ≤ 3^Fintype.card I / 6 * ∑ _σ : Equiv.Perm (Fin 3), b ^ Fintype.card I := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro σ _
      calc
        _ ≤ E w (fun x => ∏ i, if color (x i) = σ (lab i) then (1:ℚ) else 0) := by
          apply E_mono w hw
          intro x
          split
          · rename_i h; simp [h.1]
          · exact Finset.prod_nonneg fun i _ => by split <;> norm_num
        _ = ∏ i, ∑ v, if color v = σ (lab i) then w v else 0 := by
          rw [E_prod w (fun i v => if color v = σ (lab i) then (1:ℚ) else 0)]
          simp [mul_ite]
        _ ≤ ∏ _i : I, b := by
          apply Finset.prod_le_prod
          · intro i _; exact Finset.sum_nonneg fun v _ => (ite_nonneg (hw v) le_rfl)
          · intro i _; exact hmass _
        _ = _ := by simp
    _ = _ := by simp [hc, mul_pow]; ring

theorem moment_iso (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (l : I → Fin 3) (l' : K → Fin 3) (r : I → I → Prop) (r' : K → K → Prop)
    (e : I ≃ K) (π : Equiv.Perm (Fin 3)) (hl : ∀ i, l i = π (l' (e i)))
    (hr : ∀ i j, r i j ↔ r' (e i) (e j)) :
    moment w color adj l r = moment w color adj l' r' := by
  classical
  unfold moment
  rw [Fintype.card_congr e]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro σ
  rw [E_relabel w e]
  congr 1
  funext x
  have hcomp : (Equiv.mulRight π) σ = σ * π := rfl
  simp only [Function.comp_apply, hcomp, Equiv.Perm.mul_apply]
  congr 1
  apply propext
  constructor
  · intro ⟨hlx, hrx⟩
    constructor
    · intro k; obtain ⟨i, rfl⟩ := e.surjective k
      simpa only [hl i] using hlx i
    · intro m n; obtain ⟨i, rfl⟩ := e.surjective m; obtain ⟨j, rfl⟩ := e.surjective n
      exact fun h => hrx i j ((hr i j).mpr h)
  · intro ⟨hlx, hrx⟩
    exact ⟨fun i => (hl i) ▸ hlx (e i), fun i j h => hrx _ _ ((hr i j).mp h)⟩

theorem moment_zero (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (lab : I → Fin 3) (edge : I → I → Prop)
    (h : ∀ (σ : Equiv.Perm (Fin 3)) (x : I → V), (∀ i, color (x i) = σ (lab i)) →
      (∀ i j, edge i j → adj (x i) (x j)) → False) :
    moment w color adj lab edge = 0 := by
  classical
  unfold moment E
  have hn : ∀ (σ : Equiv.Perm (Fin 3)) (x : I → V),
      ¬((∀ i, color (x i) = σ (lab i)) ∧ ∀ i j, edge i j → adj (x i) (x j)) :=
    fun σ x hx => h σ x hx.1 hx.2
  simp [hn]

theorem moment_mono_forbidden (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hcol : ∀ u v, adj u v → color u ≠ color v)
    (lab : I → Fin 3) (edge : I → I → Prop) (i j : I)
    (hij : edge i j) (hlij : lab i = lab j) : moment w color adj lab edge = 0 := by
  apply moment_zero
  intro σ x hl he
  exact hcol _ _ (he i j hij) (by rw [hl i, hl j, hlij])

theorem moment_triangle_forbidden (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)
    (lab : I → Fin 3) (edge : I → I → Prop) (i j k : I)
    (hij : edge i j) (hik : edge i k) (hjk : edge j k) : moment w color adj lab edge = 0 := by
  apply moment_zero
  intro σ x _ he
  exact hfree _ _ _ (he i j hij) (he i k hik) (he j k hjk)

end SparseHalfSample

namespace SparseHalfSample

variable {V : Type} [Fintype V] {n k : ℕ}

/-- Integrate a named rooted function, including exactly the normalization of a
raw certificate moment. The graph and named color map are captured by F. -/
noncomputable def named (w : V → ℚ) (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) : ℚ := by
  classical
  exact 3^n / 6 * ∑ σ, E w (F σ)

theorem named_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) (hF : ∀ σ x, 0 ≤ F σ x) :
    0 ≤ named w F := by
  classical
  unfold named
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => E_nonneg w hw _ (hF σ))

theorem named_add (w : V → ℚ) (F G : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
    named w (fun σ x => F σ x + G σ x) = named w F + named w G := by
  simp only [named, E_add, Finset.sum_add_distrib, mul_add]

theorem named_const (w : V → ℚ) (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) (r : ℚ) :
    named w (fun σ x => F σ x * r) = named w F * r := by
  simp only [named, E_mul_const, ← Finset.sum_mul, mul_assoc]

theorem named_sub (w : V → ℚ) (F G : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
    named w (fun σ x => F σ x - G σ x) = named w F - named w G := by
  simp [named, E, mul_sub, Finset.sum_sub_distrib]

/-- Pull in a fresh block after the root, using chronological array positions. -/
theorem E_append (w : V → ℚ) (F : (Fin (n+k) → V) → ℚ) :
    E w F = E w (fun a : Fin n → V => E w (fun b : Fin k → V => F (Fin.append a b))) := by
  rw [E_relabel w (finSumFinEquiv (m:=n) (n:=k)).symm]
  convert E_split w (fun a b => F (Fin.append a b)) using 1
  congr 1
  funext x
  congr 1
  ext i
  induction i using Fin.addCases with
  | left i => simp [Fin.append_left, Function.comp_apply]
  | right j => simp [Fin.append_right, Function.comp_apply]

theorem named_append (w : V → ℚ) (F : Equiv.Perm (Fin 3) → (Fin (n+k) → V) → ℚ) :
    named w F = named w (fun σ (a : Fin n → V) =>
      E w (fun b : Fin k → V => F σ (Fin.append a b)) * 3^k) := by
  classical
  unfold named
  simp_rw [E_append (n:=n) (k:=k) w (F _), E_mul_const]
  rw [← Finset.sum_mul, pow_add]
  ring

end SparseHalfSample

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V]

/-- Required graph edges evaluated on a concrete tuple, not a random graph limit. -/
def reqEvent (adj : V → V → Prop) (n mask : ℕ) (x : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → mask.testBit (bitIndex i.val j.val) = true → adj (x i) (x j)

/-- In an actual graph, a new single required bit tests exactly the pair(s)
of coordinates sharing that bit index. This form needs no inverse bit table. -/
def bitEvent (adj : V → V → Prop) (n z : ℕ) (x : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → z = bitIndex i.val j.val → adj (x i) (x j)

omit [Fintype V] in
theorem req_or_bit (adj : V → V → Prop) (n mask z : ℕ) (x : Fin n → V) :
    reqEvent adj n (mask ||| 2^z) x ↔ reqEvent adj n mask x ∧ bitEvent adj n z x := by
  simp only [reqEvent, bitEvent, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq]
  grind

def labEvent (color : V → Fin 3) (cl : List (Fin 3)) (σ : Equiv.Perm (Fin 3))
    (x : Fin cl.length → V) : Prop := ∀ i, color (x i) = σ (cl.get i)

noncomputable def X (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) : ℚ := moment w color adj p.colors.get (reqAdj p)

/-- Exact rooted observation: all required edges and no explicit forbidden bit. -/
noncomputable def observation (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (req : ℕ) (absent : List ℕ) : ℚ := by
  classical
  exact named w (fun σ x => if labEvent color cl σ x ∧ reqEvent adj cl.length req x ∧
    ∀ z ∈ absent, ¬bitEvent adj cl.length z x then 1 else 0)

theorem observation_nil (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (mask : ℕ) :
    observation w color adj cl mask [] = X w color adj ⟨cl,mask⟩ := by
  classical
  simp only [observation, X, moment, named, Fintype.card_fin, reqAdj, List.not_mem_nil,
    false_implies, implies_true, and_true, labEvent, reqEvent, and_imp]

theorem observation_cons (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (mask z : ℕ) (zs : List ℕ) :
    observation w color adj cl mask (z::zs) = observation w color adj cl mask zs -
      observation w color adj cl (mask ||| 2^z) zs := by
  classical
  unfold observation
  rw [← named_sub]
  congr 1
  funext σ x
  rw [req_or_bit]
  simp only [List.mem_cons, forall_eq_or_imp]
  by_cases hz : bitEvent adj cl.length z x <;> simp [hz]

theorem ieFold_sound (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (cl : List (Fin 3)) (mask : ℕ) (absent : List ℕ) :
    ieFold (X w color adj) cl mask absent = observation w color adj cl mask absent := by
  induction absent generalizing mask with
  | nil => exact (observation_nil w color adj cl mask).symm
  | cons z zs ih =>
    rw [ieFold, ih, ih, observation_cons]

theorem induced_nonneg (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (color : V → Fin 3) (adj : V → V → Prop) (p : Pattern) (mask : ℕ) :
    0 ≤ I (X w color adj) p mask := by
  unfold I
  rw [ieFold_sound]
  exact named_nonneg w hw _ fun _ _ => by split <;> norm_num

end Sparse128Quarter

namespace Sparse128Quarter

/-- An untrusted, potentially sparse table of suggested reindexings or of local
contradictions. Every suggestion is checked against the actual input pattern. -/
inductive CanonHint where
  | unchanged
  | mono (i j : ℕ)
  | triangle (i j k : ℕ)
  | rename (target : Pattern) (positions colors : ℕ)
  deriving Repr, Inhabited

/-- Decode base-eight digits as transpositions (i, digit_i), in position order.
An out-of-range digit is ignored. Every input therefore denotes a permutation. -/
def decodeSwaps (n code : ℕ) : Equiv.Perm (Fin n) :=
  (List.finRange n).foldl (fun u i =>
    let j := (code >>> (3*i.val)) % 8
    if h : j < n then (Equiv.swap i (⟨j,h⟩ : Fin n)).trans u else u)
    (Equiv.refl _)

def monoPass (p : Pattern) (i j : ℕ) : Bool :=
  decide (i < p.colors.length ∧ j < p.colors.length ∧ i ≠ j ∧
    p.mask.testBit (bitIndex i j) = true ∧ p.colors[i]? = p.colors[j]?)

def triPass (p : Pattern) (i j k : ℕ) : Bool :=
  decide (i < p.colors.length ∧ j < p.colors.length ∧ k < p.colors.length ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p.mask.testBit (bitIndex i j) = true ∧
    p.mask.testBit (bitIndex i k) = true ∧ p.mask.testBit (bitIndex j k) = true)

instance reqAdjDec (p : Pattern) (i j : Fin p.colors.length) : Decidable (reqAdj p i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ p.mask.testBit (bitIndex i.val j.val) = true))

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
  (hproper : ∀ u v, adj u v → color u ≠ color v)
  (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)

include hproper in
theorem X_zero_mono {p : Pattern} {i j : ℕ} (h : monoPass p i j = true) :
    X w color adj p = 0 := by
  obtain ⟨hi,hj,hn,he,hl⟩ := of_decide_eq_true h
  let a : Fin p.colors.length := ⟨i,hi⟩
  let b : Fin p.colors.length := ⟨j,hj⟩
  apply SparseHalfSample.moment_mono_forbidden w color adj hproper p.colors.get (reqAdj p) a b
  · exact ⟨fun h => hn (congrArg Fin.val h),he⟩
  · change p.colors[i] = p.colors[j]
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq]
      using hl

include hfree in
theorem X_zero_triangle {p : Pattern} {i j k : ℕ} (h : triPass p i j k = true) :
    X w color adj p = 0 := by
  obtain ⟨hi,hj,hk,hij,hik,hjk,ha,hb,hc⟩ := of_decide_eq_true h
  let a : Fin p.colors.length := ⟨i,hi⟩
  let b : Fin p.colors.length := ⟨j,hj⟩
  let c : Fin p.colors.length := ⟨k,hk⟩
  exact SparseHalfSample.moment_triangle_forbidden w color adj hfree p.colors.get (reqAdj p) a b c
    ⟨fun h => hij (congrArg Fin.val h), ha⟩ ⟨fun h => hik (congrArg Fin.val h),hb⟩
    ⟨fun h => hjk (congrArg Fin.val h),hc⟩

end Sparse128Quarter

namespace Sparse128Quarter

-- Finite lookup hints, verified against each pattern when used; not axioms.
def colorKeys : Nat := 0xa2da22a25a1aa12a0da1da05a159fa9f29ed9da9c49b29d59aa9a59fd9e59f59cd9a29ad9dd9b59c399a99298d97a96495297594a94593a9249128fc8d48cc8ea8c48b893590a9058e288c8808dd85082399d98599596d94294d97d95596392d90290d8da8248408e587088b93d9159238ed8a88c38fb8cb8d381a81280d7fa7e47d27f57ca7c57ba7a479277c75474c76a7447387b578a78576270c70075d6d06a369a68467265c63462c64a62461857c55454c49c3e43d14943b93a156a54453848c38136948034932869566a6656425ec5e063d5b058356250c5004542e92d14482b129055d4d04a34182512303eb1f01b081d8058157ed7c27cd7fd7d57e37ad78278d75a6a46c07656f070b7bd7957a376d72874377b74b75368d66266d63a5845a06455d05eb55a4a44c03ec1b11f14082312505654f050b4382912b04532d02e869d67568364d60862365b62b63356d52854347032934848b36838057b54b5534933a03b849b3d03e33e249a3d555257454a3bd4923a563265462a67c69c67462264c61038548a36d54256c53034d47832b75277474a79c7bc79474276c7307dc7fc7d481481c8097cc7f17c170a7646f878c7b17816c87596a02ed4522d550a5644f82b54402935ea6445d866c6916615a86395802554102334c85594a01f33e81a88d28f48ca91c93c9148c28ec8b095c97c95499499c98994c97194188a8e487890c9319018488d98209bc9dc9b49f49fc9e99ac9d19a1a14a1ca09a24a29a21a01a19a119a49c99a99e19f99f19b19d99c08228dc8389049299098688e18889449699499819999919519799608a08e98c09119399208c88f88d01b53ea1f54a255c4b823540025358263c5986646896695c86415e82954302b34e85615082d34502e06a275c6b87847a97896e87617087c47e97c98018198117d17f97e07207697407917b97a074877875032d46834b52056954036b4883786006496206716996806286586303a34903b05485785503c84983e03e53cd49d3b53a249555554d57337d36a48d34a32c46054551856b63562d6536255f864b67b67369b2e52d24552b229442850d4e05632522343f81f41a93e94b04a15585ed5c064359058163866b66069075574d77374571876b79b7937bb70d6e07636b06a175878b7807b07db7d37fb7cb7c07f081380881b1ad1f23ed2322543f04a54a855b2922b44202d42e14514d850956058558863b5b85e964066366868832a34c45836c3794895105415683a43b14913c93e14995495515705f06216486296316506706786986a56a875b6d87097607837887a87107417687497517707907987b87c37c87e87d07d87f88008108188d58cd8f38c58988eb91b91393b88d8608e38308218d890b90093095b95397b94b94097099398899b8258288db8588898e09039089288908c18e88c98d18f09109189389439489689509589789809909989bb9b39db9ab9a09d09f39e89fb9a39a89c89b09b89d89e09f09f8a13a08a1ba00a10a18a23a20a283dd3c23c53aa39a3953ad38d39d37236235d34232431c33d30c2fb3753553653352fc30b34531b3232da2ca2c52aa28c2842a527426324a22c2241ec1a41911e41791602452142031d41311181c30e80b82dd2bd2cd29d2642732ad28328b23d2042131c40b90e01d311013024d22322b1e31581781eb1901a31a21ea19522a24c21c17d1dc16328a2ac27c2cc2dc2c126c2a12601351cc11b20c2412000eb1c00b03223443143643743593043392f839c3ac3913c43d93c13893a93992f43313083513713613183413200bd1bc0e31fc2392101131d012825c2992702b92d92c92802a928815b1e01702202492281881e81a01a518d1ed1751641db22d21b24b12d11c1cb0ec0b11b820b1f824028d27b2ab26b2582a02cb2c02db0b50e41bb1141291c81fb20823815c1711d81891a11e921822924825b2682982782892a82b82c82d83253133433032f03383633583732f330033031032134035036037039b3903ab3883983a83c33c03d819d18218516a15414516d13d15312210c0fd0dc0ac0990cd0810681250f510b0c50690800db0980ab0aa0d409d1041240f90850c906014c16c14118419918113916915006d0c10780f11211080900d80a80ad0950d307d0610c81030f81230650790c00910a90d00f010012014b14016b1381481681831801980a508a08d07205c04807503805b05a07404008c0a108903007105805d02807302005907008b0880a005501c01b01405101801301005000d009008000
def colorSkeletons : Nat := 0xfffe000000000001634458d116f76800000014c6202c68db6db5eed400000016e8406c685b6d15e64200016e854c62458d596594e64000016e854c62458d596593e64000014c636e840d8d5b2cb3ddb2000000190a42ac645b6915d524000190a54c60858cdb2c94d520000390a54c60858cdb2c93d52000034c6190a4158cd965b3cc98000190a36e808d8c5b2c14cc90000590a36e808d8c5b2c13cc9000056e8190a2558c596513c40e0019750eca87634458d112c40e00190b6e94c688b1d8ec72c4080214c790b6e811b1db63b1c4040416e990b4c650b1dae571c40204390b6e94c688b1d8ec71bb8e0000001b2a86ec445b5115b3180001b2a94c20c588d96494b3080007b2a94c20c588d96493b30800074c21b2a81d88db2db3aaa40001b2a76e40cd88596414aa840009b2a76e40cd88596413aa8400096e41b2a65d885b2d13a232001b752eca43626458d912a232001b2b6e54c2c8b1595c72a2200614c3b2b6e419b1592bb1a2100816e5b2b4c258b15b1d71a202087b2b6e54c2c8b1595c7199c20001b2879042d5845961149982000bb2879042d5845961139982000b9043b2869d845b29139154001b9530c841616858db129154001b299054c0d0b0db637291400634c1b299041ab0db1db191100a3905b294c098b0d92b7191040a7b299054c0d0b0db637188e8001b9730e6216068d8db7288e8001b279036e0d1b05b631288c00856e1b279025ab05b1d1188a00a5903b276e099b0592b1188880a9b279036e0d1b05b6311807e0001b97530ed634458d114806814c621b9730e2c68db6db1805416e841b9530c6c685b6d118043b97530ec8643634458d1108043b287904374ecd584596110804375b8ed308463610d58d35080436e854c63b930458d596590804287b243916f4cd1165963508042856e634db390435658d5908032190a43b752ecac645b69118025b7952f0ca641632858d2108025b2a76e41950ccd88596410802595b70d2ea461620cd8da50802590a54c61b72e858cdb2c908024a7b2416f914cca165b5c508024a590614db36e833658ea908019b5972d0ea8216308d8d2508019b2a94c21970ec588d96490801997b50f2ca281622c58da10801990a36e81b52c8d8c5b2c108018a9b2214d916ec236595a908018a390816fb34c8b165aec50800e1b2a879750ecec445b5111787e0000001d30ed2b445ad11570e80001d30f46210568db24947068000dd30f46210568db24937068000d4621d30e2568d96db369540001d30d68410d685b24146854000fd30d68410d685b24136854000f6841d30c6568596d1361c2001d752870435a8459191261c2001d3168546308ad5b1c7261400c1463d3168421ad58ebb160c00e1685d3146260ad595d7160420edd3168546308ad5b1c715a320001d2ed8a4315645b211458320011d2ed8a4315645b2113583200118a43d2eca56459691352a4001d952a6e415988591b1252a4001d2f8a546110acdae37252200c3461d2f8a422acd95db150a01038a5d2f460a0acd8eb71502410dd2f8a546110acdae3714b18001d972a8c215888d91b724b18001d2d8a368111ac5ae3124a100e5681d2d8a262ac595d1149101058a3d2d680a1ac58eb11481810fd2d8a368111ac5ae311438e0001d9752a875c445911144308146c21d972a82b88daedb14284168e41d952a66b885aed114203d9752a86ec435c445911104203d2ed8a43748715645b2110420375d8872ae4c35911591350420368e546c3d92a45715b25904202edd2438b69471115db23504202e568c347d38a4455d91590418218b043d75286ab845ae9114105d79528a70c415c285912104105d30d684194a70d685b2410410595d6a72904c15a10d91a5041058b0546c1d7288570d96c9041050dd241698b470a15dadc504105058ac147d3688435d92a904089d59726a90e215c08d912504089d30f462196a90568db2490408997d4a92702e15a30591a1040898b0368e1d5268d70596c1040890fd221478b690235db1a904089038ae169d3468c15db6c50400e1d30ed974a872b445ad1113c0e0001d0edaa871d445b1114380e0013d0edaa871d445b1113380e0013aa87d0ece5445951133498001db50a2e81518c58e3123498001d0faa942118a8db1b7234080c7421d0faa823a8d8edb13088127aa9d0f420e0a8d95b71301812dd0faa942118a8db1b712d24001db70a4c61508cd8e3722d24001d0daa764119a85b1b122c040e9641d0daa663a858ed112904129aa7d0d640e1a8595b11282412fd0daa764119a85b1b1125b20001db750a4354645921142520142c61db70a42a8cdb5db12490164e81db50a26a8c5b5d112403db750a42ec8754645921102403d0edaa8774431d445b1110240375da430ae8c75111d92350240364e942c7db0a4551db15902402edd087ab654319155b13502402e964c743d1aa447559259021821ab287d75042ea845b59112111d7b504a32c81542c5922102111d12d6481b4a30d4c5b14102111b5d6a30528c15310d8e2502111ab2942c1d704c550d9549021112dd08165ab430b155ad450211129aac143d164c4355b629020a1d5b702a52e61540cd9225020a1d12f4261b6a5054cdb149020a1b7d4a50326e1533058e21020a1ab2764e1d502cd5059541020a12fd06143ab6503355ae29020a127aae165d142cc155b545020321d12edb74a432a645ad9111e42001db8e84c63488d591c721e42001ceda878431aa45b19121c0210b843ceda86a3a458e9111a0212ba87ced842e2a45959111842131ceda878431aa45b191116d40001db94e8414c685924141640140c63db8e84298d5aebb114901850a3db4e80a98c5aeb111405db94e8410ca74c685924101405cf0da8a794411d285b1210140595da40e90ac74a11d8dc501405850b40c7dae88531db2a9014050dcea7a985411a14db1a5014050b84c741cfa88474db6c9012841a92a7d94e40e9885b5b111211d9b4e4812ca34c4c5914101211cf2d84a3b481152c5b22101211b5d880e52ac34b1158d4501211a92b40c3d8e4c53159629012112dcea385a9411314dae25012112ba8c341cf84c454db549010c1d5b8e08530634c0d59145010c1cf314063b885052d5b229010c1b9d484e127034b5058d41010c1a9278503d4e0d53059621010c131ce6341a9850354dad49010c127a90385cf40d414db625010541cf30db9484129685adb110f680001db96c6214468d924940e40160e85db8c62688d5b5d710d201830a5db6c60a88cdaeb710c09db96c6210ea94468d924900c09cd0fa6a996211d08db12500c0997da20c70ae94231d91a900c09830b60e9dac68d11d96c500c090fcca9a783611a345b1a100c090b82e961cda68c745b6c100b081a72a9d96c20e888db5b710a21d9b6c2612ea5444cd914900a21cd2f82a5b661150cdb22500a21b7d860c32ae5433158e2900a21a72b60e5d8c2cd115954500a212fcca583a76113345ae2100a212ba6e561cd82cc545b54100941d7b8c0633085442d5922900941cd316085b8630d0d5b14500941b9d662c129054350d8d4900941a7298305d6c0d510d96250094131cc8561a7830b545ad410094129a70583cd60d4345b621008681cd30fb966212868dadb7107fe0000001db975634458d11507fe000000000000234408d10f07680015db96c6214468d9249307680014c621db962c68db6db3076800000000c620046889248e06d40017db94e8414c6859241306d40016e841db946c685b6d1306d400000000e8400c6809240e0642175db8e84c63488d591c710642000000e84c62088d091c6d0640000000e84c62088d091c6c0640000000c62e84018d08e38c05b20019db750a43546459211305b200190a43db74ac645b691305b2000000010a42146409210e0524195db70a4c61508cd8e37105240000010a4c60108c88e36d05200000030a4c60108c88e36c0520000002c610a4028c891c8c0498197db50a2e81518c58e31104980000010a2e80118c08e30d04900000050a2e80118c08e30c0490000004e810a20a8c091c0c040e1db9750eca87634458d111040e0000010eca86234408d10d04080000c6210ea8046889248b0408000020c70ae80231891a8b04040000e8410ca60c6809240b0404000040e90ac60a1188dc4b040200010a42ec86146409210b04020000430ae8c6111189234b038e001bd9752a875c44591113038e001b2a87d974ec445b5113038e000000012a861c4409110e03181b5d972a8c215888d91b7103180000012a8c201888891b6d03080000072a8c201888891b6c0308000006c212a8038888e48c02a41b7d952a6e415988591b1102a40000012a6e401988091b0d02840000092a6e401988091b0c0284000008e412a60b8808e40c02321d9b752eca43626458d91102320000012eca42226408d90d02200000c2612ea4044c89148b0220000060c32ae4033108e28b02100000e4812ca20c4c09140b0210000080e52ac20b1108d44b020200012a86ec421c4409110b02020000872ae4c2191109134b01c21b9d752870435a8459191101c20000012870421a8409190d018200000b2870421a8409190c018200000b043286138408e10c01541d7b9530c841616858db11015400000130c840216808db0d01400000c0633084042d09228b0140000062c12904035088d48b0110000104a32c80142c09220b01100000a30528c0131088e24b0104000128a70c401c2809120b01040000a72904c01a10891a4b00e81d5b9730e6216068d8db7100e800000130e620206888db6d00c00000e08530620c0d09144b00c0000084e127020b5008d40b00a0000102a52e60140c89224b00a00000a50326e0133008e20b0088000126a90e201c0889124b00880000a92702e01a30091a0b007e001db97530ed634458d113007e001d30edb9752b445ad113007e0000000130ec234408d10e007e000000000000034400d10a006800000d30e620206888db6c006800000c62130e046889248c0068000000000620006880db69005400000f30c840216808db0c005400000e84130c0c6809240c0054000000000840016800db090042000130ec8642234408d10b00420000ed308462210d08d34b0042000000008642034400d1080042000000008462010d00d3480040000000008462010d00d3470040000000006284002d00da6700320000112eca42226408d90c0032000010a432ec146409210c0032000000000a42026400d909002400012f0ca640232808d20b002400010d2ea460220c88da4b002400000000a640032800d208002400000000a460020c80da48002000000002a460020c80da4700200000000260a4004c80d367001800012d0ea820230888d24b001800010f2ca280222c08da0b001800000000a820030880d248001800000000a280022c00da08001000000004a280022c00da0700100000000480a2014c00d307000e0000130eca86234408d10c000e000012a870ec1c4409110c000e000000000a86034400d109000e0000000000000044001106000800000006a820030880d24700080000000620a8006880db6700080000000000200008801245000400000008a640032800d20700040000000840a6016800db070004000000000040002800120500020000000a8642034400d10700020000000a4286026400d907000200000000004200440011050002000000000000000400010300000000000004200044001104000000000000040200280012040000000000000240004080112400000000000002040008801244000000000000004200210012240000000000000024000500114400000000000000000004000102000000000000000000008001220000000000000000000000000100000000000000000000000000
def colorSwaps : Nat := 0x12491482291288
def shapeTemplates : Nat := 0x3e780060000000edcbaf8e2834000372ea61dbc39014000edcba9876e0e49300032ea1d950f43921b0edcba87654390e594f72ea61d90c8443989200000000000010d80140000000261d841680c0000008765430e5b04c0000261d950c296e4b000098764321025c148000000000000094004000000000543021182c000000010c840648120000000543210092928000000000000022003000000000021006902800000000084000a64900000000000000200080000000000000042090000000000000008004000000000000000000
def directTargets : Nat := 0xf9e7cefe57f23f8ffc77e39f1bf4dfa5fd27e5bf2cf963ca7e51f27f8efc75e33f1978bfc5de2df15f88fc3fe1df0e7563a75d32e9774afa47d1fe8ef473a37c9be4bf24f8b7c59e2c714f8a3c4fe1df0eb867c32e17f0bb85bc2be11f07f83bc1ce0dec6f617b0ad4dea4f525a7bd3d69cf4e3a70d35e9ab4b7a3bd1ce8df457a2ad13e89b447a1fd0ee8733b9900c706373125872c3861bb0c585ec2e616f077839c1be0af055827c13609704781fc0ee072c295f4af25772a31514a845412a014fca7c53d29d14e4a705372935496a4a524a91d48ca3d51e28ed474a3951c28dd46ca35519a8c9462a2f51728b7457a2ad152877439a1c50de86b434a15d0aa84f426a12d09284741fa0ed0728373fb9fccfde7d73ea9f3cf9a7cb3e39efcf767b931b985cc2a613303980cc025f72f997c4bde5d72ea974cba25cf2e6972cb8e5c32e096fcb765b929b949ca4a4f727a93cc9de4e7272938c9c24df26e935c9aa4cf266932c98e4c525f92f49764b925b91dc8e646f22b915489e44d225911c87e43b21c3e117d8bd65e32f115e8ab64011fb0fac7ce3e61cc0e247103851bd0de06ec3721b58da86ce3661b28d906c63621ad8d5c6a634b1a18d0867633719b0ccc66430c14c0a404f427613a09c84dc25b12989484a224f11d88dc46c23311908c445e22e11688ac44622210f887443821b10d084841c20c10588283d41e80f307683b21d60ea87503a41ce0e6072c3321950c9063831818b0c505a82d01660ad05642ac1550aa054829c14c0a584ec18e0bf05d82a414a0a3050827413608a041020410007e03e01ec0d406603281880c206002f01740b805b02d01480a204e026012c094049022810c08404101c80e006a03301900a004a023011008403201800b8054026012008804001c00d004001800a0040018008002000
def canonSelectors : Nat := 0x19bcd6673398cce633197cce633197cc65f2f96cce633197cc65f2f96cc65f2f96cbe5b2d95ca64f2790c9e43218ac9e43218ac862b1583c9e47258dc96371f88c96371f88c7e231382c9e4b238dc963f1b88c963f1b88c7e271182c86371b8bc7e331986c7e331986c761f0f81c9e4b258fc8e371b88c963f1f89c6e231182c86371f8cc6e2f1986c7e331d87c661b0f81c863f1b8cc6e331786c7e3b1987c661f0d81c56231186c461b0d84c4e1f0f85c3e170b80c9e4b258fc963f1f89c8e371b88c6e231182c86371f8cc7e331d87c6e2f1986c661b0f81c863f1b8cc7e3b1987c6e331786c661f0d81c56231186c4e1f0f85c461b0d84c3e170b80c863f1f8ec6e331987c6e331987c5e1b0d81c56231387c461b0f85c461b0f85c36130b80c56271187c461f0d85c461f0d85c36170980c1e0b0581c16070380c16070380c0e03017fffffffffffffffffffffffffffffffffff7afffffffffffffffffffffffffffffffefb79fffffffffffffffffffffffffffffdf7ff79fffffffffffffffffffffffffffbf5f2f978fffffffffffffffffffffffff7dfffffff79ffffffffffffffffffffffefd7cffffef978ffffffffffffffffffffdfbff7cffdf3ff78ffffffffffffffffffbedf2f97bbe5eef777ffffffffffffffff7dffffffffffffffff79fffffffffffffefd7cfffffffffffffef978fffffffffffdfbff7cfffffffffffdf3ff78fffffffffbedf2f97bfffffffffbe5eef777fffffff7efffffff7cfffffff7cfffffff78ffffefb7cffffef97bffffef97bffffef777ffdf7ff7cffdf3ff7bffdf3ff7bffdefff77bd5e6f378bcde2f177bcde2f177bc5deef76badd2e971ba5c6e36bba5c6e36bb8daed764ba5cae76eb9dbae169b9dbae169b85a6d563ba5cee56eb9dc2dd69b9dc2dd69b85aad363b8dbadd6cb85b6db67b85b6db67b7da2d162ba5cee770b95badd69b9dc2e16ab75a6d363b8dbae16db75b2db67b85b6df68b6d9ed162b8dc2dd6db75b6d967b85bedb68b6da2cf62b5da6d367b4d9ecf65b55a2d166b459acd61ba5cee770b9dc2e16ab95badd69b75a6d363b8dbae16db85b6df68b75b2db67b6d9ed162b8dc2dd6db85bedb68b75b6d967b6da2cf62b5da6d367b55a2d166b4d9ecf65b459acd61b8dc2e16fb75b6db68b75b6db68b659ecf62b5da6d568b4d9ed166b4d9ed166b3d96cd61b5daad368b4da2cf66b4da2cf66b3d9acb61b258ec762b1d8ac561b1d8ac561b1586c360afd7abd5baf56eb751af56ebb58aed62b550af576b758aed6ab150add62b153ad55aad4daf576bb5aadd62b150add62b556ac54ead4dadd6ab156ac55aa74da8d42a14da85369b49af56ebb58aed62b550add46b550ad542b34eaed6ab556ae55eaf4fac542ad4dabd3eab4baed6ab957ad55aaf4fac542af4fab536ab4bad566af55abd56a54ca853a9f4ba7d2e9948af576b758aed6ab150aed6ab556ae55eaf4fadd6aa350ad566a14eac55aa14dabd569f4baed72b557ad55ead4fad55eb355abd4aab4cac55ea14fab5569b4ba853e9d4ba7d329748add62b153ad55aad4dac542ad4dabd3eab4bac55aa14dabd569f4ba9d369b49a95329948ad55eaf52acd56ab4cab53eab4caad32a94aab5569f4caad52994aa6d2e9748a652a9547af576bb5aadd62b150aed6ab957ad55aaf4faed72b557ad55ead4fad55eaf52acd56ab4cadd6ab559a8d42a14eac55aaf55a85369f4bac55ead55a853e9b4ba853e9f4ca752e9748add62b556ac54ead4dac542af4fab536ab4bad55eb355abd4aab4cab53eab4caad32a94aac55aaf55a85369f4ba9d36a54ca6d269948ab556ab54a7d32994aa6d2e994aa5d229547add6ab156ac55aa74dad566af55abd56a54cac55ea14fab5569b4bab5569f4caad52994aac55ead55a853e9b4bab556ab54a7d32994aa9d4a9b4ca6d329348a6d32974aa5d2a9147a8d42a14da85369b49a853a9f4ba7d2e9948a853e9d4ba7d329748a6d2e9748a652a9547a853e9f4ca752e9748a6d2e994aa5d229547a6d32974aa5d2a9147a4d229147a451e8f46ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff45fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8943fffffffffffffe8742fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd13ff43fffffffffffffffffffffffffffffd0fff42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0d02813dfffffffffa04fa7f3cfffffffffa04fe7d3cfffffffff9ecf2793bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44fffffff43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43fffffff42ffffffffffffffffffffffffffffffffffffffffe8340ffffe813dffffe813effffe7f3cffffffffffffffffffffffffffffffffffffffffe813fffffe7d3cffffe7b3cffffe793bffffffffffffffffffffd07ff40ffd03ff3dffffffffffffffffffffd03ff3effcffff3cffffffffffffffffffffd03ff3fffcfbff3cffffffffffffffffffffcf7ff3cffcf3ff3b9d4e673369ccda6d319ccde71349c4d26b309cce26f349c4d669309b4d269329acce672f9cce271359bcd269309b4d26b339a4ca672f9b4d669339a4ce652f98cc2612f984be5f2effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff96cb2592b964ae572affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94c8e4f2193c864b1f9448a4d2093482491effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e472193c96431fffffffffffffffffff9449a452093492411effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ec5e2f0f8d44e270c8e4562d0e8cc46250b8e45a2b0e8cc4a230b8dc52290d8c442210affffffffffffffffffffffffffffffffffffffffffffffffffffff94c9e4f2591c86431fffffffffffffffffffffffffffffffffffffffffffffffffffffff9449a4d2491482411effffffffffffffffffffffffffffffffffff8ec5e35138bc3e270c8e45633118b43a250bffffffffffffffffffffffffffffffffffff8e45a33128ac3a230b8dc5231108a436210affffffffffffffffff8ec6a2f138bc4e1f0cffffffffffffffffff8e4662b118b44a1d0bffffffffffffffffff8e4662d128ac461d0bffffffffffffffffff8dc6229108a4421b0a84c160aff82bfdfef98440a08fd823f5fcf88441204fd823f9faf883c0602fb81bf1f8f78441208fe813f5faf883c0606fc80bedf8f783c0e02fc80bf1f6f78340200fa803e9f4f6ffffffffffffffff2dffffffffffffffff2cffffffffffffffff2cffffffffffffffff2bffffffffffffffff2cffffffffffffffff2bffffffffffffffff2bffffffffffffffff2afffffffffffffe5328fffffffffffffe4722fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4f26fffffffffffffe4320fffffffffffffe4b24fffffffffffffe3f1efffffffffffca7ff28fffffffffffc9fff26fffffffffffc8fff22fffffffffffc87ff20fffffffffffc9fff26fffffffffffc97ff24fffffffffffc87ff20fffffffffffc7fff1efffffffff8ec72391bfffffffff8bc562d14fffffffff8bc5a2b14fffffffff87c3a1d0dfffffffff8d4663318fffffffff89c462510fffffffff89c4a2310fffffffff8642e170afffffff29fffffff28fffffff27fffffff26fffffff27fffffff26fffffff25fffffff24fffffff23fffffff22fffffff21fffffff20fffffff21fffffff20fffffff1ffffffff1effffe3b1cffffe391bffffe2f15ffffe2d14ffffe3519ffffe3318ffffe2711ffffe2510ffffe2f16ffffe2b14ffffe1f0effffe1d0dffffe2712ffffe2310ffffe190bffffe170affc77ff1cffc73ff1bffc6bff19ffc67ff18ffc5fff15ffc5bff14ffc4fff11ffc4bff10ffc5fff16ffc57ff14ffc4fff12ffc47ff10ffc3fff0effc3bff0dffc33ff0bffc2fff0a84c2211078441e0f0682c0a090182406070082c1205018240e03007fbf5fafb7f3f1f8fa82c1209038140603007fbf5fcfc7ebedf8fa7fbf9fafc7ebf1f6fa7cbe1f0f77c3ddeef67abd1e8f17a3c5e2ec7a3c9e6ef79bbde0eb7a3cde4ef79bc1deeb78bbddeed783b9dcea7a3cde6f0793bddeeb78bbde0ee77bb5dcea78bc1deee77bb9daea763add6ea75ba9d4e974385cedd73b75c8d670b79c0d970365bed373b81cadb73371c6d56eb65b6d76e361b4d273b81ccdc72b6dc6d56eb65b8d86db5db4d27237dc6da71b69c4d46b34daad26ab49a8d17439dc2dd73b91bad673b95c0db7338db8d570b81bcd97037db2d36eb6db2d76e369b0d273b99c0dc72b8db6d57238dbeda71b89b4d46eb71b2d86db69aed26b355a6d26ab51a4d1683359ac367b2592be66b2996c1663158ebc66b2d94c16631d8abc61b0582bf6130180ba67b3198c26732190bd64b158ec0643118cbb64b1d8ac06431988bb5f2f178ba5eaed76b97439dcee470b75bad673b95cce37036db8d573b99cae370371b6d57238dc6e26fb69b4d470b81c0df6f365b2d36eb6db8da6cb5db0d26eb71b6da6cb61aed26b355aad469b49a4d1683359ec966b0d92be66b2998c565b058ebc67b319cc86630990bd64b1590c463b018cbb66b2d98c7653058abc61b0584c060afd80ba64b1d90c662b0188bb5f2f17abb5e2e976b96833d9ac966b2586be67b3998c86632184bd66b3194c565b1d82bc64b218ac463b1980bb66b3196c76531582bc64b218ec662b1180bb61b0982c060b017eba5f2f578bb5e2ed74b95c2dd6eb45bad168af5bad56cb25b2c966ae5bad96ab25b2cd64ae5a2c964b059ac562ad5bad96cb35aac964ae5a2c966b1592c162ad5a2cd64b1592c560ad57ab95cad572b55aacfffffffffffffffffffffffffffffffffea5fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe89fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe86fffffffffffffffffffffffffffffffffe84fffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffd52a2ffffd447cfffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffd4497ffffd2e77fffffffffffffffffffffffffffffffd4c8effffffffffffffffffffffd509fffffd427bfffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd3e91ffffd2a74ffffffffffffffffffffffffea6ffffffe8effffffffffffffffffffffd50a1ffffd3e7bffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd3e95ffffd2274ffffffffffffffffffffffd549bffffd3688ffffffffffffffffffffffd469affffd3479ffffffffffffffffffffffd4898ffffd3085ffffffffffffffffffffffd0682ffffd0472fffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffffe8cfffffffffffaa7fea2fffffffffffa8bfe7cfffffffffffa8bfe97fffffffffffa5ffe77fffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffffffa7bfe8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffffffa7ffe91fffffffffffa57fe74fffffffffffffffea6fffffffffffffffe8efffffffffffffffe9efffffffffffffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bfffffffffffa7ffe95fffffffffffa47fe74fffffffffffaabfe9bfffffffffffa6ffe88fffffffffffa93fe98fffffffffffa63fe85fffffffffffa8ffe9afffffffffffa6bfe79fffffffffffa0ffe82fffffffffffa0bfe72fffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd4497ffffd2e77fffffffffffa8bfe97fffffffffffa5ffe7752a3d1e89479f1187747a30f877449dcee6efffffffffffffffffffffffffff5526d3688ffffffffffffffffff5327942954da052c76fffffffff532853c95fffffffff4da59027647a351a86471ed16744722cf674441d8ec6dffffffeaaffffffe9bffffffe9bffffffe88ffffd4c9bffffd3c81ffffd4296ffffd2a76ffa9bfe9bffa87fe96ffa7bfe81ffa57fe7647a391c88469ed167646a2cf676431d0e86d54aa150a35428d4e995429d469951a6532875127d429a4fa0d3a8050a7540944d2012875512853e9a50a813a944fa7506804d25100753e1ecf6793d9e0f4713d9e8f0713c9c4e26bfffffffffffffffffffffffffffffffffe8ffffffffffffffffffffffffffffffffd4c8efffffffffffffffffffffffffffffa9bfe8efffffffffffffffffffffffffff5526d3688fffffffffffffffffffffffffff54a89447cfffffffffffffffffffffffffff5427d427bfffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff51a693479fffffffffffffffffffffffffffffffffe8cfffffffffffffffffffffffffffffffd3c8bfffffffffffffffffffffffffffffa7bfe8bfffffffffffffffffffffffffff522613085fffffffffffffffffffffffffff5125d2e77fffffffffffffffffffffffffff4fa452a74fffffffffffffffffffffffffff4fa552274fffffffffffffffffffffffffff41a090472fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd509fffffd427bfffffffffffffffffffffffffffffa7bfe8bffffffffffffffffff5327942954da052c76fffffffffffffffffffffffffff5427d427bffffffffffffffffff55291468351a0d4078fffffffffffffffffffffffffff53a753a7affffffffffffffffff4da6134824ca012871ffffffffffffffffffffffffe9effffffe8bffffffffffffffffffffffd4e9dffffd3a7affffffffffffffffffffaaffe9cffa73fe8affffffffffffffffff4f2713a934c1f92073ffffffffffffffffff53279368150a552c76ffffffffffffffffff4da6132804d2092871ffffffffffffffffff4f271307e4ea4d2073ffffffffffffffffff409f9007d401f4fe6ffffffffffffffffffffffffffffffffffe8dfffffffffffffffffffffffffffffffd3c8bfffffffffffaa3fe9ffffffffffffa87fe7bfffffffff532853c95fffffffff4da590276fffffffffffffffffffffffffff542853e7bfffffffffffffffffffffffffff53a753a7afffffffff5528d4883fffffffff51a810678fffffffff4da693082fffffffff4ca510071fffffffffffffffe9efffffffffffffffe8bfffffffffffffd569cfffffffffffffd388afffffffffffa9ffe9dfffffffffffa77fe7afffffffff4f2753893fffffffff4c240fc73fffffffff5326d3c81fffffffff50a592a76fffffffff4f261387efffffffff4ea412673fffffffff4da653080fffffffff4d2510471fffffffff40a00fc7dfffffffff401fcfa6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e91ffffd2a74fffffffffffa7ffe91fffffffffffa57fe7447a351a86471ed16744722cf674441d8ec6dfffffffffffffffffffffffffff51a693479ffffffffffffffffff4da6134824ca012871fffffffff4da693082fffffffff4ca51007144a190c84441e50a7244214f272439d4ea6bffffffea4ffffffe98ffffffe98ffffffe85ffffd3c98ffffd387effffd3a90ffffd2673ffa7bfe98ffa77fe90ffa73fe7effa4ffe734622d1685459e9147345a28f473429cce66c5127d3e8350a693a8050a7534805025128754ba452a824aa09267d4b241287f4a1fd24704ba5522824b251207f4aa4d047d4a248fe703b9d0e8723b1c4e66f3b1cce26f3a9c0e06afffffffffffffffffffffffffffffffffe8fffffffffffffffffffffffffea6ffffffe8efffffffffffffffea6fffffffffffffffe8effffffeaaffffffe9bffffffe9bffffffe88fffffffffffffffffffffffffffffffffe8cffffffffffffffffffffffffe9effffffe8bfffffffffffffffe9efffffffffffffffe8bffffffea4ffffffe98ffffffe98ffffffe85ffffffea9ffffffea2ffffffea2ffffffe7cffffffea8ffffffe9fffffffea1ffffffe7bffffffea8ffffffea1ffffffe9fffffffe7bffffffea3ffffffe9affffffe9affffffe79ffffffea2ffffffe97ffffffe97ffffffe77ffffffe9fffffffe91ffffffe95ffffffe74ffffffe9fffffffe95ffffffe91ffffffe74ffffffe83ffffffe82ffffffe82ffffffe72fffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffd50a1ffffd3e7bfffffffffffffffe9efffffffffffffffe8bffffd4c9bffffd3c81ffffd4296ffffd2a76fffffffffffffffffffffffffffffffd3c8bffffffffffffffffffffffd4e9dffffd3a7afffffffffffffd569cfffffffffffffd388affffd3c98ffffd387effffd3a90ffffd2673ffffffea8ffffffe9fffffffea1ffffffe7bffffd54a3ffffd4883ffffd46a0ffffd0678ffffffea7ffffffe9dffffffe9dffffffe7affffd3699ffffd3080ffffd3494ffffd0471ffffd4ca1ffffd3c95ffffd3696ffffd0276ffffd369affffd3082ffffd3294ffffd0071ffffd3c9dffffd3893ffffd3090ffffcfc73ffffd0280ffffcfc7dffffd007fffffcfa6ffffffffffffffffffffffffffffffffffe8dffffffffffffffffffffffffe9effffffe8bfffffffffffaa3fea1fffffffffffa7ffe7bffa9bfe9bffa87fe96ffa7bfe81ffa57fe76fffffffffffffffffffffffffffffa7bfe8bffffffffffffffffffffaaffe9cffa73fe8afffffffffffa9ffe9dfffffffffffa77fe7affa7bfe98ffa77fe90ffa73fe7effa4ffe73ffffffea8ffffffea1ffffffe9fffffffe7bffffffea7ffffffe9dffffffe9dffffffe7affaabfea3ffa8ffea0ffa93fe83ffa0ffe78ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe71ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe76ffa7bfe9dffa63fe90ffa73fe93ff9fbfe73ffa6ffe9affa67fe94ffa63fe82ffa03fe71ffa07fe80ffa03fe7fff9fbfe7dff9f7fe6ffffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd3e95ffffd2274fffffffffffa7ffe95fffffffffffa47fe7447a391c88469ed167646a2cf676431d0e86dfffffffffffffffffffffffffff522613085ffffffffffffffffff4f2713a934c1f92073fffffffff4f2753893fffffffff4c240fc734622d1685459e9147345a28f473429cce66cffffffea3ffffffe9affffffe9affffffe79ffffd3699ffffd3080ffffd3494ffffd0471ffa6ffe99ffa6bfe94ffa63fe80ffa0bfe7144a211087431e50a7543214f275421c8e46b5128542a04fa693a944fa75349441a0100754ba552c9448a09207f4aa4d2892411f4fe704ba592a944aa51269248a41047f411fcfa703b9d8ec753a1c4e6703a1cce270391bcde6afffffffffffffffffffffffffffffffffe89ffffffffffffffffffffffd549bffffd3688fffffffffffaabfe9bfffffffffffa6ffe8854aa150a35428d4e995429d469951a653287fffffffffffffffffffffffffff5125d2e77ffffffffffffffffff53279368150a552c76fffffffff5326d3c81fffffffff50a592a765127d3e8350a693a8050a753480502512875ffffffea2ffffffe97ffffffe97ffffffe77ffffd4ca1ffffd3c95ffffd3696ffffd0276ffa9bfea1ffa6ffe96ffa7bfe95ffa07fe765128542a04fa693a944fa75349441a01007552a3d1e7c47a25187747a3112773e1dcee6e47a351c7b46a1916744722d10763d9d0ec6d47a391a7b47221167646a2d0c743d9d8e86d3e1ecf6783d9e4f4713d9e8f2713c1c4e26bfffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd469affffd3479fffffffffffa93fe98fffffffffffa63fe855127d429a4fa0d3a8050a7540944d2012875fffffffffffffffffffffffffff4fa452a74ffffffffffffffffff4da6132804d2092871fffffffff4f261387efffffffff4ea4126734ba452a824aa09267d4b241287f4a1fd2470ffffffe9fffffffe91ffffffe95ffffffe74ffffd369affffd3082ffffd3294ffffd0071ffa7bfe9dffa63fe90ffa73fe93ff9fbfe734ba552c9448a09207f4aa4d2892411f4fe7047a351c7b46a1916744722d10763d9d0ec6d44a191079432110a72442150e753c9c8ea6b4622d167a45a15147345a290a733d1cce66c3b9d0ec713a1c8e66f3b1ccea70389bce06afffffffffffffffffffffffffffffffffe86ffffffffffffffffffffffd4898ffffd3085fffffffffffa8ffe9afffffffffffa6bfe79512853e9a50a813a944fa7506804d2510075fffffffffffffffffffffffffff4fa552274ffffffffffffffffff4f271307e4ea4d2073fffffffff4da653080fffffffff4d25104714ba5522824b251207f4aa4d047d4a248fe70ffffffe9fffffffe95ffffffe91ffffffe74ffffd3c9dffffd3893ffffd3090ffffcfc73ffa6ffe9affa67fe94ffa63fe82ffa03fe714ba592a944aa51269248a41047f411fcfa7047a391a7b47221167646a2d0c743d9d8e86d4622d167a45a15147345a290a733d1cce66c44a210c794421d0a754321508723c9d4e46b3b9d8e8713b1d4e6703a1cce46f389c0de6afffffffffffffffffffffffffffffffffe84ffffffffffffffffffffffd0682ffffd0472fffffffffffa0ffe82fffffffffffa0bfe723e1ecf6793d9e0f4713d9e8f0713c9c4e26bfffffffffffffffffffffffffff41a090472ffffffffffffffffff409f9007d401f4fe6ffffffffff40a00fc7dfffffffff401fcfa6f3b9d0e8723b1c4e66f3b1cce26f3a9c0e06affffffe83ffffffe82ffffffe82ffffffe72ffffd0280ffffcfc7dffffd007fffffcfa6fffa07fe80ffa03fe7fff9fbfe7dff9f7fe6f3b9d8ec753a1c4e6703a1cce270391bcde6a3e1ecf6783d9e4f4713d9e8f2713c1c4e26b3b9d0ec713a1c8e66f3b1ccea70389bce06a3b9d8e8713b1d4e6703a1cce46f389c0de6a371b4da6b369acd86a369b0d66a359a8d4693419ccc6632998ca6532198ca6532194c86431988c2612f184bc5e2c984be602e180b85d2c184c05f2e180ba5c2c178b85c2d174b65b2b984c0602e97cb85c2c178b85d2d970b45b2b978ba5c2d970b65a2b964b0582b960ae572b7fffffffffffffff29fffffffffffffe55297ffffffffffcabff297ffffffff954a85428fffffff2afffffff297fffe552a7fffe5428ffcabff2a7fca9ff2894ca45228948a2512813c9c4e25938964b23138984d24934924a229389a4c2493494492292c9249239289048221389a4d2513092492292c924a241248e482212c9449241249047221188a4522114884421ffffffffffffffffffffffffffffffffff217fffffffffffffffffffffe41207fffe401ffffffffffffc83ff207ffffffffffc81ff1f8e06e371a8dc6836198dc6c34198d46633197ffffffffffffffffffffffffff90480401fffffffffffffffffff8f8763d1d0f4743c1cfffffffff8f87a3b1d7ffffffff8f4783a1c8c45c2e160c0562d148c05a2b148bc542a147ffffff20fffffff207ffffff207ffffff1fffffe3e1effffe3b1d7fffe3d1e7fffe3a1cffc7dff1effc7bff1e7fc77ff1d7fc75ff1c8c46030178b8562d150b85a2b150b05229140e06e371a0dc6a36198dc6c35198d06633190c45c30158b8582d148c05a2f150ac522a140c4602e158c05e2d150b85a2c148ac54291409c4c26120984825118984a2411890462311084401f0f8783e1e0f074381b0d86436190d060361a0c86032180c05fffffff857ffff0b053fe16ff8502a140a04c241108838220f080342210078341c0d06830160a0482411ff0381c0c07030180a04018080200
end Sparse128Quarter

namespace Sparse128Quarter

def field (z off span : Nat) : Nat := (z >>> off) &&& (2^span - 1)
def packedEntry (tab k width : Nat) : Nat := field tab (k*width) width

def colorTemplate (j : ℕ) : ℕ :=
  let k := packedEntry colorKeys j 12
  let v := packedEntry colorSkeletons (k >>> 3) 104
  field v 0 23 ||| (packedEntry colorSwaps (k%8) 9 <<< 23) ||| (v >>> 23 <<< 32)

def colorWord : List (Fin 3) → Nat
  | [] => 0
  | c::cs => 1+c.val+3*colorWord cs

def colorList (shape : Nat) : List (Fin 3) :=
  List.replicate (field shape 0 3) 0 ++ List.replicate (field shape 3 3) 1 ++
    List.replicate (field shape 6 3) 2

def spreadMask (dense n gather : Nat) : Nat :=
  (List.range n).foldl (fun u i =>
    if dense.testBit i then u ||| (1 <<< (field gather (4*i) 4)) else u) 0

/-- 0..7996: first order by n, then by a, then b, where a≥ b≥ c≥ 0;
within each block compress the intercolor edges by increasing triangular bit. -/
def decodeDense (idx : Nat) : Pattern :=
  let sid := ((List.range 23).reverse.find? fun i =>
    field (packedEntry shapeTemplates i 74) 13 13 ≤ idx).getD 0
  let sh := packedEntry shapeTemplates sid 74
  ⟨colorList sh, spreadMask (idx - field sh 13 13) (field sh 9 4) (sh >>> 26)⟩

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
  (hproper : ∀ u v, adj u v → color u ≠ color v)
  (hfree : ∀ u v z, adj u v → adj u z → adj v z → False)

end Sparse128Quarter

namespace Sparse128Quarter

/-- Additive sparse expressions. Sorting can use any computable comparison;
its only needed correctness property below is preservation of the multiset. -/
abbrev Lin (α : Type) := List (α × ℤ)
def linVal (x : α → ℚ) (e : Lin α) : ℚ := (e.map (fun p => (p.2:ℚ)*x p.1)).sum
@[simp] theorem linVal_nil (x : α → ℚ) : linVal x [] = 0 := rfl
@[simp] theorem linVal_cons (x : α → ℚ) (v : α×ℤ) (e : Lin α) :
    linVal x (v::e) = (v.2:ℚ)*x v.1 + linVal x e := rfl
@[simp] theorem linVal_append (x : α → ℚ) (e q : Lin α) :
    linVal x (e++q) = linVal x e + linVal x q := by simp [linVal]
def joinFirst [DecidableEq α] (v : α×ℤ) : Lin α → Lin α
  | [] => if v.2 = 0 then [] else [v]
  | u::us => if v.1 = u.1 then let k := v.2+u.2
                               if k = 0 then us else (u.1,k)::us
               else if v.2=0 then u::us else v::u::us

theorem linVal_joinFirst [DecidableEq α] (x : α → ℚ) (v : α×ℤ) (e : Lin α) :
    linVal x (joinFirst v e) = (v.2:ℚ)*x v.1 + linVal x e := by
  rcases v with ⟨i,k⟩
  cases e with
  | nil => by_cases h : k=0 <;> simp [joinFirst,h]
  | cons u us =>
    rcases u with ⟨j,l⟩
    by_cases h : i=j
    · subst j
      by_cases hl : k+l=0
      · have hk : k = -l := by omega
        simp [joinFirst,hk]
      · simp [joinFirst,hl,add_mul]; ring
    · by_cases hk : k=0 <;> simp [joinFirst,h,hk]

def compress [DecidableEq α] (lt : α → α → Bool) (e : Lin α) : Lin α :=
  (e.mergeSort (fun x y => lt x.1 y.1)).foldr joinFirst []

end Sparse128Quarter

namespace Sparse128Quarter.Data
private def colorTable : Array (List (Fin 3)) := #[[],[0],[0,0],[0,0,0],[0,0,0,0],[0,0,0,0,0],[0,0,0,0,1],[0,0,0,1],[0,0,0,1,1],[0,0,0,1,2],[0,0,1],[0,0,1,1],[0,0,1,1,2],[0,0,1,1,2,2],[0,0,1,2],[0,0,2],[0,1],[0,1,1],[0,1,1,2,2,2],[0,1,2],[0,1,2,2],[0,1,2,2,2,2],[0,2],[0,2,2],[1],[1,1],[1,1,1,2,2,2],[1,1,2],[1,1,2,2],[1,1,2,2,2,2],[1,2],[1,2,2],[1,2,2,2],[2],[2,2]]
private def patternTable : Nat := 0x11001e8800b4400522001d1000c8800542030210101080408401c4200c210051080208400c42004210011080068400242000a000170000380000c00001f0006f0038780193c00c1e0058f0028780133c0091e0044f00207800f3c0071e0034f00167800a3c0049e001cf000c780053c0005d09bce845e74225380079c001ce000c70003380009c0000d8006686bc3401419003cc80166400a32003990018c800a601c0300d0180600c02806012030080180300c01406008030020180080c00286001030006180020c00086000330001180004b80035801c2c00c160058b0028580122c008160038b0014580062c0005508bca001e5000728003540018a000b5000528001940006a000250000a800013000c980054c00226000d30004980014c0002467e121bf090d784867c2433c121370909b3484d92424c1211b4908b248449a417e1209d0904d84825424124920890900924802d24016120026880034001c2000c10005880028400122000810001880001400001e0018e007070032380181c0080e003c7001c3800c1c0050e002470010380001a1c78d0aa86851c3428b1a1450d0a20684de3422f1a1150d0288680ce340221a0078d001c603c0301c5180e20c07006031e3018e180c60c06286031230188180c00c051c6028c30145180a20c0504602803010f180870c0430602163010a180848c04206020630102180800c003c6001c3000c180048c0020600002c00f160070b0030580122c008160000a000c5000428000120f00907104838024188120c0090400481f8240f812078090380481b0240d41206809031048180240901204409020048000200fc1007c0803c0401c0200d81006a08034040188200c01004808022040100200000e00e070060380201c0000c0f006070030300181000c000050000200000c00004005020000083c0041c0020d0010600082c00414002090010400081c0040c002050010200080c0040400201001006008020040080200101000000000
private def probeTypes : Nat := 0x42f2f96000b008465223301191c8000400417298b9845cb02e4214000a0102c96100008005600280092e4f971acb9425c3d280094023f965fc36f8007c02398d1c000e0046731b39719cacce436707339059c6ec8006402278713c6298004c022000100086e62372b1b934dc5c6e1f370c1a000d00838001c02080004008080506fe0200010016804a8005400270092664931c499764ca3261a930ac98e64c2523fc900048012100108047b263d80dec76f6147b2a3d8a5ec18f000780236001b008c657632ab19118c9cc62c63203189d8000c0005402259792c0696464b0b24001200878003c0219888cc606623330c98000c008480024020d8bc6c94300018020792430001804032d819680c8a06480313000000
private def smallQ : Nat := 0xe14f095132289d46b5aea2ec16fc67d36644c974d342b94a465ca522addf2b56a9bd4b4ee715858a12b589a5577b1ca364d9515ec127cd9893c59049e27364ec07b26aa3793551ba9a89ed4d20aca6755692f8c4c94cd6d4a520725290352861649034e1481a40a400ee51f7d728bc14645cd4ca272889139442895f91431689217e7a90a842c83e8ce418a9f2087a99018d647dd6493e66a51f26054f8e0527c37353e08169e30a04f04e0277be653b4b071d84638ea2e74746e163a370a9ccbd24e5434a71f48d38405b1c19f28dc68a26d266a36759a9b243f4d8f71a6b7b8935b3cf1ad9e74d1fdb468a1b5344a5c9a05254caa80a653ea93292989911214c7b8ba6372d231228a9873488c24cba60eb0630531717fc3c8bf3e725f6cb12f9dae97932c8bc99625dbbcd2eaff097414b8b9b6c25c3d852df5cb16d4e34b63cda59edb52cb10495c9bb8ac4d3455df7d2ade2f156bdc8ab4d925599852aad1e9553344a98cbc53e39d291ef31463fb4a30bf44f8e2d2783df13c1ef49e02024ebd31275272936c8a89976ec4cb9d9261d4b1303ab8981d5a4bdaaa25ed3512ea6149741144ba089255c8f12ae474952d444a70ca253828928cc34943de24a185524cd071265f58932faa48f6d12416469206b6890358c4804f223ef4491ec5348f5d4c47aba523b8e111d4c248e953246d1e6233d5a91932588c4d64461b5d2305471179c888b820445427e229bf6913bd28892eca4459e22211cc90e3ac886fc3243722621b4b310b763885b3d2427bd5212deb10901588451a44224022112009084bc882b64c40effe205b59101f35880e70a4053091fe5bb0fba2347dcc7a3ec4c21f59528f979387c72423e20ae1f10568f5a7e87a697c3ca3e21e47650f1d664788a523b8d711dc0788edfd6876e9443b713d1d86ca8ec250874e09a3a4ca21d25848e78f247335ca3959cd1cac790e4a0f4721d6238e0ca1c656a8e276f870d074383cd91c12b88dc6d786e17b436e4ad1b71fa8db41546d84ac36b64d1b54ca8da15586cd59236517d1af9f90d7bcb46a433c34f83e1a7c1e8d352c4698e523459bd19efc50cf3b94666c5c32c2c1194cce8ca40e464badc321f8d190fac8c86d64642f5a31e07518ef270c77618638f4c31bc1918b34e8c56e6462a6ca31421618a10a8c40c7862017c3063fa1812bb0bf94685fca322fdc8617ebc08bcf6145e6bbc2ef8e9176e330bb66285d81a22ebabe175d5e8ba69e45cee9a2e69ba1730790b976d45cab1a2e4e1d1706410b777485b29f22d1c351680090b3a6a859a7c22ca58e15e5888af03c45756c42bab6115c0bf0adfbb856ad8c2b505d15a4128accb5456512a2b03661573c10ab00285580122aafd11552a90a9ddb854ea742a3f69151ca28a7961453c3c429e11214dc2e8a6b1d453461a2995e2148fa90a47bc8522f8a29143e1479048a38c745185fc28b906145c088a263045126cc287d8914254309fe8284f8f2c27a59e13c0cc89dd6784e9c42273aa913932d09bedb84de08a26c96e13448709a0b084d032c264f09131bf289843f84bb8aa25a32212d19089655a44aee6425773112bae30954fd44a95ba254299129b0289466184a085224ebf6126c2b092f35849732224a3fe1244af092153848ea84245ba61221fe890a38848233423f14611dbc488edb84476a0c238d2d11b3f688d953446c7f22363d211a9fd08cd6044662542326ce115d2f08a109444e69222406e111eaa888bfc84444bc21f20e10f8348871aa843492221a34110d0410863f344316f221889a10b58c885746842b34a21547110a72108515e442864a212e35109455083e6d44185cc20ba85104351081a4d440895c2038e60ff3c907f45f83f7bb41fa9d90fc47a87dc1d43e926a1f1ca20f88b107c37b43e071c1ee1f20f612687b06583d76b41eb5090f37168797e983cbee41e455a0f0fb107851543c13dc1dee160eefd50777ea43bacc21dae050ed65f076a6583b4bac1d98a90ec366875c4783acea41d50020e9f308748ef43a42841d12310e6c690734b98399b7a1ccbd20e607707303543981841cadde0e5591071f0b438f7141c6c420e313287187d4388e1c1c2a3a0e14c487089b83810a21befa50df56686f905837ad641b95a50dc9eb06e4d443724741b67220db39086d6604368d1a1b40ba0d9f9306cb7e8364dac1b21190d836a86c170435ec041addbe0d6c0506b5d8435176c1a80a20d39e6868c4383420321a0ec10ce18d06701e433752419ba910cda42866ca54335f8219af9d0cbcc7065bd5832c85a1961e20caa62864316832024c18fe360c4dc28626b48313344188c460c4622861c0b430d8b4185a750c20c2860f6c83074cc1817a60beda105f57c42f9d5217ce950bd6b305dfc682ebb3c17565d0ba9fa85d4c082e7d6c1737860b9afb05cb5b42e44a21700250b7e4e85bddb82dd92216d5120b628b05a36482d043a1680620b3eaa859bff42cd7521648610b224705912342c588a161c850b0795057e4142be9bc15e0190acbae855ee542ac08a154d2e0aa64c854f5282a6f441533450a87e68540de429dfb214e5710a723e85303c42964ba149f460a4fa285246342919fa1480e50a3ce8851c46428da6a14115509f9d284fb51427bc3213db0509e29c84e81b42738741396d609c4bd04d786826bc32134c6509a02e84cd04826566c13245d098a5904bf55825f5ea12f67609752904b9798259da412c7ae0959c884abd38255d5c12aead094f9484a2f2424dbca1256990920e9049074424620412310109139084885a42442c412094908f73c8475fe4239b2411a99208ce348465b8422f03c1176da08a9cd0450eb422439c111db608879504434a822014c10ff4d0874810439b6421b76c10db11086c0a842fb842177cc10b77a085b2f042cde821472c10a3950848a6841749820ba4a10573108294504140c82083dc103ead07ff1f03fd4f41fbf0c0fb97207d4d083e90f41f39120f8f6e07c7b683e34241f170a0f898507c10a83d97981ea1820f4bb907a4ec83cb5581e578c0f1c5507897483c38381e15c40f093a07839483c19181e0c8a0f04e607827283bf2941dd0b20ee451076ea703b08d41d61420eac250752e283a68881d1f940e72220736a70392ae81c85ea0e3cbe07168b038ab641c467a0e1285070936837f5641bf5320dc64506dfde836f9841b60b40da5b106d07703682581b404a0d9aca06cc8a8365af81b24620d81aa06bc1b035d6d81ac9a20d4c1506a591034d1a81a05840cfeba067d64833863419aafc0cb28a06581a8325c64192c3c0c90e60648728322a4418ff0a0c6c760633cd0319c0818c28c0c50ad061e91030de381867540c1756060a7c830376817f38c0bf60a05f26e82f8e2817c1320bd72605e5a902f1cb81787da0bbd5d05dd3f02ee0441727620b90c505c83482e1b2816fb2c0b7ce905bdd102dee8416e49c0b5a6d05ac9282d45241686320b3ce60598c282cb3581658920b2afe058de282c3d64161e0c0afbee057df682bede415f1ec0af1b105763502b3a24158e8c0abb01055a6e82ad2341562a40aac7205556102a94f81544940a9abe054cec82a63c815158c0a89790543d102a105814fd6a0a7e16053446829610814b0820a5615051906828b9081409fc0a02ae04f83d027a6e413b6fc09d9ca04ec248275a1813a1d209be4a04d10482641f41310540987d504afd90253e6812940c09474a04a3a4824f89412761a0938c6049aee824c8c412641c09245504915702414f8120a6c08fc69047dd9023ee7411f6ea08f45e04774e823982411c7aa08cff60466728231a3411855c08b8490450c702272a811349208810e043bf3021df8410ec2a08745a043768821b24810d6020863f5042ed0820fd6810760a0837e2041ac4820940410418c081c95040b6102053841029640814b103fd5101fdf640fb68c07d89503ebca81f31440f8ed407c63d03d16501e63e40f1d6c078eb503bb7e81dc8440ee3bc076f9503b67701db3b40ed80c076be503ad0a81d52580ea424074f4d03a3ab01cfc340e648a072e3603959e81cac040e452c071f95038cfe81c5b540e1a0c07096a0384b481c1aa80e0b940705c903824f01c04440ddb7206e89503731c81b70e80daedc06cc020364d481b09440d673a0694fd034179019f9940cfa2a067b4a033cef019d1240ce7ba06709a033797019b1e80cd7cc066185032fe30193f280c91840639310316d0818b2c40c4db4061a7e030bb901851e80c11020604b202ff9d017f9340bf29a05f3b902f681017ab940bc8c205d09902e6bc8170eb80b82ac05c15502df81016ba380b4f9405a39202d0848167d340b3ce40594fe02ca7e81617b80b0082057fca02b855015ab880abe6c055f3502adcf0156e340aad6c05562902a8268152d980a86b40540dd029afa814cdb80a6304052edd0295e10149bf80a494a0523760290b48147d340a2d22051372028544813b19809c92204e1c2026ac681312880963cc04b1e50258cf012c27809613a04b0210254968129da409432404a1910250ba812811809396c04921102473501238080901cc0480e5023ece811e4a408ec62046fed023512811a74808cc7c04658e023051011777408b4dc045795022ae30113ef4088ffc04444a021900810bb38085d9a042e35020e9b01064f40831ec0413090209708103a64081ab40409ea02020f01006340802e203fc2201fa6880fd1e807e8f203eeb601edbd00f326407959403c22101e08f00f005807734a03af2d01d5bd00ea3e807494c03a00e01c93100e2dc8070de40385dd01c14300de40806ed940374be01b9cf00dbfc406db0c0368ca01b46500d99c406caf403619e01b0b900d790806b5da03598601ac3f00d39640695740344c501a1d900ce4b8066d7a03265a0190bc80c7824061e0c030bf201839300c0a3405fb4a02fce6017cab00bca3405d88402eaf201721b00b652405b17c02d875016b1700b4d18058c7c02c599015e1480ae0a805700402b6fd0156d680aa1f4054d4c02a6a501530300a8e340540ca029fdd014d5d00a6574052ff4029515014a7500a4504051e5c028d4201463700a27640511ec02856a0142a480a10e804fe2c027d06013d00809e23804e70c02735201332e809830804bdec025eca012f348096dc804ad040251ee01278b0092188048fa202459e01203e808f9780471fc0232ba01178e808b4f8044f7c0224fa0111f08087e2404302a02131e0108c48081a0804003401fece00ff66807f92803f9ec01f97500fa5b007bc4803cc5201e4b600f0d880783d403b74a01dad200ec930075c5403ab8c01d0fa00e624807308403964c01c71500db36806ce980363d401afd200d777006b774034f5401a71a00d0e50066fe4032c5201847d00c1f3005fdc802fafa01794600bc6e805bfd402bbac015d9e00acff005613802a85401524200a8330053f3402979a014a2900a44080511680288b201409d009cd7004d4240267d201336600987c804b7e4024d120125b9008d3500460e8022ada01135d00869f00428980212240106ba00801d003f28401e8c400f06200756f003ab1401d33c00e6ea007314803882801c18c00e0c500700900374a801b8d400daf6006a8480338b4019c3c00ce0a00668300325e8018b2400c46d0061e48030018016c5400b619005ad5002d4180163ac00b1820058a8802a6dc01503400a7f20053188028f3801470200a2ad004e9080270680135e2009ad1004ba88025d1401218200901100476500238d801152c00896a0044168021e640103e40081c5003fd7001ebe400f13a0076be003af2801d34400e9940074b9003a4b001c92400e354006e2a003618801acb400d50400657500300a801804800bfaa005e8e002f46801784800bc22005d39002e87001622800b0e40056c5002b55001537400a69400527e00290080143a4009cfc004a8d0024ae8011de80087ba0042d200209c8010114007e4c003efe001f4a800fa180079e4003c41001df7000ee58006fb40037d9001952800ca780064a2003195001899000c4040061ea00308900179b000bca4005d8c002e2a00170d000b864005ac4002bbe00152e800a92800523a0027d50013b08009ca8004d5a00262200130c80096f40044c400221e0010fb00085a800427400210300100a8007b58003be2001c12000dc880066c800323400184d000bc30005cb4002e3c00170d000b1080056f8002b4200156d000a8a800544800298400138600097b00049f800248c00121d00089480044040021e2000fc50007dc8003c38001d3a000e9600072480034c8001a24000d1100067d000324400191a000c46000516800283400133c00099a00049d00022e40010b20008320003dc8001d58000d2200067e0003310001948000bb40005ae0002d08001684000b1a00053600028900013a80009520004a20002510000f880006ea00036e0001b50000d5800068a0003420001888000b8400053400029a00010700006d80003520001a60000c680005a800029a0001470000a300004680001e40000ed00006f00003740001ac0000b900005b00002c400011200008500001b00000a800004c000026000011000005400000c000006000002800000800000400000200000100000080000040000020000008000004000002000000
private def largeQ : Nat := 0x4990cc0ca82b3d4add054ccbf09ff745cd73fc0ea3e276088ab04d9e6d9989b3a3355d34d5a9fde68b8767dcbc6e26de933363b2926166ae5246ca168cc87e58e5990f2745c321b896dce41c32219c8365310c901d0dc2520397589e3be3619a4709579658db10475b1b32e34122e1c33b9c55a138f98a948c2d914677329a26153597446a30dcc88756706d0f645a19e1b60e2b6c2f4fb2c0856b29f830a492921213e474d4c26af901084cb9ca29095d4edbe12634fd5424a1d1d98461b69c9082b7b97610437470c1ee57d8d83d6bfe3107632ef9a0d20176b417bd245782e8a8165059b35f2e0ae050d2c159941ac828ebdced04e79f032098453fb412795e948245908c9046f582ee0849b823c0ffd48ad817fdf28702fa6a0c205dbf77f40b57bb9481543bea302a2c8e9605225f68409c251138137a18cb0266743fa04b8c870409599d5381062c6d90207806e603f9ce94c07e4638d80e5c87f701c4abaee035b4e32405d19b1580b5c91dd0150025fe028ee548404e6e20f80933a3f1011fd1c120212335fc04161d0e807987af700f1e6ba601a931c74033d0bd8804d18f57006f36d5600d5b4544016bd6d8802aaa3bb00526745a007ec4e3400ef78c28018aa9fd002c05e9e
private def denQ : Nat := 0x2540be3ff4a817c7fc9502f8ff1dcd64ffc4a817c7f0ee6b27fc2540be3f0773593fc17d783ff04a817c7c0bebc1ff01dcd64fc05f5e0ff012a05f1c0098967f001312cfc0026259f0007a11fc001312cf0003d08fc000989670001e847c00061a7f0001312cc0003d08f0000c34fc0002625900007a11c0001869f00004e1fc0001312c00003d08c0000c34f0000270fc000061a700001387c000030d3000009c3c00001869000003e7c00000c3400000018c000000310000000240000000400000000400000000
private def denIDs : Nat := 0x2ebaebaebaebaebaebaeb6ebaeb6dbaeb6ebadb6ebaeb6db6db6ebadbaebaeb2ebaabaeaebbaeb6baedbabbaebadb2bb6daa7b6db2db28aebaecae9ae7aebb2baa7b2eaebaeaaa9aa78a8a279a696b9238208208208208208208208208208208208208208208208208208208208208208208208208208208208207e08208208208208208208208208208208208208208208208207e082082082081f82082082082082082082082082082082081f8207e082082082082081f7df81f7e082081f7df82082082081f7e08207e08208208208207df82082081f7df7e07df82082082082081f82081f82082082079f8208207df8208208207e08207df7df7a081f81f8207e07e08208208208207e082082076082082082082081f7df81f7a082081f7e07e07df7df82082082081f82082081f8207df81f81f7a082081f7df7e081e7df82081f7e081f82082081f7e07e08207a082081f7dd7e07e07df7df7e082079e82082081e7de7e082081f81e82081e81f81f82082081e7df8207a07e076081f76081f79f7e08207e082079e81f7df7df81f79f7df7608207608208207e081f7e07a08208208207e07df81f7e081f81f7de7e081e7e07e076081f7a081f7607df81f7e081f7df81f81f8207df81f8217dd76081e7df7e081d7df7df81f7df75f81f7e082082079d7a072081e7e081f7a08207df82081c7e07df81e7dd7df7dd7df7e079f7e075f7e07df8207a082081f81f82082081f7e07a07a082081e79d81d82082082075d79e75d7dd7df71c71c7e081e7df7df81f81e7de81d7a07e075f7df75d7df7e07df81f7df7207db79f81e79f81f7df7df75f81f75b76081d81e7de7a08207df7e07e07a07e07e07df81f82076079f7df82076081f81d7207a081d7df81e7df75d7de81f7de79e7e075f81f7de81f7df7a08206df7df81d7de7e075d82079d7a079f79d81c81d81e7a07607de81f81d6a082079b79e7dc7df79c79e79e7e076081d81d7dc81e7e07206e06dc71a81d75f7dd75e79f7de79f79c7dd75e79e7de75f7dd7a075e7997a081f7db81b7e08207de71e81e81f81d79e69e79c79e71f7df81f79969f79d81d79b79b6db69a79d6df71f75d71f72071f76071f75d6df6dd7e081d81d79e79a6d77dc79b7df75e79c6db81c61d7997a08197db7996187df6df71d79f79f79c6a07a07dd6e082075f7a079e7175de6e05d77e06df7e079e71d69a62081f69d65869d69f79f7de6dd7d87dc7de75f75f71e79b79c81772069c7de7e05de61d79671d81579f6db81d75861b7a07db7dd65b69a7d675b7dd7dd71e76061e71b61e71d71b6de75d61c75a55f79c81c7606db5de79875f61a6df66069981e75d7df6df6207d87da7dd75769d81d69b6db7dd6a07de75d55f71b75e6d46d261881b5d96dd65b7d861d79f8207977da5dd65f7dc5e082071f6597de65c81e4d859e7da56061e81b76059969a41b71469d81a7547607196d459f81f65069f79b7206dc8185606dd49c59e71641d35f55848c59481f49935a75d80d81c71f7d88104d04608137a07d449d8205526577db4a041355581365e69780e80d71f6592984987de75881f49f80e7e07903d38166964203df8157df4977de72039151a6dd3603967d66dd6597e07e049d81159d81c56025c7e07d67d96de38869f76081f36059881d70e6205a06a060671f76081d79e81980715c7dc11b78372079d24204060b040
private def rqNum (i : ℕ) : ℤ :=
 let z := if i<1532 then packedEntry smallQ i 25 else packedEntry largeQ (i-1532) 35
 if z%2=0 then (z/2:ℕ) else -((z/2:ℕ):ℤ)-1
private def rqDen (i : ℕ) := packedEntry denQ (packedEntry denIDs i 6) 34 + 1
private def rqGood (i : ℕ) := decide ((rqNum i).natAbs.Coprime (rqDen i))
private def rqTile (g : ℕ) := (List.range 16).all fun k=>rqGood (16*g+k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rqTiles (t : Fin 103) : rqTile t=true := by fin_cases t <;> decide +kernel
private theorem rqProof (i : ℕ) (h : i<1637) : (rqNum i).natAbs.Coprime (rqDen i) := by
 have hp := List.all_eq_true.mp (rqTiles ⟨i/16,by omega⟩) (i%16) (List.mem_range.mpr (by omega))
 change rqGood (16*(i/16)+i%16)=true at hp
 have e : 16*(i/16)+i%16=i := by omega
 exact of_decide_eq_true (e ▸ hp)
private def rq (i : ℕ) : ℚ := if h:i<1637 then
 ⟨rqNum i,rqDen i,by simp [rqDen],rqProof i h⟩ else 0
private def rt (i : ℕ) : Pattern :=
 let a:=packedEntry patternTable i 21
 ⟨colorTable[a >>> 15]?.getD [], a%32768⟩
private def pt (i : ℕ) : Probe :=
 let a:=packedEntry probeTypes i 17
 ⟨⟨(a%64)%3,Nat.mod_lt _ (by decide)⟩,(a%64)/3,rq (a >>> 6)⟩
private def pv (ids : List Nat) := ids.map pt
private def fv (q v : List Nat) : List (Pattern × ℚ) := List.zipWith (fun p i => (rt p,rq i)) q v
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cert : Array (ℤ × Row) := #[
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(0,.host (rt 0)),
(-2390600234,.addMarg (rt 0)),
(288,.profile (rt 0) (pv [6,70,114]) (rq 7)),
(-2390600234,.addMarg (rt 1)),
(11015427041,.addMarg (rt 136)),
(-3738232855,.addMarg (rt 135)),
(1102953,.addMarg (rt 21)),
(20926348945,.addMarg (rt 173)),
(228000762,.addMarg (rt 171)),
(800473419,.addMarg (rt 167)),
(-22215446415,.addMarg (rt 69)),
(11156296897,.addMarg (rt 68)),
(-2490951988,.addMarg (rt 67)),
(367651,.addMarg (rt 23)),
(-50301376896,.addMarg (rt 133)),
(-34927693552,.addMarg (rt 132)),
(29258863588,.addMarg (rt 131)),
(-219451186,.addMarg (rt 130)),
(-15720423512,.addMarg (rt 129)),
(18497108369,.addMarg (rt 128)),
(867618304,.addMarg (rt 127)),
(-2867397549,.addMarg (rt 126)),
(-12339068836,.addMarg (rt 125)),
(4022489364,.addMarg (rt 124)),
(18436168,.addMarg (rt 123)),
(514743303,.addMarg (rt 75)),
(42021875240,.addMarg (rt 74)),
(-19127532240,.addMarg (rt 73)),
(-40383892237,.addMarg (rt 72)),
(15153117693,.addMarg (rt 71)),
(-161534,.addMarg (rt 70)),
(6429067223,.addMarg (rt 34)),
(26242736620,.addMarg (rt 33)),
(-4379489255,.addMarg (rt 32)),
(64480802,.addMarg (rt 31)),
(17343,.addMarg (rt 24)),
(649103,.host (rt 109)),
(728732,.host (rt 110)),
(1216922,.host (rt 111)),
(2413020,.host (rt 112)),
(2690205,.host (rt 113)),
(809009,.host (rt 114)),
(2879342,.host (rt 115)),
(4042351,.host (rt 116)),
(119861358146,.host (rt 117)),
(5969968,.host (rt 118)),
(1120794,.host (rt 119)),
(43193298096,.host (rt 120)),
(1904444,.host (rt 121)),
(3603594,.host (rt 122)),
(1348238,.mass (rt 108) 2 true),
(3737012,.mass (rt 107) 2 true),
(6268841,.mass (rt 106) 2 true),
(1855272,.mass (rt 97) 2 false),
(5806308,.mass (rt 95) 2 true),
(580104,.mass (rt 92) 2 true),
(12793720,.mass (rt 88) 2 false),
(3246453,.mass (rt 87) 2 false),
(27841233172,.mass (rt 83) 2 true),
(447325,.mass (rt 82) 2 true),
(569890,.mass (rt 81) 2 false),
(482824,.mass (rt 78) 2 true),
(270066,.mass (rt 77) 2 true),
(73275,.mass (rt 76) 2 true),
(2429074,.host (rt 145)),
(332082,.host (rt 146)),
(1234128,.host (rt 147)),
(2524625,.host (rt 148)),
(222301,.host (rt 149)),
(1155722,.host (rt 150)),
(5428706,.host (rt 151)),
(2392995,.host (rt 152)),
(4409548,.host (rt 153)),
(6213891,.host (rt 154)),
(1868049,.host (rt 155)),
(1147,.host (rt 156)),
(1361440,.host (rt 157)),
(1227904,.host (rt 158)),
(922976,.host (rt 159)),
(644901,.host (rt 160)),
(5153323,.host (rt 161)),
(9391396,.host (rt 162)),
(2831582,.host (rt 163)),
(13941125,.host (rt 164)),
(9903793,.host (rt 165)),
(12164000,.host (rt 166)),
(668124,.mass (rt 107) 1 false),
(2254088,.mass (rt 105) 0 true),
(4036459,.mass (rt 104) 0 false),
(9011381,.mass (rt 104) 1 true),
(16466322,.mass (rt 103) 1 true),
(1889191,.mass (rt 102) 1 true),
(3761696,.mass (rt 101) 1 true),
(553915,.mass (rt 98) 0 false),
(484906,.mass (rt 98) 1 true),
(1854679,.mass (rt 94) 1 true),
(353225,.mass (rt 91) 0 false),
(12903551,.mass (rt 91) 1 true),
(13531688,.mass (rt 90) 1 true),
(2624498,.mass (rt 89) 1 true),
(68210523997,.mass (rt 88) 1 true),
(1445454,.mass (rt 87) 1 true),
(22970,.mass (rt 86) 1 true),
(2539088,.mass (rt 84) 1 true),
(380327,.mass (rt 82) 0 false),
(962693,.mass (rt 66) 1 false),
(41540,.mass (rt 64) 2 true),
(3195636,.mass (rt 59) 2 true),
(623397,.mass (rt 58) 2 true),
(1653830,.mass (rt 57) 1 false),
(53602,.mass (rt 57) 2 true),
(1154445,.mass (rt 53) 1 true),
(542914,.mass (rt 49) 1 true),
(288734,.mass (rt 47) 2 false),
(166739,.mass (rt 45) 2 true),
(3254280,.mass (rt 39) 2 true),
(1078752,.mass (rt 38) 2 true),
(3793965,.mass (rt 37) 2 true),
(1782150,.mass (rt 36) 2 true),
(318176,.mass (rt 35) 2 true),
(35738094,.density (rt 133) false),
(87616481993,.density (rt 131) true),
(44662371680,.density (rt 129) true),
(280064993998,.density (rt 128) true),
(40533479104,.density (rt 127) true),
(101945424320,.density (rt 126) true),
(188093757080,.density (rt 125) true),
(2898589669,.density (rt 124) true),
(8006063,.density (rt 123) false),
(39267598872,.addMarg (rt 108)),
(-40150935856,.addMarg (rt 107)),
(63485638184,.addMarg (rt 106)),
(-60755729914,.addMarg (rt 105)),
(105070732651,.addMarg (rt 104)),
(-131362066245,.addMarg (rt 103)),
(-10794951956,.addMarg (rt 102)),
(67593911000,.addMarg (rt 101)),
(-15573104289,.addMarg (rt 100)),
(-21050224381,.addMarg (rt 99)),
(683674634,.addMarg (rt 98)),
(-45784210611,.addMarg (rt 97)),
(-9840481416,.addMarg (rt 96)),
(87558449398,.addMarg (rt 95)),
(-32845691684,.addMarg (rt 94)),
(-40036810326,.addMarg (rt 93)),
(25404652380,.addMarg (rt 92)),
(-64944117617,.addMarg (rt 91)),
(-1274854544,.addMarg (rt 90)),
(9121264674,.addMarg (rt 89)),
(17732598967,.addMarg (rt 88)),
(-35360360636,.addMarg (rt 87)),
(71669836065,.addMarg (rt 86)),
(-5970904250,.addMarg (rt 85)),
(28682457440,.addMarg (rt 84)),
(5216451848,.addMarg (rt 83)),
(-10118150,.addMarg (rt 82)),
(-13262590324,.addMarg (rt 81)),
(31779534384,.addMarg (rt 80)),
(-24444045252,.addMarg (rt 79)),
(-12400890730,.addMarg (rt 78)),
(6374007984,.addMarg (rt 77)),
(12262947,.addMarg (rt 76)),
(6531715,.union2 (rt 106) 2 0),
(2076942,.union2 (rt 106) 3 1),
(2807431,.union2 (rt 99) 2 1),
(1897365,.union2 (rt 99) 4 0),
(4141093,.union2 (rt 99) 4 1),
(2608696,.union2 (rt 95) 2 1),
(955036,.union2 (rt 93) 4 0),
(10809877,.union2 (rt 90) 4 0),
(1781773,.union2 (rt 89) 2 0),
(2921589,.union2 (rt 88) 4 1),
(1252652,.union2 (rt 87) 2 0),
(3884809,.union2 (rt 87) 4 0),
(2073193,.union2 (rt 86) 2 1),
(1740289,.union2 (rt 86) 3 0),
(5635932,.union2 (rt 86) 4 0),
(610264,.union2 (rt 86) 4 2),
(3574214,.union2 (rt 85) 4 2),
(508321,.union2 (rt 83) 3 0),
(3696050,.union2 (rt 83) 3 1),
(1528439,.union2 (rt 83) 4 0),
(307824,.union2 (rt 82) 2 0),
(924231,.union2 (rt 80) 4 1),
(3421020,.union2 (rt 78) 4 0),
(1202840,.union2 (rt 77) 2 1),
(335495,.union2 (rt 77) 4 0),
(4056331,.union2 (rt 77) 4 1),
(31779,.host (rt 222)),
(1572043,.host (rt 223)),
(1258725,.mass (rt 47) 1 true),
(673550,.mass (rt 43) 1 true),
(3498719,.mass (rt 41) 1 true),
(837844,.mass (rt 37) 1 false),
(9345,.mass (rt 35) 1 false),
(23407726544,.density (rt 75) true),
(293454812759,.density (rt 74) true),
(133750882390,.density (rt 73) true),
(2014411292,.density (rt 72) true),
(93476488408,.density (rt 71) true),
(4535136416,.density (rt 70) true),
(328193,.harmonic (rt 21) 0 2 (rq 6)),
(4759846,.host (rt 185)),
(1026017,.mass (rt 66) 0 true),
(2063346,.mass (rt 62) 0 true),
(228390,.mass (rt 61) 0 true),
(4361655,.mass (rt 54) 0 true),
(1600209,.mass (rt 51) 0 true),
(778578,.mass (rt 50) 0 false),
(99830,.mass (rt 48) 0 true),
(29554595093,.addMarg (rt 66)),
(41325020481,.addMarg (rt 65)),
(-44090213114,.addMarg (rt 64)),
(23283298318,.addMarg (rt 63)),
(9167582976,.addMarg (rt 62)),
(58436649,.addMarg (rt 61)),
(31993934604,.addMarg (rt 60)),
(-61084085648,.addMarg (rt 59)),
(17834017411,.addMarg (rt 58)),
(-12257346899,.addMarg (rt 57)),
(-12429555755,.addMarg (rt 56)),
(34410275365,.addMarg (rt 55)),
(43874255413,.addMarg (rt 54)),
(-29054048713,.addMarg (rt 53)),
(8375943924,.addMarg (rt 52)),
(-79653892,.addMarg (rt 51)),
(-20850565306,.addMarg (rt 50)),
(-980242352,.addMarg (rt 49)),
(27690820,.addMarg (rt 48)),
(1955999,.union2 (rt 62) 3 0),
(402376,.union2 (rt 61) 3 0),
(198891,.union2 (rt 54) 3 0),
(1019256,.union2 (rt 53) 4 0),
(552656,.union2 (rt 53) 4 3),
(2131224,.union2 (rt 52) 3 0),
(1691748,.union2 (rt 52) 3 1),
(1769562,.union2 (rt 52) 4 0),
(32780,.union2 (rt 48) 4 3),
(5788489,.harmonic (rt 136) 2 2 (rq 12)),
(79807250006,.harmonic (rt 136) 2 2 (rq 15)),
(66650972,.harmonic (rt 135) 2 2 (rq 12)),
(24409867163,.harmonic (rt 135) 2 2 (rq 15)),
(629512,.profile (rt 184) (pv [3,13,16,31,53,71,73,82,97,106,114,117,127,130]) (rq 1553)),
(8991,.profile (rt 182) (pv [6,10,21,31,42,63,68,73,83,85,90,106,115,122,123]) (rq 1540)),
(18809864526,.profile (rt 182) (pv [0,10,16,31,50,53,71,72,83,84,98,111,116,117,127]) (rq 1581)),
(845567,.profile (rt 182) (pv [0,13,16,31,50,53,71,73,83,84,98,111,114,117,127]) (rq 1581)),
(7714074604,.profile (rt 183) (pv [6,10,21,39,42,63,68,72,83,90,106,116,122,123,128]) (rq 1542)),
(2427181085,.profile (rt 183) (pv [0,10,21,31,42,63,68,72,83,90,111,116,122,127,128]) (rq 1541)),
(3765763453,.profile (rt 183) (pv [0,10,18,32,43,63,71,72,83,98,111,116,117,127,128]) (rq 1545)),
(932023,.profile (rt 183) (pv [6,13,20,38,50,53,68,73,76,90,106,114,122,123,130]) (rq 1537)),
(610218064,.profile (rt 180) (pv [6,13,21,26,39,46,61,65,68,73,76,90,106,114,122,123]) (rq 1578)),
(124427,.profile (rt 180) (pv [0,10,16,27,31,48,56,66,71,72,83,98,111,116,117,127]) (rq 1549)),
(454487,.profile (rt 178) (pv [6,10,21,31,42,59,71,72,83,90,99,108,116,117,123,128]) (rq 1576)),
(3968424499,.profile (rt 178) (pv [0,10,21,31,42,53,71,72,83,93,99,111,116,117,127,128]) (rq 1552)),
(6555691645,.profile (rt 178) (pv [6,10,21,34,42,63,68,72,83,90,99,106,116,122,123,128]) (rq 1587)),
(576373,.profile (rt 178) (pv [6,13,16,39,50,53,71,73,76,98,101,106,114,117,123,130]) (rq 1568)),
(8510887924,.profile (rt 181) (pv [6,13,16,39,50,57,71,73,76,84,98,110,114,117,127,128]) (rq 1531)),
(3290635,.profile (rt 181) (pv [6,10,16,39,42,54,71,72,83,84,98,106,116,118,127,128]) (rq 1546)),
(4369235218,.profile (rt 181) (pv [6,10,16,39,44,58,71,72,83,84,98,107,116,117,127,128]) (rq 1569)),
(439283,.profile (rt 177) (pv [0,13,21,29,31,42,63,66,69,72,83,90,99,111,116,117,127]) (rq 1555)),
(424099043,.profile (rt 177) (pv [0,10,16,29,31,42,53,66,71,72,83,98,99,111,116,117,127]) (rq 1579)),
(2839951280,.profile (rt 177) (pv [6,13,21,24,39,42,63,65,68,73,76,90,99,106,116,122,123]) (rq 1586)),
(275512,.profile (rt 179) (pv [0,10,19,29,35,50,63,66,68,72,83,98,111,116,117,127,129]) (rq 1559)),
(2927971775,.profile (rt 176) (pv [0,10,21,29,31,42,53,65,71,72,83,90,99,111,116,117,127,128]) (rq 1596)),
(879660442,.profile (rt 176) (pv [6,10,21,24,39,42,53,65,71,72,76,90,99,106,116,122,123,128]) (rq 1544)),
(2472928542,.profile (rt 176) (pv [0,10,21,25,31,42,63,65,71,72,83,98,99,111,116,117,127,128]) (rq 1530)),
(2110057724,.profile (rt 176) (pv [6,10,21,24,39,42,62,65,71,72,76,96,99,106,116,122,123,128]) (rq 1536)),
(18291,.profile (rt 175) (pv [6,13,21,24,39,42,53,65,71,73,80,84,94,99,106,112,116,117,123]) (rq 1590)),
(344490035,.profile (rt 175) (pv [6,13,16,24,39,47,53,65,71,73,76,84,98,100,106,112,116,117,123]) (rq 1573)),
(1354099,.profile (rt 174) (pv [6,10,21,24,39,42,53,65,71,72,77,84,91,99,106,112,116,117,123,128]) (rq 1598)),
(49626701,.profile (rt 174) (pv [6,10,17,24,39,42,53,65,71,72,78,84,98,99,106,112,116,117,123,128]) (rq 1565)),
(5517966933,.square (rt 184) (fv [0,268,269,270,205,207,210,213,7,9,13,17] [10,0,0,0,0,5,1,0,0,5,1,0]) none),
(155883502135,.square (rt 175) (fv [0,268,269,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [0,0,0,0,1347,1402,1348,1401,0,0,0,1347,1402,1348,1401,0,0]) none),
(162985634162,.square (rt 183) (fv [0,268,269,270,205,207,210,213,7,9,13,15,17] [1367,374,548,408,798,368,760,602,897,852,466,1353,708]) none),
(381997539395,.square (rt 183) (fv [0,268,269,270,205,207,210,213,7,9,13,15,17] [437,309,1452,1101,1253,234,1375,583,1373,176,1276,1521,1294]) none),
(23959072821,.square (rt 178) (fv [0,268,269,270,205,207,210,211,213,7,9,13,15,17] [8,1196,634,9,1510,1220,890,984,1060,1509,649,889,153,1470]) none),
(33735753353,.square (rt 181) (fv [0,268,269,270,205,207,208,210,213,7,9,13,15,17] [456,565,777,222,1475,174,468,350,1181,1474,40,953,1460,839]) none),
(68584426644,.square (rt 181) (fv [0,268,269,270,205,207,208,210,213,7,9,13,15,17] [1085,1083,1084,1275,859,1221,970,283,905,239,214,1199,854,1431]) none),
(189318586577,.square (rt 181) (fv [0,268,269,270,205,207,208,210,213,7,9,13,15,17] [272,370,47,206,413,1307,1519,770,284,1417,1006,1318,304,351]) none),
(211135646554,.square (rt 177) (fv [0,268,269,205,207,210,211,213,7,9,11,13,15,17,19] [987,1326,849,807,891,319,640,1478,287,187,1179,1016,505,1466,718]) none),
(370251664108,.square (rt 177) (fv [0,268,269,205,207,210,211,213,7,9,11,13,15,17,19] [1268,417,773,1234,609,1209,1131,1416,875,168,960,1109,999,938,1259]) none),
(97646667735,.square (rt 179) (fv [0,268,269,270,205,207,210,213,7,9,11,13,15,17,19] [1389,1075,528,841,580,1068,1308,1097,1302,1033,1187,1299,696,1464,1018]) none),
(171506749436,.square (rt 179) (fv [0,268,269,270,205,207,210,213,7,9,11,13,15,17,19] [191,141,183,82,147,1387,674,248,91,1065,1093,809,1508,128,232]) none),
(25162122508,.square (rt 176) (fv [0,268,269,270,205,207,210,211,213,7,9,11,13,15,17,19] [1011,518,1448,1134,1222,768,1070,1185,1274,740,285,1073,478,1186,1014,1526]) none),
(106690308189,.square (rt 176) (fv [0,268,269,270,205,207,210,211,213,7,9,11,13,15,17,19] [1138,571,381,933,716,336,814,1177,1189,1193,851,1351,1102,926,1454,736]) none),
(175549632335,.square (rt 176) (fv [0,268,269,270,205,207,210,211,213,7,9,11,13,15,17,19] [885,1282,1333,1301,1204,1198,1122,549,240,100,373,1362,682,704,1421,1405]) none),
(296018185344,.square (rt 176) (fv [0,268,269,270,205,207,210,211,213,7,9,11,13,15,17,19] [380,383,539,1024,689,299,1336,1522,1167,1099,920,530,1116,400,157,1477]) none),
(310674223,.square (rt 175) (fv [0,268,269,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [48,558,838,932,567,485,1343,1244,1469,1357,1197,1341,668,1106,972,1056,1356]) none),
(809831587,.square (rt 175) (fv [0,268,269,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [103,64,124,178,988,977,615,1441,213,68,60,1476,912,1081,677,31,175]) none),
(32373473080,.square (rt 175) (fv [0,268,269,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [555,846,624,1195,639,1350,661,855,792,817,1414,659,1345,1113,1111,1023,614]) none),
(439327031193,.square (rt 175) (fv [0,268,269,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [3,327,257,563,1273,993,774,990,1491,1391,159,1002,994,1277,991,1121,1392]) none),
(450033462,.square (rt 174) (fv [0,268,269,270,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [28,21,17,27,38,1499,1270,1382,402,14,16,18,1500,1271,1381,1272,11,34]) none),
(2915816498,.square (rt 174) (fv [0,268,269,270,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [1126,337,55,330,1047,163,904,599,982,495,313,1304,1050,182,806,1251,1153,1435]) none),
(5618197211,.square (rt 174) (fv [0,268,269,270,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [450,989,1446,243,681,789,948,1461,703,781,635,1400,1293,282,1463,527,245,32]) none),
(11235813741,.square (rt 174) (fv [0,268,269,270,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [66,90,102,113,50,1279,1148,1007,1498,37,85,57,1004,1497,1005,1380,160,56]) none),
(18408325781,.square (rt 174) (fv [0,268,269,270,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [139,1043,426,83,590,879,1424,650,1418,585,664,1374,418,1425,870,876,385,246]) none),
(46593550589,.square (rt 174) (fv [0,268,269,270,205,207,208,210,211,213,214,7,9,11,13,15,17,19] [99,654,1140,98,1132,868,1266,1124,690,1517,469,329,412,1261,863,998,422,261]) none),
(91369870056,.square (rt 172) (fv [0,4,3,204,203,200,262,261] [834,1480,899,1439,453,448,1165,1481]) (some (2,0))),
(5019351780,.square (rt 170) (fv [0,5,4,3,203,200,262,261] [1505,985,156,457,1482,1166,1479,1163]) (some (2,1))),
(12291278005,.square (rt 171) (fv [0,4,3,204,203,200,263,262,261] [711,1110,679,607,1359,1378,1473,793,281]) (some (2,0))),
(34524466849,.square (rt 169) (fv [0,5,4,3,203,200,263,262,261] [1451,484,1039,1514,1393,1489,604,1212,790]) (some (1,0))),
(69690575246,.square (rt 169) (fv [0,5,4,3,203,200,263,262,261] [722,1529,421,942,1249,1349,606,389,1360]) (some (1,0))),
(1759642655,.square (rt 168) (fv [0,5,4,3,204,203,200,262,261] [520,107,1377,795,1528,519,794,1488,1436]) (some (2,1))),
(18023233583,.square (rt 167) (fv [0,5,4,3,204,203,200,263,262,261] [1152,1317,442,1133,1317,442,1133,465,644,644]) (some (1,0))),
(151838,.host (rt 231)),
(1581956,.host (rt 232)),
(1292031,.host (rt 233)),
(5225597,.mass (rt 46) 0 true),
(480935,.mass (rt 43) 0 false),
(3859282,.mass (rt 42) 0 true),
(221080,.mass (rt 29) 1 true),
(1769650,.harmonic (rt 136) 0 2 (rq 12)),
(127300109,.harmonic (rt 135) 0 2 (rq 12)),
(138336816957,.harmonic (rt 135) 0 2 (rq 15)),
(8515571651,.addMarg (rt 47)),
(6142842055,.addMarg (rt 46)),
(-14423806829,.addMarg (rt 45)),
(7820861516,.addMarg (rt 44)),
(498779179,.addMarg (rt 43)),
(-44736389075,.addMarg (rt 42)),
(18313239637,.addMarg (rt 41)),
(49640632613,.addMarg (rt 40)),
(-18467605384,.addMarg (rt 39)),
(-4443156548,.addMarg (rt 38)),
(-25101694566,.addMarg (rt 37)),
(5007765119,.addMarg (rt 36)),
(21496154,.addMarg (rt 35)),
(328751,.union2 (rt 41) 3 0),
(150570,.union2 (rt 36) 3 2),
(184016,.profile (rt 230) (pv [5,9,13,15,16,31,53,71,81,95,106,114,119,124,130]) (rq 1551)),
(240715,.profile (rt 230) (pv [4,7,10,14,21,39,63,68,79,92,111,116,120,125,128]) (rq 1534)),
(2371942681,.profile (rt 228) (pv [6,9,10,14,21,23,36,42,63,68,83,90,106,116,122,123,128]) (rq 1533)),
(93730,.profile (rt 227) (pv [0,8,11,15,16,39,41,50,52,53,71,76,98,111,114,122,127,130]) (rq 1597)),
(37745,.profile (rt 227) (pv [2,7,10,14,21,37,40,42,51,63,68,83,90,111,116,121,126,128]) (rq 1572)),
(2721644842,.profile (rt 227) (pv [6,7,13,14,21,33,40,42,51,63,68,83,90,106,116,117,127,128]) (rq 1543)),
(3773146134,.profile (rt 226) (pv [6,9,12,15,16,24,39,41,45,52,55,65,71,76,98,106,114,122,123,128]) (rq 1538)),
(11372697540,.square (rt 229) (fv [0,268,269,270,207,210,213,6,7,8,9,13,15,17] [0,1171,1472,1217,1172,1471,1218,524,274,1411,525,273,0,1410]) none),
(34268858931,.square (rt 228) (fv [0,268,269,270,207,210,213,6,7,8,9,10,13,15,17] [13,1103,1103,1390,564,564,1162,131,131,1501,297,0,297,0,1388]) none),
(6121132813,.square (rt 229) (fv [0,268,269,270,207,210,213,6,7,8,9,13,15,17] [1182,1398,1408,1329,1398,1408,1329,1376,164,835,1376,164,645,835]) none),
(124169169918,.square (rt 229) (fv [0,268,269,270,207,210,213,6,7,8,9,13,15,17] [1224,186,379,1322,186,379,1322,1330,95,1462,1330,95,1190,1462]) none),
(67539189093,.square (rt 225) (fv [0,268,269,270,207,210,213,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [0,1013,1013,493,1012,1012,494,1287,1287,1386,1288,0,0,1332,1288,0,0,1332,1385,1331,1331,0]) none),
(30096206715,.square (rt 226) (fv [0,268,269,270,207,210,213,6,7,8,9,11,13,14,15,16,17,19] [0,592,589,179,591,588,180,676,823,861,675,489,824,488,0,376,860,377]) none),
(218255774386,.square (rt 226) (fv [0,268,269,270,207,210,213,6,7,8,9,11,13,14,15,16,17,19] [0,461,445,1438,462,446,1437,772,481,698,771,496,480,497,0,1523,697,1524]) none),
(132017899785,.square (rt 227) (fv [0,268,269,270,207,210,213,6,7,8,9,13,14,15,16,17] [1256,1071,1319,1403,764,887,910,533,732,803,470,769,1202,1415,1525,873]) none),
(11138300437,.square (rt 226) (fv [0,268,269,270,207,210,213,6,7,8,9,11,13,14,15,16,17,19] [363,253,1306,1432,253,1306,1432,306,1324,1238,306,429,1324,429,189,111,1238,111]) none),
(78885825453,.square (rt 226) (fv [0,268,269,270,207,210,213,6,7,8,9,11,13,14,15,16,17,19] [1520,1232,1243,1038,1232,1243,1038,751,683,538,751,118,683,118,853,357,538,357]) none),
(37182961954,.square (rt 225) (fv [0,268,269,270,207,210,213,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [1315,259,259,612,259,259,612,788,788,436,788,731,731,1467,788,731,731,1467,436,1467,1467,440]) none),
(3446120,.density (rt 34) true),
(96159303204,.density (rt 33) true),
(10322252775,.density (rt 31) true),
(500849850,.square (rt 0) (fv [0,136,186,234,69,134,144,173,172,170,196,224,253] [0,428,455,1015,333,314,568,1515,830,1323,279,836,341]) none),
(4526970768,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [79,77,1061,741,39,1313,1059,45,487,691,106,170,680,114,121,2,1407,1104,686,69,1340,44,210,1210,161,700,74,866,414,181,152,701,706,643,349,78,171,125,140,136,923,1342,1183,51,405]) none),
(16403626686,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [1254,345,748,543,752,749,544,672,842,1094,1334,1239,560,840,1483,1267,808,130,1063,342,126,292,328,384,514,331,618,727,715,1260,914,965,1233,733,783,665,961,1149,782,1265,227,258,1057,93,233]) none),
(43991361352,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [25,1017,848,625,1344,847,1335,554,979,980,800,1445,976,975,173,1076,302,1077,946,399,820,963,122,459,166,1200,966,275,934,108,70,562,561,215,33,41,559,105,35,1080,646,819,707,620,613]) none),
(66587586562,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [1123,382,647,424,582,862,874,880,940,515,1216,467,366,931,1420,192,430,687,434,750,928,407,1513,1141,1512,652,229,886,882,255,651,212,608,822,278,804,818,244,390,545,812,922,396,393,449]) none),
(96820934986,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [43,46,578,786,73,411,785,42,332,378,24,30,522,712,61,59,266,203,498,36,132,63,968,1300,1430,721,88,1297,1034,23,29,1157,1158,1156,76,355,896,765,26,62,482,112,490,52,335]) none),
(175606369250,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [270,1450,656,955,915,787,1025,1328,362,775,546,1434,1338,1337,757,710,201,969,1107,1205,971,978,1230,1114,1231,1112,883,673,250,523,1290,761,762,500,1241,884,271,1139,1242,521,660,695,663,784,930]) none),
(177937614962,.square (rt 21) (fv [0,199,198,197,260,259,258,143,142,140,138,195,194,192,190,221,220,219,218,217,216,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,276,275,274,273,272,271] [198,597,1086,54,1108,224,301,1159,1146,477,1053,197,1214,709,1284,1399,815,208,1064,237,293,1433,816,603,123,1074,1281,172,950,423,657,463,116,1042,832,196,587,392,837,1295,1215,720,1423,403,734]) none),
(4348031016,.mass (rt 30) 0 true),
(938239,.mass (rt 29) 0 false),
(143805,.mass (rt 27) 0 true),
(27271,.mass (rt 26) 0 true),
(1315092,.density (rt 24) false),
(1029377,.harmonic (rt 21) 1 2 (rq 19)),
(89676367788,.harmonic (rt 0) 0 4 (rq 15)),
(948973154,.addMarg (rt 30)),
(-23320399939,.addMarg (rt 29)),
(7500440134,.addMarg (rt 28)),
(-1023313659,.addMarg (rt 27)),
(21514844,.addMarg (rt 26)),
(202289,.profile (rt 257) (pv [1,9,10,16,24,31,42,53,65,71,75,83,88,98,104,109,113,114,122]) (rq 1547)),
(48821,.profile (rt 255) (pv [6,7,13,16,22,29,31,40,50,53,64,66,68,75,76,89,90,105,106,113,116,117]) (rq 1594)),
(4166094019,.profile (rt 255) (pv [6,7,13,21,22,29,39,40,50,53,64,66,68,75,76,87,90,103,106,113,116,117]) (rq 1535)),
(160721109,.profile (rt 254) (pv [6,7,13,14,21,22,28,30,39,40,49,51,60,64,65,67,71,74,76,86,90,102,106,113,116,117]) (rq 1599)),
(157378557271,.square (rt 256) (fv [0,268,206,207,209,210,212,213,215,6,7,9,11,13,14,15,17,19] [0,0,995,996,0,0,893,892,0,0,611,610,0,0,0,1502,1503,0]) none),
(16754233117,.square (rt 255) (fv [0,268,206,207,209,210,212,213,215,6,7,9,10,11,13,14,15,17,18,19] [0,0,0,1078,1169,1079,1168,0,0,0,0,617,844,894,616,843,895,0,0,0]) none),
(126887350744,.square (rt 256) (fv [0,268,206,207,209,210,212,213,215,6,7,9,11,13,14,15,17,19] [626,702,945,945,1379,218,120,120,1246,1031,1022,1022,1511,202,97,871,871,1516]) none),
(27347441120,.square (rt 255) (fv [0,268,206,207,209,210,212,213,215,6,7,9,10,11,13,14,15,17,18,19] [845,1119,1001,353,1045,353,1045,1365,1453,92,1143,574,288,1490,574,288,1490,150,685,1518]) none),
(159230113056,.square (rt 255) (fv [0,268,206,207,209,210,212,213,215,6,7,9,10,11,13,14,15,17,18,19] [584,346,1269,338,1298,338,1298,666,713,507,209,441,667,997,441,667,997,359,1223,742]) none),
(6457093279,.square (rt 254) (fv [0,268,206,207,209,210,212,213,215,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [276,194,756,268,386,205,1250,542,321,1309,1354,684,1115,1180,850,535,1154,1227,943,479,1207,1142,1366,1429]) none),
(35371937426,.square (rt 254) (fv [0,268,206,207,209,210,212,213,215,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [165,221,669,219,1504,115,388,1506,216,409,1314,372,144,22,511,1291,981,334,605,472,1206,475,75,473]) none),
(205455010159,.square (rt 254) (fv [0,268,206,207,209,210,212,213,215,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [576,662,419,581,888,1128,1368,476,1160,623,556,167,758,67,1082,1285,767,254,622,1028,1088,577,1096,552]) none),
(53678082628,.square (rt 68) (fv [0,4,202,201,200,265,264,263,262,261] [1487,1409,199,1184,1051,1449,619,1484,247,1021]) (some (2,0))),
(6197071147,.square (rt 67) (fv [0,4,202,201,200,267,266,265,264,263,262,261] [438,648,143,512,575,1507,550,1527,211,1364,637,632]) (some (2,0))),
(14028825645,.square (rt 136) (fv [0,2,197,259,258,22,141,140,139,138,137,194,193,192,191,190,188,187,216,251,250,248,245,244,238,235,274,272,271] [0,900,901,148,149,918,0,1394,1395,0,0,723,1257,81,1229,1248,1264,858,917,1258,80,724,1228,1247,857,1263,324,0,323]) none),
(346155070207,.square (rt 136) (fv [0,2,197,259,258,22,141,140,139,138,137,194,193,192,191,190,188,187,216,251,250,248,245,244,238,235,274,272,271] [0,135,134,738,739,628,0,1036,1035,0,0,1494,1458,1397,826,540,936,959,629,1459,1396,1493,825,541,958,935,531,0,532]) none),
(40834163754,.square (rt 136) (fv [0,2,197,259,258,22,141,140,139,138,137,194,193,192,191,190,188,187,216,251,250,248,245,244,238,235,274,272,271] [1150,86,86,1019,1019,320,317,1095,1095,867,84,1262,717,986,903,1046,1226,356,320,717,986,1262,903,1046,356,1226,638,1125,638]) none),
(161813727947,.square (rt 136) (fv [0,2,197,259,258,22,141,140,139,138,137,194,193,192,191,190,188,187,216,251,250,248,245,244,238,235,274,272,271] [339,1151,1151,311,311,810,1240,1135,1135,1426,1384,1278,601,286,1370,1120,730,267,810,601,286,1278,1370,1120,267,730,344,1296,344]) none),
(460889446203,.square (rt 136) (fv [0,2,197,259,258,22,141,140,139,138,137,194,193,192,191,190,188,187,216,251,250,248,245,244,238,235,274,272,271] [1170,200,200,361,361,572,1492,688,688,236,1037,1100,1442,303,954,1155,260,746,572,1442,303,1100,954,1155,746,260,937,1173,937]) none),
(811708867,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [1008,235,262,145,249,343,737,101,151,439,964,1440,280,725,908,992,753,1372,483,973,451,1235,401,322,501,763,529,537,420,719,735,579,678,398,694,1413,827]) none),
(19447323530,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [1175,460,831,743,110,72,949,939,941,929,1485,1129,416,223,94,367,1054,1327,87,1358,1098,957,636,369,154,759,799,828,805,1087,1355,502,633,415,692,454,256]) none),
(45109238966,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [427,404,241,526,1194,1236,129,431,1404,1211,290,238,1419,766,927,1225,1255,513,499,911,573,1052,878,744,348,595,1161,1069,536,1144,621,1456,291,566,391,316,146]) none),
(48153182636,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [729,1000,1286,745,881,204,1361,294,865,263,395,347,872,728,776,307,833,458,1455,983,1443,1030,1311,755,58,1428,1192,877,1457,1363,447,1089,1191,503,1292,802,352]) none),
(58836827281,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [1174,586,655,974,364,318,1219,1371,913,452,1176,1032,1058,295,464,509,1252,1066,158,305,269,1289,952,177,492,300,1310,779,315,596,797,1427,193,699,109,1406,1201]) none),
(137668874273,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [53,1067,1339,155,726,693,387,184,924,919,251,277,1352,1092,534,425,1145,142,714,1444,104,1009,1321,1316,1003,265,1164,508,358,220,1447,137,1383,653,1369,225,569]) none),
(149940591283,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [296,1325,801,557,780,1048,1203,902,516,264,944,967,1105,962,594,89,631,600,956,829,1178,354,1137,553,909,898,365,230,947,444,435,1245,517,1091,1029,630,1117]) none),
(262156818484,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [705,188,242,471,754,551,312,474,869,642,916,570,1208,1147,1496,138,298,504,185,71,671,432,1213,133,491,598,641,510,162,228,226,1320,1055,340,1062,1465,486]) none),
(308849739380,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [119,951,1422,117,670,906,1283,96,1127,1130,127,49,1041,658,1305,821,1072,907,1412,207,1188,1280,1040,1303,813,1136,811,310,921,925,1044,190,394,325,443,169,856]) none),
(469240752060,.square (rt 135) (fv [0,2,197,260,259,258,22,141,140,139,138,137,195,194,193,192,191,190,189,188,187,216,252,251,250,248,245,244,241,238,235,276,275,274,273,272,271] [410,326,360,1495,1118,864,796,252,289,397,1090,231,433,547,1237,627,1049,1027,1346,506,217,791,308,195,406,747,593,1026,375,20,65,1468,1486,1010,371,1312,778]) none),
(8963,.mass (rt 25) 0 true),
(8963,.addMarg (rt 25))
]
end Sparse128Quarter.Data

namespace Sparse128Quarter

structure State where
  colors : List (Fin 3)
  mask : ℕ
  bits : List ℕ
  deriving DecidableEq, Ord, Repr, Inhabited

def stateVal (X : Pattern → ℚ) (s : State) : ℚ := ieFold X s.colors s.mask s.bits

def states (M : ℤ) (ts : List Term) : Lin State := ts.map fun t =>
  (⟨t.required.colors, t.required.mask,forbBits t.required t.absent⟩,⌈(M:ℚ)*t.coeff⌉)

theorem states_val (X : Pattern → ℚ) (M : ℤ) (ts : List Term) :
    linVal (stateVal X) (states M ts) = intEval X (roundedTerms M ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (↑⌈(M:ℚ)*t.coeff⌉:ℚ) * _ + linVal _ (states M ts) =
      intEval X (expandIE t.required.colors t.required.mask _ (forbBits t.required t.absent) ++ roundedTerms M ts)
    rw [intEval_append,expandIE_eval,ih]; rfl

def sourceStates (C : List (ℤ × Row)) : Lin State := C.flatMap fun p => states (10*p.1) (terms p.2)
theorem source_val (X : Pattern → ℚ) (C : List (ℤ × Row)) :
    linVal (stateVal X) (sourceStates C) = intEval X (capped C) := by
  induction C with
  | nil => rfl
  | cons p tail ih =>
    change linVal (stateVal X) (states _ (terms p.2) ++ sourceStates tail) =
      intEval X (roundedTerms _ (terms p.2) ++ capped tail)
    rw [linVal_append,intEval_append,states_val,ih]

/-- Fail-open normalization: unresolved or out-of-range moments are retained
with their full original semantics rather than silently discarded. -/
inductive FinalTerm where
  | indexed (i : ℕ)
  | spill (s : State)
  deriving DecidableEq, Ord, Repr, Inhabited

def finalVal (X : Pattern → ℚ) : FinalTerm → ℚ
  | .indexed i => X (decodeDense i)
  | .spill s => stateVal X s

end Sparse128Quarter

namespace Sparse128Quarter

def capCost (p : FinalTerm × ℤ) : ℤ :=
  match p.1 with
  | .indexed 0 => p.2
  | .indexed i => (3:ℤ)^(decodeDense i).colors.length * max 0 p.2
  | .spill _ => 0

def clean : FinalTerm → Bool | .indexed _ => true | .spill _ => false
def upperCost (e : Lin FinalTerm) := (e.map capCost).sum

theorem capCost_sound (X : Pattern → ℚ) (he : X (decodeDense 0) = 1)
    (hx : ∀ p : Pattern, 0 ≤ X p ∧ X p ≤ 3^p.colors.length)
    (t : FinalTerm × ℤ) (hc : clean t.1 = true) :
    (t.2:ℚ)*finalVal X t.1 ≤ (capCost t : ℚ) := by
  rcases t with ⟨t,k⟩
  cases t with
  | spill s => contradiction
  | indexed i =>
    cases i with
    | zero => simp [finalVal,capCost,he]
    | succ i =>
      have h := hx (decodeDense (i+1))
      have hk : (k:ℚ) * X (decodeDense (i+1)) ≤
          3 ^ (decodeDense (i+1)).colors.length * (max 0 k : ℤ) := by
        by_cases ha : 0 ≤ k
        · rw [max_eq_right ha, mul_comm (k:ℚ)]
          exact mul_le_mul_of_nonneg_right h.2 (by exact_mod_cast ha)
        · rw [max_eq_left (le_of_not_ge ha), Int.cast_zero,mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge ha) h.1
      simpa only [finalVal,capCost, Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hk

theorem upperCost_sound (X : Pattern → ℚ) (he : X (decodeDense 0) = 1)
    (hx : ∀ p : Pattern, 0 ≤ X p ∧ X p ≤ 3^p.colors.length)
    (e : Lin FinalTerm) (hc : e.all (fun t => clean t.1) = true) :
    linVal (finalVal X) e ≤ (upperCost e : ℚ) := by
  induction e with
  | nil => simp [upperCost]
  | cons p tail ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    simpa only [linVal_cons, upperCost, List.map_cons,List.sum_cons,Int.cast_add] using
      add_le_add (capCost_sound X he hx p hc.1) (ih hc.2)

def verdict (e : Lin FinalTerm) : Bool := e.all (fun t => clean t.1) && decide (upperCost e < 0)

end Sparse128Quarter

namespace Sparse128Quarter

variable {V : Type} {n k : ℕ}

def nbits (n : ℕ) := n*(n-1)/2

theorem nbits_mono {a b : ℕ} (h : a ≤ b) : nbits a ≤ nbits b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem bitIndex_ge_left {n i j : ℕ} (h : n ≤ i) : nbits n ≤ bitIndex i j := by
  apply le_trans (nbits_mono (h.trans (Nat.le_max_left _ _)))
  exact Nat.le_add_right _ _

theorem bitIndex_ge_right {n i j : ℕ} (h : n ≤ j) : nbits n ≤ bitIndex i j := by
  apply le_trans (nbits_mono (h.trans (Nat.le_max_right _ _)))
  exact Nat.le_add_right _ _

/-- All edge requirements whose numbers lie in the initial block concern
only that block. This is valid for any predicate of the bit index. -/
theorem prefix_rule (adj : V → V → Prop) (t : ℕ → Prop)
    (ht : ∀ z, nbits n ≤ z → ¬t z) (a : Fin n → V) (b : Fin k → V) :
    (∀ i j : Fin (n+k), i ≠ j → t (bitIndex i.val j.val) →
        adj (Fin.append a b i) (Fin.append a b j)) ↔
      ∀ i j : Fin n, i≠j → t (bitIndex i.val j.val) → adj (a i) (a j) := by
  constructor
  · intro h i j hij hp
    have hh := h (Fin.castAdd k i) (Fin.castAdd k j)
      (fun hh => hij (Fin.ext (congrArg (fun v : Fin (n+k) => v.val) hh))) hp
    simpa only [Fin.append_left] using hh
  · intro h i j hij hp
    by_cases hi : i.val<n
    · by_cases hj : j.val<n
      · let ii : Fin n := ⟨i.val,hi⟩
        let jj : Fin n := ⟨j.val,hj⟩
        have ei : i = Fin.castAdd k ii := Fin.ext rfl
        have ej : j = Fin.castAdd k jj := Fin.ext rfl
        have hb : ii ≠ jj := fun eq => hij (ei.trans ((congrArg (Fin.castAdd k) eq).trans ej.symm))
        rw [ei,ej,Fin.append_left,Fin.append_left]
        exact h ii jj hb hp
      · exact False.elim (ht _ (bitIndex_ge_right (Nat.le_of_not_gt hj)) hp)
    · exact False.elim (ht _ (bitIndex_ge_left (Nat.le_of_not_gt hi)) hp)

theorem req_prefix (adj : V → V → Prop) (mask : ℕ) (hm : mask < 2^nbits n)
    (a : Fin n → V) (b : Fin k → V) :
    reqEvent adj (n+k) mask (Fin.append a b) ↔ reqEvent adj n mask a := by
  refine prefix_rule adj (fun z => mask.testBit z = true) ?_ a b
  intro z hz h
  have hh : mask < 2^z := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hz)
  simp [Nat.testBit_lt_two_pow hh] at h

theorem bit_prefix (adj : V → V → Prop) (z : ℕ) (hz : z < nbits n)
    (a : Fin n → V) (b : Fin k → V) :
    bitEvent adj (n+k) z (Fin.append a b) ↔ bitEvent adj n z a := by
  apply prefix_rule
  intros; omega

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V] {n k : ℕ}

theorem filter_range_stable {m n : ℕ} (hmn : m ≤ n) (p : ℕ → Bool)
    (hp : ∀ i, m ≤ i → p i = false) :
    (List.range n).filter p = (List.range m).filter p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [List.range_add, List.filter_append]
  suffices hh : ((List.range d).map (m+·)).filter p = [] by simp [hh]
  rw [List.filter_eq_nil_iff]
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  simp [hp _ (Nat.le_add_right _ _)]

theorem forb_extend (cl cs : List (Fin 3)) (req mask : ℕ) (hm : mask < 2 ^ nbits cl.length) :
    forbBits ⟨cl++cs,req⟩ mask = forbBits ⟨cl,req⟩ mask := by
  unfold forbBits allIndices
  apply filter_range_stable
  · exact nbits_mono (by simp)
  · intro j hj
    have hh := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide : 0<2) hj))
    simp [hh]

theorem forb_small (cl : List (Fin 3)) (req mask z : ℕ)
    (hz : z ∈ forbBits ⟨cl,req⟩ mask) : z < nbits cl.length := by
  exact List.mem_range.mp (List.mem_filter.mp hz).1

def graft (cl cs : List (Fin 3)) (a : Fin cl.length → V) (b : Fin cs.length → V) :
    Fin (cl++cs).length → V :=
  Fin.append a b ∘ Fin.cast (List.length_append (as:=cl) (bs:=cs))

omit [Fintype V] in
theorem lab_graft (color : V → Fin 3) (cl cs : List (Fin 3)) (σ : Equiv.Perm (Fin 3))
    (a : Fin cl.length → V) (b : Fin cs.length → V) :
    labEvent color (cl++cs) σ (graft cl cs a b) ↔
      labEvent color cl σ a ∧ labEvent color cs σ b := by
  let h : (cl++cs).length = cl.length+cs.length := List.length_append
  have he (f : Fin (cl++cs).length → Prop) :
      (∀ j, f j) ↔ ∀ i : Fin (cl.length+cs.length), f (Fin.cast h.symm i) := by
    constructor
    · exact fun H i => H _
    · intro H j; simpa using H (Fin.cast h j)
  unfold labEvent
  rw [he]
  have hl (i : Fin cl.length) : (cl++cs).get (Fin.cast h.symm (Fin.castAdd cs.length i)) =
      cl.get i := List.getElem_append_left i.isLt
  have hr (j : Fin cs.length) : (cl++cs).get (Fin.cast h.symm (Fin.natAdd cl.length j)) =
      cs.get j := by
    change (cl++cs)[cl.length+j.val] = cs[j.val]
    simpa only [Nat.add_comm j.val cl.length] using (List.getElem_append_right' cl j.isLt).symm
  have gb (i : Fin (cl.length+cs.length)) :
      graft cl cs a b (Fin.cast h.symm i) = Fin.append a b i := by simp [graft]
  constructor
  · intro H
    exact ⟨fun i => by simpa only [gb,Fin.append_left,hl] using H (Fin.castAdd cs.length i),
      fun j => by simpa only [gb,Fin.append_right,hr] using H (Fin.natAdd cl.length j)⟩
  · rintro ⟨ha,hb⟩ i
    induction i using Fin.addCases with
    | left i => simpa only [gb,Fin.append_left,hl] using ha i
    | right j => simpa only [gb,Fin.append_right,hr] using hb j

omit [Fintype V] in
theorem req_cast {n m : ℕ} (h : n=m) (adj : V → V → Prop) (r : ℕ) (x : Fin m → V) :
    reqEvent adj n r (x ∘ Fin.cast h) ↔ reqEvent adj m r x := by subst m; rfl

omit [Fintype V] in
theorem bit_cast {n m : ℕ} (h : n=m) (adj : V → V → Prop) (z : ℕ) (x : Fin m → V) :
    bitEvent adj n z (x ∘ Fin.cast h) ↔ bitEvent adj m z x := by subst m; rfl

theorem named_graft (w : V → ℚ) (cl cs : List (Fin 3))
    (F : Equiv.Perm (Fin 3) → (Fin (cl++cs).length → V) → ℚ) :
    named w F = named w (fun σ (a : Fin cl.length → V) =>
      E w (fun b : Fin cs.length → V => F σ (graft cl cs a b)) * 3^cs.length) := by
  let h : (cl++cs).length = cl.length+cs.length := List.length_append
  have hcast {n m : ℕ} (h0 : n=m) (F : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
      named w F = named w (fun σ (x : Fin m → V) => F σ (x ∘ Fin.cast h0)) := by
    subst m; rfl
  rw [hcast h F]
  exact named_append w _

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V]

noncomputable def χ (P : Prop) : ℚ := by classical exact if P then 1 else 0

theorem χ_nonneg (P : Prop) : 0 ≤ χ P := by classical unfold χ; split <;> norm_num

theorem χ_and (P Q : Prop) : χ (P ∧ Q) = χ P * χ Q := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [χ,hp,hq]

def obsP (color : V → Fin 3) (adj : V → V → Prop) (p : Pattern) (mask : ℕ)
    (σ : Equiv.Perm (Fin 3)) (a : Fin p.colors.length → V) : Prop :=
  labEvent color p.colors σ a ∧ reqEvent adj p.colors.length p.mask a ∧
    ∀ z ∈ forbBits p mask, ¬bitEvent adj p.colors.length z a

theorem I_eq_named (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) (mask : ℕ) :
    I (X w color adj) p mask = named w (fun σ x => χ (obsP color adj p mask σ x)) := by
  unfold I
  rw [ieFold_sound]
  unfold observation χ obsP
  congr 1
  funext σ x
  split_ifs <;> rfl

/-- The semantics of adding fresh slots with specified color and edge
requirements. The combinatorial premise is a pointwise checked equivalence
of two finite pattern predicates, not an independence assumption. -/
theorem conditional_glue (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (cs : List (Fin 3)) (mask : ℕ) (g absent : ℕ)
    (T : Equiv.Perm (Fin 3) → (Fin root.colors.length → V) → (Fin cs.length → V) → Prop)
    (hh : ∀ σ a b,
      obsP color adj ⟨root.colors++cs,g⟩ absent σ (graft root.colors cs a b) ↔
      obsP color adj root mask σ a ∧ T σ a b) :
    I (X w color adj) ⟨root.colors++cs,g⟩ absent = named w (fun σ a =>
      χ (obsP color adj root mask σ a) * (3^cs.length * E w (fun b => χ (T σ a b)))) := by
  classical
  rw [I_eq_named, named_graft w root.colors cs]
  congr 1
  funext σ a
  simp_rw [hh, χ_and]
  rw [show (fun b => χ (obsP color adj root mask σ a) * χ (T σ a b)) =
    fun b => χ (T σ a b) * χ (obsP color adj root mask σ a) by funext b; ring]
  rw [E_mul_const]
  ring

omit [Fintype V] in
theorem isolate_split (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (cs : List (Fin 3)) (mask : ℕ)
    (hg : root.mask < 2 ^ nbits root.colors.length) (hm : mask < 2^nbits root.colors.length)
    (σ : Equiv.Perm (Fin 3)) (a : Fin root.colors.length → V) (b : Fin cs.length → V) :
    obsP color adj ⟨root.colors++cs,root.mask⟩ mask σ (graft root.colors cs a b) ↔
      obsP color adj root mask σ a ∧ labEvent color cs σ b := by
  unfold obsP
  dsimp only
  rw [lab_graft]
  have hreq :
      reqEvent adj (root.colors++cs).length root.mask (graft root.colors cs a b) ↔
        reqEvent adj root.colors.length root.mask a :=
    (req_cast _ _ _ _).trans (req_prefix adj _ hg a b)
  rw [hreq, forb_extend _ _ _ _ hm]
  have hbit (z) (hz : z ∈ forbBits root mask) :
      bitEvent adj (root.colors++cs).length z (graft root.colors cs a b) ↔
        bitEvent adj root.colors.length z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ (forb_small _ _ _ _ hz) a b)
  constructor
  · rintro ⟨⟨hc,hd⟩,hr,ht⟩
    exact ⟨⟨hc,hr,fun z hz h => ht z hz ((hbit z hz).mpr h)⟩,hd⟩
  · rintro ⟨⟨hc,hr,ht⟩,hd⟩
    exact ⟨⟨hc,hd⟩,hr,fun z hz h => ht z hz ((hbit z hz).mp h)⟩

noncomputable def colorMass (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) : ℚ :=
  ∑ v, if color v = c then w v else 0

theorem label_probability (w : V → ℚ) (color : V → Fin 3) (cs : List (Fin 3))
    (σ : Equiv.Perm (Fin 3)) :
    E w (fun b => χ (labEvent color cs σ b)) = ∏ i : Fin cs.length, colorMass w color (σ (cs.get i)) := by
  classical
  have hp (x : Fin cs.length → V) :
      χ (labEvent color cs σ x) = ∏ i : Fin cs.length, χ (color (x i) = σ (cs.get i)) := by
    by_cases h : labEvent color cs σ x
    · simp [χ,h,show ∀ i, color (x i) = σ (cs.get i) from h]
    · have hnot : ¬∀ i, color (x i) = σ (cs.get i) := h
      push Not at hnot
      obtain ⟨i,hi⟩ := hnot
      have hzero : χ (color (x i) = σ (cs.get i)) = 0 := if_neg hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
      simp [χ,h]
  simp_rw [hp]
  rw [E_prod w (fun i v => χ (color v = σ (cs.get i)))]
  simp [χ, mul_ite, colorMass]

theorem isolate_moment (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (cs : List (Fin 3)) (mask : ℕ)
    (hg : root.mask < 2 ^ nbits root.colors.length) (hm : mask < 2^nbits root.colors.length) :
    I (X w color adj) ⟨root.colors++cs,root.mask⟩ mask = named w (fun σ a =>
      χ (obsP color adj root mask σ a) *
        (3^cs.length * ∏ i : Fin cs.length, colorMass w color (σ (cs.get i)))) := by
  rw [conditional_glue w color adj root cs mask root.mask mask
     (fun σ _ b => labEvent color cs σ b) (isolate_split color adj root cs mask hg hm)]
  simp_rw [label_probability]

end Sparse128Quarter

namespace Sparse128Quarter

theorem nbits_succ (n : ℕ) : nbits (n+1) = nbits n+n := by
  simp only [nbits, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

theorem bitIndex_order {i j : ℕ} (h : j ≤ i) : bitIndex i j = nbits i+j := by
  simp [bitIndex,nbits,max_eq_left h,min_eq_right h]

theorem bitIndex_symm (i j : ℕ) : bitIndex i j = bitIndex j i := by
  simp only [bitIndex,max_comm i j,min_comm i j]

theorem bitIndex_less {i j n : ℕ} (i0 : i < n) (j0 : j < n) (hij : i ≠ j) :
    bitIndex i j < nbits n := by
  have hh (i j : ℕ) (h : j < i) (hi : i < n) : bitIndex i j < nbits n := by
    rw [bitIndex_order h.le]
    have h1 := nbits_mono (Nat.succ_le_of_lt hi)
    rw [nbits_succ] at h1
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [bitIndex_symm]; exact hh _ _ h j0
  · exact hh _ _ h i0

theorem bitIndex_pair {i j u v : ℕ} (hij : i ≠ j) (huv : u ≠ v)
    (e : bitIndex i j = bitIndex u v) : (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
  have core (a b c d : ℕ) (hb : b<a) (hd : d<c) (he : bitIndex a b=bitIndex c d) :
      a=c ∧ b=d := by
    rw [bitIndex_order hb.le,bitIndex_order hd.le] at he
    have ac : a=c := by
      by_contra! h
      rcases Nat.lt_or_gt_of_ne h with h | h
      · have m := nbits_mono (Nat.succ_le_of_lt h)
        rw [nbits_succ] at m; omega
      · have m := nbits_mono (Nat.succ_le_of_lt h)
        rw [nbits_succ] at m; omega
    subst c; exact ⟨rfl, by omega⟩
  rcases Nat.lt_or_gt_of_ne hij with ij | ji <;> rcases Nat.lt_or_gt_of_ne huv with uv | vu
  · rw [bitIndex_symm i j,bitIndex_symm u v] at e
    obtain ⟨h1,h2⟩ := core _ _ _ _ ij uv e; exact Or.inl ⟨h2,h1⟩
  · rw [bitIndex_symm i j] at e
    obtain ⟨h1,h2⟩ := core _ _ _ _ ij vu e; exact Or.inr ⟨h2,h1⟩
  · rw [bitIndex_symm u v] at e
    exact Or.inr (core _ _ _ _ ji uv e)
  · exact Or.inl (core _ _ _ _ ji vu e)

theorem bitEvent_at {V : Type} (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    {n : ℕ} (x : Fin n → V) (i j : Fin n) (hij : i ≠ j) :
    bitEvent adj n (bitIndex i.val j.val) x ↔ adj (x i) (x j) := by
  constructor
  · exact fun h => h i j hij rfl
  · intro h p q hpq he
    rcases bitIndex_pair (fun e => hij (Fin.ext e)) (fun e => hpq (Fin.ext e)) he with
      ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [← Fin.ext a, ← Fin.ext b] using h
    · simpa only [← Fin.ext a, ← Fin.ext b] using hs _ _ h

end Sparse128Quarter

namespace Sparse128Quarter

/-- Adjacency mask agreement under two coordinate labelings.
Diagonal/self loops never enter the stored graph patterns. -/
def edgeAgree {n m : ℕ} (e : Fin n ≃ Fin m) (g h : ℕ) : Prop :=
  ∀ i j : Fin n, i≠j → g.testBit (bitIndex i.val j.val) = h.testBit (bitIndex (e i).val (e j).val)
def bitAgree {n m : ℕ} (e : Fin n ≃ Fin m) (z u : ℕ) : Prop :=
  ∀ i j : Fin n, i≠j → (z=bitIndex i.val j.val ↔ u=bitIndex (e i).val (e j).val)

theorem agree_or {n m : ℕ} {e : Fin n ≃ Fin m} {g h z u : ℕ}
    (hg : edgeAgree e g h) (hz : bitAgree e z u) :
    edgeAgree e (g ||| 2^z) (h ||| 2^u) := by
  intro i j hij
  simp only [Nat.testBit_or,Nat.testBit_two_pow,hg i j hij]
  exact congrArg (fun b => h.testBit (bitIndex (e i).val (e j).val) || b) (decide_eq_decide.mpr (hz i j hij))

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)

theorem isoIE {c d : List (Fin 3)} (e : Fin c.length ≃ Fin d.length) (σ : Equiv.Perm (Fin 3))
    (hl : ∀ i, c.get i = σ (d.get (e i))) {g h : ℕ} (hg : edgeAgree e g h)
    {bs ds : List ℕ} (hz : List.Forall₂ (bitAgree e) bs ds) :
    ieFold (X w color adj) c g bs = ieFold (X w color adj) d h ds := by
  induction hz generalizing g h with
  | nil =>
    apply SparseHalfSample.moment_iso w color adj c.get d.get _ _ e σ hl
    intro i j
    by_cases hij : i=j
    · simp [reqAdj,hij]
    · have h' : e i ≠ e j := fun z => hij (e.injective z)
      simp [reqAdj,hij,h',hg i j hij]
  | cons hz _ ih => simp only [ieFold]; rw [ih hg,ih (agree_or hg hz)]

theorem ie_permute (X : Pattern → ℚ) (c : List (Fin 3)) (g : ℕ)
    {u v : List ℕ} (h : u.Perm v) : ieFold X c g u = ieFold X c g v := by
  induction h generalizing g with
  | nil => rfl
  | cons z _ ih => simp only [ieFold,ih]
  | swap a b t =>
    simp only [ieFold]
    have h : g ||| 2^a ||| 2^b = g ||| 2^b ||| 2^a := by ac_rfl
    rw [h]; ring
  | trans _ _ h1 h2 => exact (h1 _).trans (h2 _)

def buildBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => buildBits f n ||| (if f n then 2^n else 0)

theorem test_buildBits (f : ℕ → Bool) (n i : ℕ) :
    (buildBits f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [buildBits]
  | succ n ih =>
    by_cases h : i=n
    · subst i; by_cases hf : f n <;> simp [buildBits,ih,hf]
    · by_cases hf : f n <;> by_cases hi : i<n <;> simp [buildBits,ih,hf,hi,Ne.symm h] <;> omega

theorem bitAgree_map {n m : ℕ} (e : Fin n ≃ Fin m) (f b : ℕ → ℕ) (z : ℕ)
    (hz : b (f z) = z)
    (hf : ∀ i j : Fin n, i≠j → f (bitIndex i.val j.val) = bitIndex (e i).val (e j).val)
    (hb : ∀ i j : Fin n, i≠j → b (bitIndex (e i).val (e j).val) = bitIndex i.val j.val) :
    bitAgree e z (f z) := by
  intro i j hij
  constructor
  · intro h; rw [h,hf i j hij]
  · intro h; rw [← hz,h,hb i j hij]

end Sparse128Quarter

namespace Sparse128Quarter

/-- Word-coded tables contain four-bit bit positions (up to 15).
Templates index only positions, not edge masks, and are reused throughout. -/
structure Shape where
  target : List (Fin 3)
  pos : ℕ
  col : ℕ
  fwd : ℕ
  back : ℕ
  deriving Inhabited,Repr,DecidableEq

def look (t : ℕ) (i : ℕ) := (t >>> (4*i)) % 16
def slot (ord i : ℕ) := (ord >>> (3*i)) % 8
def goodShape (c : List (Fin 3)) (t : Shape) : Bool :=
  if hl : c.length=t.target.length then
    let e := (decodeSwaps _ t.pos).trans (finCongr hl)
    let σ := decodeSwaps 3 t.col
    decide ((∀ i, c.get i = σ (t.target.get (e i))) ∧
      (∀ i j : Fin c.length, i≠j →
        look t.fwd (bitIndex i.val j.val) = bitIndex (e i).val (e j).val ∧
        look t.back (bitIndex (e i).val (e j).val) = bitIndex i.val j.val))
  else false

end Sparse128Quarter

namespace Sparse128Quarter

/-- Patricia accumulation uses only structural recursion on the previous tree.
Correctness needs no balance invariant, prefix order, or injectivity of keys. -/
inductive Pat (α : Type) where
  | empty
  | leaf (rep : ℕ) (xs : Lin α)
  | fork (rep bit : ℕ) (lo hi : Pat α)
  deriving Inhabited

def patVal (x : α → ℚ) : Pat α → ℚ
  | .empty => 0
  | .leaf _ e => linVal x e
  | .fork _ _ a b => patVal x a + patVal x b

def newFork (key rep : ℕ) (v : α×ℤ) (p : Pat α) :=
  let bit := Nat.log2 (key ^^^ rep)
  if key.testBit bit then Pat.fork rep bit p (.leaf key [v])
  else .fork rep bit (.leaf key [v]) p

theorem val_newFork (x : α → ℚ) (key rep : ℕ) (v : α×ℤ) (p : Pat α) :
    patVal x (newFork key rep v p) = (v.2:ℚ)*x v.1 + patVal x p := by
  unfold newFork; dsimp only; split <;> simp [patVal,add_comm]

def insPat [DecidableEq α] (key : ℕ) (v : α × ℤ) : Pat α → Pat α
  | .empty => .leaf key [v]
  | .leaf r e => if r=key then .leaf r (joinFirst v e) else newFork key r v (.leaf r e)
  | .fork r bit a b =>
    if (r >>> (bit+1)) != (key >>> (bit+1)) then newFork key r v (.fork r bit a b)
    else if key.testBit bit then .fork r bit a (insPat key v b) else .fork r bit (insPat key v a) b

theorem val_insPat [DecidableEq α] (x : α → ℚ) (key : ℕ) (v : α×ℤ) (p : Pat α) :
    patVal x (insPat key v p) = (v.2:ℚ)*x v.1 + patVal x p := by
  induction p with
  | empty => simp [insPat,patVal]
  | leaf r e => by_cases h : r=key <;> simp [insPat,h,patVal,linVal_joinFirst,val_newFork]
  | fork r bit a b ha hb =>
    unfold insPat
    split
    · exact val_newFork _ _ _ _ _
    · split <;> simp [patVal,ha,hb] <;> ring

def patDump : Pat α → Lin α
  | .empty => []
  | .leaf _ e => e
  | .fork _ _ a b => patDump a ++ patDump b

theorem val_patDump (x : α → ℚ) (p : Pat α) : linVal x (patDump p) = patVal x p := by
  induction p <;> simp_all [patDump,patVal]

def patPack [DecidableEq α] (key : α → ℕ) (xs : Lin α) : Lin α :=
  patDump (xs.foldl (fun r v => insPat (key v.1) v r) .empty)

theorem val_patPack [DecidableEq α] (x : α → ℚ) (key : α → ℕ) (e : Lin α) :
    linVal x (patPack key e) = linVal x e := by
  have hh (t : Lin α) (p : Pat α) :
      patVal x (t.foldl (fun q v => insPat (key v.1) v q) p) = linVal x t + patVal x p := by
    induction t generalizing p with
    | nil => simp
    | cons u us ih => simp only [List.foldl_cons,ih,val_insPat,linVal_cons]; ring
  simp [patPack,val_patDump,hh,patVal]
end Sparse128Quarter

namespace Sparse128Quarter

def setBitsLE (g h : ℕ) := ∀ i, g.testBit i=true → h.testBit i=true
lemma bits_or_le (g h : ℕ) : setBitsLE g (g ||| h) := by
 intro i hi; simp [hi]

theorem ieFold_zero (X : Pattern → ℚ) (c : List (Fin 3)) (g : ℕ) (bs : List ℕ)
    (hz : ∀ h, setBitsLE g h → X ⟨c,h⟩=0) : ieFold X c g bs = 0 := by
  induction bs generalizing g with
  | nil => exact hz g (fun _ hi => hi)
  | cons b bs ih =>
    rw [ieFold,ih _ hz,ih]
    · ring
    · exact fun h hh => hz h (fun i hi => hh i (bits_or_le g _ i hi))

variable {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)

theorem ie_mono_zero (hp : ∀ u v, adj u v → color u ≠ color v)
    (s : State) (i j : ℕ) (hm : monoPass ⟨s.colors,s.mask⟩ i j = true) :
    stateVal (X w color adj) s = 0 := by
  apply ieFold_zero
  intro h hh
  apply X_zero_mono w color adj hp (i:=i) (j:=j)
  change decide _ = true
  apply decide_eq_true
  have H := of_decide_eq_true hm
  obtain ⟨hi,hj,hij,hbit,hcol⟩ := H
  exact ⟨hi,hj,hij,hh _ hbit,hcol⟩

end Sparse128Quarter

namespace Sparse128Quarter

def descendingBits (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if b.testBit n then n :: descendingBits b n else descendingBits b n
inductive Wire where
  | compact (c : List (Fin 3)) (g b : ℕ)
  | spill (s : State)
  deriving DecidableEq, BEq, Repr, Inhabited

end Sparse128Quarter

namespace Sparse128Quarter
def tableOfGeo : Nat := 0x40414142434342444345464648404a484c494547464b494c484a404d4e4e509e5250545155a357a54041594240555c565d45de58dd4d4d4f4e53515450529e5b565c584ddc5ddb455557a359da42a5414063646466a268666a676b9d6d9b6f7071726f6b756c7677d96ed8637a8f7c8d7e7f80817e888485864086878488898a848c7e8d868f407a917b9293d77dd6969798d59a6f9bd49d9e83d3a0d2a2a3a4a54063656469676a6668a2746c756e63d176d0776b6d9d71cf729b706f907b917d96ce92cd9383a0cca440a5cba3a297ca98c99e9d9a9b6f7a7c8f80c8818d7f7e89c78ac6408f8c8d7e8885848788848686404086868483858487887e7d7f7b7a7c81807a7e8c8d8a89c58fc4406f6e706c6b6d72716b6766686463646a6667777666756b6c646e636f9a9b9897c39dc29e9392c1917a7bc07d96a2bfa3be83a0a5a4634058415655574259555150524e4d4e545051455d505c55564e584d49484a4645464c4849434243414041444243494b4c4745464a48404d5848565b5c465d455153544f4d4e52509e4359425755a341a54040a4a5a083bda3bca2967dbb7b9091ba92939eb99db897989b9a4d636eb76c7475b6767767696a6563646866a2b571726d6b9d709b6f40b48fb3898a8d8c45b280817c7a8f7f8d7e888742858884418640404186428887848583458d8c8f40b18ab0897e7f7d81af807b7c7a4d9b9a9d9eae98ad97a2a3aca563a4aba08393aa92a9967d917b7a6f706e72a8716c6d6b77a776a6636e756c6b6768666a676664646363a5a4a3a2a1a09f839e9d9c9b4d9a99989796957d9493927b9190408f8e8d458c8b8a898842874140868584838281807f7e7d7c7b7a63796e7877766c7574737271706f6e6d6c6b676a6968676665646340415842625956575545615d604d585c56555152505451504e4e4d4d5f585e455d565c5b5a42594140585756555154535251504f4e4d494a484c4948464645494c4b4a49484746454343424443424141401314141516161517161819191b13141b1518181a191d18151b141320212123243a233b20292a382c132c392a13293d3f3c24373e361320222126203b233a242f3f3d3e13353c332429382a392e2a2c2c13132c2c2a292b2a2d1324232521202127232024323730293f363e20131b1c1918191e1b181615161413141715161f1d151a1819141b13133435312f3d333c1828263b2220213a23242e391538292a142c1313142c15132d2a2b2918373236203430312924252327282321212020353433183231302f2e152d14132c2b2a29282726252423222120131c1b1e1f1b1919181f1e1d1c131b1a191816161517161514141307080809070a090b070c120d1107110f12070c0e12100712111107070f110d0c0d120f0c0a090a0807080b09070710090e0c1208110707080f090c0f0d0d0c0c091008070f0e0d0c0a0a090b0a0908080701020203010103060101030302010202030101050304010302020100000000000000000000000000
def compactMaps : Nat := 0xedbca9786453201edbca9786453201edacb9687354102edbac9768435021ecbda8796251403ebdca7986420531ecadb8697152304ebdac7968402351ebadc7698042315ebadc7698042315debca9453786201debca9453786201deacb9354687102debac9435768021cebda8251796403dbeca4953720861ceadb8152697304dbeac4935702681becda7240896513dbcea4593270816aecdb6130897524dbcae4539207186beadc7042698315dbaec4395072618aebdc6031798425dbace4359027168dcbea5493281706bedca7420986531dcaeb5394182607bedac7402968351dbaec4395072618beadc7042698315cdbea5281493706bdeca4720953861cdaeb5182394607bdeac4702935681bdcea4270593816bdcea4270593816adceb3160594827bdcae4207539186bdaec4072395618bdaec4072395618adbec3061495728bdace4027359168cbaed2185074639baedc0742631985bcaed2074185639badec0472361958acbed1063285749badce04273165989e786d453bca201d9453ebca7862019e687d354acb102d9435ebac7680218e796c251bda403d4953beca7208618e697c152adb304d4935beac7026817e896b240cda513d4593bcea2708166e897a130cdb524d4539bcae2071867e698b042adc315d4395baec0726186e798a031bdc425d4359bace0271685d493c281bea7064d953b720eca8615d394c182aeb6074d935b702eac6814d593b270cea8164d593b270cea8163d594a160ceb8274d539b207cae1864d395b072aec6184d395b072aec6183d495a061bec7284d359b027ace1682c581b470dea93645d932b70c81ea61c582a360deb94745d392b07c18ae60b472a361dec958453d920b71c8a6e2c185b074aed63943d950b72a61ec81c285a063bed74943d590b27a16ce80b274a163ced859435d902b71a6c8e987e654d32c1b0ab7420edca986531986e753d41c2a0bb7402edac968351976e843d50b2a1cb7042eadc698315897e652c14d3b0ab4720deca953861896e751c23d4a0bb4702deac935681798e642b05d3c1ab4270dcea593816698e731a05d4c2bb4207dcae539186796e840b23d5a1cb4072daec395618697e830a14d5b2cb4027dace359168876e921c50b4a3db0742aedc631985786e920b41c5a3db0472adec361958687e910a32c5b4db0427adce316598eadcb6987310542ecbad8769215043e6987adcb310542e8769cbad215043ebdca7986420531ecbda8796251403dceba5943821760cedba8521976430594d382c17e6b0a4b720d953eca861e7986bdca420531e8796cbda251403593d481c26e7a0b4b702d935eac681ecdba8976521430ecdba8976521430dbeca4953720861cebda8251796403495d372b08e6c1a4b270d593cea816daecb3954610872cebad8215769043d3954aecb6108728e769c215bad043395d461a08e7c2b4b207d539cae186d4953beca7208618e796c251bda40395d438e76c21ba08c521e976dba430e8976cdba521430e8976cdba521430493d570b26e8a1c4b072d395aec618394d560a17e8b2c4b027d359ace168d5943ceba8217608e976c521dba43094d537e86b20ca18c251e796bda40393d546e87a10cb28c215e769bad0439d543e876cba2109d543e876cba210cbeda2851740963cbeda2851740963285c174b09e6d3a42b705d93c81ea6caedb1852630974cbead2815704693c1852aedb63097487e692c15b04ad3185c263a09e7d4b42b075d39c18ae6c2851beda74096387e962c51b40da385c219e76d43ba085c219e76d43ba0baedc0742631985cbaed2185074639b0742aedc631985876e921c50b4a3daedcb6310987542dcbae5439218076a0631bedc7429858769e215c04b3adbedca7420986531dcbea549328170698e765d43c21ba0c8521edba976430074b263a19e8d5c420b753d91c8a6eb2740ceda851963879e625c14b0d3a74b209e86d53ca1852c197e64d3b0aa1630cedb8529748796e251c40b3dacedba8521976430dceba594382176097e864d53b20ca1c8251ebda79640363a109e87d54cb28521c976e43d0ba96e873d54a10cb2c8215ebad7690439e876d543cba210d9543ecba876210281c570b46e9a3d40b723d95a61ec8182c560a37e9b4d40b273d59a16ce8c5821deba94376089e765c21d43ba082c517e96b40da382c517e96b40da381c526e97a30db482c157e69b04ad38c521e976dba43095d438e76c21ba0072b461a38e9c5d402b735d91a6c8eb4720deca953861897e652c14d3b0a72b408e96c51da3825c179e64b0d3aa3610decb9548728976e521c43d0badecba9543876210decba954387621087e962c51b40da3c2851beda74096361a308e97c52db48251c796e40b3da86e971c52a30db4c2815bead7046938e976c521dba430d5943ceba82176070b426e98a31dc5821c576e90b4a3d7b420e986dca531954d387e62c1b0a60a317e98b42dc58215c769e04b3ad76e980b42a31dc5c2185baed0746397e986b420dca531d5493cbea2817066a310e987dcb5429543d876e21c0ba6e987a310dcb542d5439cbae218076e9876dcba543210e9876dcba543210543d921c80b7a6e0b742a631edc985453d920b71c8a6e0b472a361dec958354d910a62c8b7e0b427a316dce598251c840b73d9a6e04b723a61d95ec8152c830a64d9b7e04b273a16d59ce852c814d93b70ea628c517b40e96da351c823d94a60eb728c157b04e69ad35c821d943eba76059d438c21e76ba0042b731a65d9c8e042b731a65d9c8e42b705d93c81ea6285c174b09e6d3a54d932c81b70ea62c851b740eda96331a605d94c82eb72851c740b96e3da53d941c82a60eb72c815b704ead6935d943c821eba7605d943c821eba76040b723d95a61ec8281c570b46e9a3d4b720d953eca861594d382c17e6b0a30a614d95b72ec82815c704b69e3ad43d950b72a61ec82c185b074aed6394d953b720eca8615d493c281bea7063a610d954ecb8725943d821c76e0ba3d954a610ecb8725d439c218bae076d9543ecba8762109e876d543cba21020b741c85a63ed9218c507b46a3e9d2b740c851eda963549d328c17b0e6a10a632c85b74ed92185c074b63a9ed21c850b74a63ed921c850b74a63ed92c851b740eda96354d932c81b70ea61a630c852edb9745493d281c70b6ea1c852a630edb97454d392c18b07ae6c8521edba97643098e765d43c21ba00a631b742edc9855439d218c07b6ae0b742a631edc985543d921c80b7a6eb7420edca986531987e654d32c1b0aa6310edcb9875429876e543d21c0baedcba9876543210edcba9876543210000009453786201000009453786201000009354687102000009435768021000008251796403000004953720861000008152697304000004935702681000007240896513000004593270816000006130897524000004539207186000007042698315000004395072618000006031798425000004359027168000009786453201000009786453201000009687354102000009768435021000008796251403000007986420531000005493281706000007420986531000008697152304000007968402351000005281493706000004720953861000005394182607000007402968351000005182394607000004702935681000005821943760000005821943760000007698042315000007698042315000004270593816000004270593816000006987310542000008769215043000003160594827000004207539186000007986420531000008796251403000005943821760000008521976430000004395072618000007042698315000004072395618000004072395618000004720953861000005281493706000003061495728000004027359168000008976521430000008976521430000004953720861000008251796403000003610954872000005218439076000003954610872000008215769043000009543876210000009543876210000002185074639000000742631985000002074185639000000472361958000002740851963000002581470936000001063285749000000427316598000002851740963000002851740963000001630852974000002518407396000001852630974000002815704693000008521976430000005943821760000000631742985000002158047369000000742631985000002185074639000007420986531000005493281706000006310987542000005439218076000009876543210000009876543210000000000453201000000000453201000000000354102000000000435021000000000240513000000000240513000000000251403000000000420531000000000130524000000000204153000000000152304000000000402351000000000521430000000000521430000000000031425000000000024135000000000042315000000000042315000000000420531000000000251403000000000310542000000000215043000000000543210000000000543210000000000000120000000000000120000000000000021000000000000102000000000000012000000000000012000000000000201000000000000201000000000000102000000000000021000000000000210000000000000210000000000000000000000000000000
def usedWord : Nat := 0xd92c825b24904b6412086c92412d924825b20904a6412090402412d904825b0490492092090400402d924824904904b6412094c824120804825b20904a6002000400402080080530010002002010400402980482010090402002096cb2592d964b25b20964b6492092492592d904b2530090402012090402412d964b2492496482012096c92413fff
end Sparse128Quarter

namespace Sparse128Quarter

def unWord : ℕ → ℕ → List (Fin 3)
  | 0,_ => []
  | n+1,w => if w=0 then [] else ⟨(w-1)%3,by omega⟩ :: unWord n ((w-1)/3)

theorem unWord_ok (c : List (Fin 3)) (n : ℕ) (h : c.length≤ n) :
    unWord n (colorWord c) = c := by
  induction n generalizing c with
  | zero =>
    have : c=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this,unWord]
  | succ n ih =>
    cases c with
    | nil => simp [colorWord,unWord]
    | cons u us =>
      simp only [colorWord,unWord]
      have hpos : 1+u.val+3*colorWord us ≠ 0 := by omega
      simp only [hpos,reduceIte]
      congr 1
      · apply Fin.ext; change (1+u.val+3*colorWord us-1)%3=u.val; omega
      · have hdiv : (1+u.val+3*colorWord us-1)/3=colorWord us := by omega
        rw [hdiv]; exact ih _ (by simpa using h)

def quickShape (c : List (Fin 3)) : Shape :=
  let w := colorWord c
  let cw := colorTemplate w
  let e := packedEntry compactMaps (packedEntry tableOfGeo w 8) 120
  ⟨colorList (packedEntry shapeTemplates (field cw 0 5) 74),
    field cw 5 18,field cw 23 9, e%2^60,e>>>60⟩

def goodWord (w : ℕ) : Bool :=
  if usedWord.testBit w then goodShape (unWord 6 w) (quickShape (unWord 6 w)) else true

def geometryValid := ∀ w : Fin 1093, goodWord w.val = true

end Sparse128Quarter

namespace Sparse128Quarter

def wordSh : Nat := 0x16ad6b49d674ad274946718d6749c6348cab49d2519c634946548c6309c6318c2308d6749c6348ca718c6308c2348ca308ca34ad274946718d251952318c2718c6308c234946548c63095234ace338c6308ce308c6718c6308c2318c2338c2318c2308c6319d6749c6348ca718c6308c2348ca308ca349c6318c2308c6308ce308c6308c2318c6748ca308ca348c2308c6319ca348c6749d6b49d2519c634946548c6309c6318c2308d251952318c2548d2b38ce318c2338c2319c6318c2308c6308ce308c6308c2318c674946548c63095234ace338c6308ce308c6548d2b38ce34aceb6aceb48ce33ad234946308ce308c6338ceb48d2508c634946549c6318c2308c6308ce308c6308c2318c6718c2338c2318ce33ad234942318d251952308c2318c6708c634946548c67195274ad6749c6348ca718c6308c2348ca308ca349c6318c2308c6308ce308c6308c2318c6748ca308ca348c2308c6319ca348c6749d6718c6308c2318c2338c2318c2308c6319c6308ce308c6338ceb48d2508c634946548c2308c6319c2318d251952319c6549d2b48ca308ca348c2308c6319ca348c6749d6308c2318c6708c634946548c67195274aca348c6749d6319c6549d2b49d674ad6b67b9ce6b1cc6b9ac6b56c5adcc6b16b6adae6b1ad5b16b6b56d7316c5b16b5b16b5b1cc6b16b6adac5ad6c5ad6c6adab5b1ac739ac6b56c5adad5b5cc5b16c5ad6c5ad6c6b56d7316c5b5cc73dcc7356c5b1cd5b5ac5ad6c5ad6c5b16c7356d6ad6c5b5ac6b9cc6b16b6adac5ad6c5ad6c6adab5b1ac7316b5b16b5b16c5b1cd5b5ab5b16d6b1ae6adab5b1ac72d6c5b5ac6b9ac731ae739ea4a5283a4e84a0e849ce73a4e839ce83a5283a12739ce849d2a49d2839ce74a0e84a4e839ce83a4e739d283a1283a4e84a52a314a5290a4294a4298a4294a4290a5294c3108431084308420
def wordMono : Nat := 0x7ffff769eed3bb57321e641ddab9907321ddb3aa4b548664cc40f88133246202c403bb675486a92cc918807101664cc409881eee3d98cb309554a88cd110aa854422880cce19155228223a403f8069118201540219983222244144508033004a222400c800f771ecc2598caa8544068845552a2214466660c88291111112003c00c88a1004a00ccce1914122aa2304021805511d201a403f787ee1d1c1a34aa61c2c281a1530606042b4654a929104b18871d0c225084284840560ca85050249221060a082481881110039e0734986810b4912d92520580892412011e422da859007b407fe0ed0390036a064238045240a020d200b6414906040498081ce0398443018520886090882824414080c8d01128424202c201c7031814400a901191842218041504a001c202a821a0074007ef0fdc1a38746854c08583034aa6140c38560ca81250a09031003a04449108209060ad195220a5492842101428496310c221c7380e6030c22141220324140a411088218230844150860086800fc03a04a00154038468089081284144008c81520b0806300e39e0734086930b01120124905a4894812d91c0228085240604040e0930348029205b23c845900b6a0e400c841b507b407680ffc1ff87b407682da87908b2006d41c8019092d92d244a40d261e0734084920b01120105b21a401490a481c0228081260604040e871d2c6218452a4b46548821424a108405870b4aa6140e1d1e1fb83460c0d0a9810a0c1491082094282c19502481112062007038e16100c609421a0224200a9051002324304a4110883088701cc0610502824406407084a001542180610882a00e810d001fc03f88e900d24554ce1914100aa2304021a233554a888598cbb8f66128845542a2030066228401291113306441400c8889001f103e64cc409aa4b76cea90c4059923100f321eed5cc83dda7ffff769cc83bb57321c40399231016a90ddb3aa4b102664cc40f001e222400c91053306444401288a10066880d542a2116612ee3d98ca221554a88cc02188c100aa4504ce1915500d223a403f007e10d003a082a1842218005504a001c24064a0910503018701cc2210882904430408c851002a424206808942031816100e3a007481881114092c1950a0820924420c16042d0a98303834787ee1d185034aa61c2840528421425220b4654a921844b18871c1038604049828087008a4805241a4016c92012c044920d021e0734984a40b4912d906421c801b50b201e422da81da07b407fe0ffc1da07b406d40c843900b6a16403c8416c82920d20093010386041490280870092d925205a4892412012c046930d021e07038e06302c20152023214404a109081a02038405504a000e800fc21a08601054308486090882904414080c941230886030e03a1c7430896310a121014a10a5494882d19418282092442044400e903142828125832c38585034aa60c0c085a1538747068f0fc01f8074086802a807084a010542180610811902a414400c601c70b0824204a10d0120324140a09108821825208c061844380e081c126060405240b643480a0214903804190836a0e400ed01ff87b416402da879092012490580894812d92d246810d261e07400e81112062082418292214092850583284050a125084308871d2c6291052a4b465810b0606854c281870b4aa7068e1d1e1fc03f806911d2015402188c122aa4504ce18033004a228400c800f11124444882998344668885552a2114406aa1598cb309771e003c00c8889004a00cc45091052222660c0218055118201a403f88e922824554ce1a2034422aa15110a233554acc2598cbb8f881f102664cc40588073246a92d521bb67100e202cc918813103e64cd521aa4b76cf321e641ddab9907321eed5eed3dda7fff07fe0ed01da036a06420c801b5032006420b6414902900498081c10202480404080416c82900524092010082020498081010381c7031806100a9011902200508084010101c202a80500074007e00d0030002a00420304044008200a0006400900440018001c0e3818403180508080810802a4044008c80c101040220022000700180140009001901c202800550060004200a803a0034007e00fc03a003401540384050002a00c0008408c8152022006300e3818402100508080801900a0004804400c1010400300220007040e0930102029205b20a40101024804020c841b5032007680ffc1da032006d40c84100824804040a4016c82920408093010380070088003004100c1011000480280019020205080840184038e0630088015202320084030002a01400384055003400e800fc01f803400e800a801080600154028007080190024014000600070088022004100c1023204400a90108020205080c60184038e001c006004400240064028008201100304010802a00c000d001f8074014002a8070810102100508088011902a406100c601c7040e0810126020204020920149029005b2080410102480408081c126029005240b64190832006d40c80190836a07680ed01ff803f006800d00150021004000a8010002100320048008000c000e0010004000200020064008001200100004001000c0008001c003800c0008004800c80100004002000080210054008001a003f00680080015002100020020001001000320048002000c000e001c002000c00040004004001200200064000800200100010003800c0020004800c8021004000a80100021005400d001a003f000e001000200020002000000100000002000400100000008001c0020000000400040008000000400000008002000800100038001000000000000001000000000000001000000000000000
def shapeIndex (c : List (Fin 3)) := packedEntry wordSh (colorWord c) 5 % 23
def inShape (sid : ℕ) (e : Lin State) := e.filter fun p => shapeIndex p.1.colors == sid
def badMono (s : State) (i j : Nat) := monoPass ⟨s.colors,s.mask⟩ i j
def badAnchor (s : State) : Option (ℕ×ℕ) :=
  if (s.mask &&& (packedEntry wordMono (colorWord s.colors) 15)) = 0 then none
  else (edgePairs s.colors.length).find? fun ij => badMono s ij.1 ij.2

theorem sum_shapes (X : State → ℚ) (e : Lin State) :
    (∑ i : Fin 23, linVal X (inShape i.val e)) = linVal X e := by
  induction e with
  | nil => simp [inShape]
  | cons p tail ih =>
    let j : Fin 23 := ⟨shapeIndex p.1.colors, Nat.mod_lt _ (by decide)⟩
    have hh (i : Fin 23) : linVal X (inShape i.val (p::tail)) =
        (if i=j then (p.2:ℚ)*X p.1 else 0) + linVal X (inShape i.val tail) := by
      by_cases h : i=j
      · subst i; simp [inShape,j]
      · have hk : shapeIndex p.1.colors ≠ i.val := fun e => h (Fin.ext e.symm)
        simp [inShape,h,hk]
    simp only [hh,Finset.sum_add_distrib,ih,linVal_cons]
    simp
end Sparse128Quarter

namespace Sparse128Quarter

def shapeHit (m : ℕ) (tr : ℤ × Row) : Bool :=
 (terms tr.2).all fun t => m.testBit (shapeIndex t.required.colors)

def admissible (get : ℕ → ℕ) : ℕ → List (ℤ × Row) → Prop
 | _, [] => True
 | j, p :: q => shapeHit (get j) p = true ∧ admissible get (j+1) q

def slimRows (get : ℕ → ℕ) (sid : ℕ) : ℕ → List (ℤ × Row) → List (ℤ × Row)
 | _, [] => []
 | j, p :: q =>
    let tail := slimRows get sid (j+1) q
    if (get j).testBit sid then p::tail else tail

lemma inShape_source_cons (p : ℤ × Row) (q : List (ℤ × Row)) (sid : ℕ) :
 inShape sid (sourceStates (p::q)) =
    inShape sid (states (10*p.1) (terms p.2)) ++ inShape sid (sourceStates q) := by
 simp [inShape,sourceStates,List.filter_append]

lemma inShape_miss (m sid : ℕ) (p : ℤ × Row) (h : shapeHit m p = true) (hs : m.testBit sid = false) :
 inShape sid (states (10*p.1) (terms p.2)) = [] := by
 apply List.filter_eq_nil_iff.mpr
 intro v hv
 rcases List.mem_map.mp hv with ⟨t,ht,rfl⟩
 intro he
 have he' : shapeIndex t.required.colors = sid := beq_iff_eq.mp he
 have hb := List.all_eq_true.mp h t ht
 rw [he',hs] at hb
 contradiction

theorem inShape_slim (get : ℕ → ℕ) (sid j : ℕ) (c : List (ℤ × Row)) (h : admissible get j c) :
 inShape sid (sourceStates (slimRows get sid j c)) = inShape sid (sourceStates c) := by
 induction c generalizing j with
 | nil => rfl
 | cons p q ih =>
   have h1 := h.1
   have h2 := h.2
   simp only [slimRows]
   split
   · rw [inShape_source_cons,inShape_source_cons,ih _ h2]
   · rename_i hn
     have hh : (get j).testBit sid = false := Bool.eq_false_iff.mpr hn
     rw [inShape_source_cons,inShape_miss _ _ _ h1 hh,List.nil_append,ih _ h2]

end Sparse128Quarter

namespace Sparse128Quarter
/-- Expected signed row totals for 12 blocks of 34 rows, split by colour multiplicities. Each word stores its integer width, occupancy pattern over the shape's canonical coordinates, and signed coefficient digits. All totals are verified from the original rows. -/
def blockCodesBase : Nat := 0x50479cf9e9d0479cf9ea000002bc3c634493c794c974730ceed10fdf455a0778b4c8872ff9cfc03e5d10f2ca67e2120dc21f0ee1c78051bb6dd5f9bc36ca34655797bbf3ace732f315be405a43b9b88c380d0d9088a7f66fbaf65ecf966c60b07110c019ab6c09afd49c4e558c1bb57ec242dab454d11e0bfa8abc09051b2127f8586200f14a300d547f9de9dd8ee3c42b89d2de8d2789d2de8d287cb55123e012b82380d71a4d6d75c4aecc2817cb4c278a680d8f6ed90994748a6a05f50109a1c5a416bfc7b8846cd6358326b225c59c7b894acefe9e37fc94289c2ebc0b73cba9b8645c630b4ff271f32ec48c962803e36790b1007ed0ef56a80af4f7b084b19f7eaf61664cd1e0b8ab84e8cce3dce30a0dad59ff2edc681f29016a46c5e720070c95eed42239120b0c770ab552f318e07140f97ac7d4b45be480ac666d66a0669f3dc30e066ae99fcf1ca4c3ce810188988f53f9c09102106a888b79046b0c02c37ec4bc804cf053307b0cc2a441e7e543e45cdacc5d9456ce598fde2bbaf3051588a0e30642432ed8c3114112b4eb620dce7c4e2308273bb9f805bcdcb446ec5a006428fd94fa7a2cba4408201156e63f4b17bb880142242a0fc0444fe917eb02291b5011025bdc4ee51c3b72d1bcca0245af43f831c49eb4d0f629cc5394e605377faaf7c10633e036ef9f89486b0ca31662bfc1dd7cca4e460a1571650744c1fbb8ac3ab60b6bca445742a04758ba98afbbc89fd88991cf5711c08c3f92d1fcffe64c5657a98fbfb70bc17d5df9923284b81dafc814bfdb8a70214fef0a27d4735e6f98b3e3de4d425c1da16f4127478a7ecf05e4409c99b796965d26f05fac0204850ea1d84ccd531f6f0b2018e7b968766581189c0178e47d918b29f0f0f9018b51ca94e07593817a89c850ddc833a05c2361e05303c1f64c06006bf34cdcd0613a9a61d206db0c4e1780611cec32fe0cd95d8c2ac3d0128c2a2010ad1597c00501dc403f61065a848e53db16b3ffb9fcfc0f9f00be4fdbd30fbfd285a0afe12dc5fe3190fb9c5ecc643ee717b41531b922890840dd405f04a6ab580cec1bf3e74024a801ecfea116c411744547a606370a3c94c6526ef445d658e730d9d637b52770fdc283c23dbf912784b025a2da66d60c7b0802bb803120062430fc24aaf9500ec49dc242c045e6ca5c71083005d37071524f6c43017c6ef7aac02544c3bcf2ac03fec3108ca294a0a3007c7df9a403e58627de006d93c8270c78cd2e5a244758fac3d2c1b072807b806e1b51708c62c44db7ec00f47b9668020f20aeec70320e4dce9c3293a5423809e673e522166ffffdbf8609e405552bce9ef20701276379038093af8a6212fef53883314c9e239875c2775123ee6d12488d9241a4b931e14a1118e37829ddc674833a207b18d994c642deeed78090a4e668bdd20caf5a06c661e88e5fef0d2e587f7b8eea3adaa2c04e3d50fd7587dbaf8b8b410e075c6dee37b6f77231fcef457be2edb102c6ac8e6dbd06f7a65a14400df176d8815c6485028c9c0cb6a5e9e96806ead6fa3d0af2cc412d8639c1b577c22b6fa33a660193e2f443027355482758920be6d71f0aa6c56a54e66f70f147ecaf901b284811fd7c626d3645a1121f180c73ded1c3c0345ca219b815416e84b7068d0d92e5fff3afb18af6e719e5fffb738cf3000ca7ef9f1970928c043c340f61fd8f70e5d2a5508e8cec4b16c1ff51a4b5068a2eebe5e564812eb2e5375454356dd5e721e88508748d23ab9a8c32d250ca72d8cbe7f5b7082b28e5d10fdfa99073f7cde241cfdf377d36c2586ddf85420d40e869bc264bb0dbe1325d86ee5b7682c8865fe0310582876c5644935d5197923c9a5b18b165d9a54eefa2996613aef8387ae52a9d7443664f48a60c9d2fe434aa4e9343a215d2cd65a3332458d98baac4b83a8495414d59f26b0d84ba3ca513412e8f2944cc00d73f7f5a0035cfdfd65befd8aaf75872358b6e02cbd17dc076b11f500a14c280807186044f500f3a15a20847852f04441822cb8500007a8bfa505c1e4dd31116caeb42bcb52c7fff415e491b943112df13f485109ac467b2213588cf5c00b212ec2c0a1e0d0c51f56216bc76ccd12c6b28da50fe5a60da50fe5a5c004b322f73fddf7e851c020bfc58b49cf0d89f2a1808e68d2a8e63e05ec2ae417f4f17af45811341660ff90c77b0cecad5b4b38462764d306c6bc9f58e1665561c06c3d000acb444f1a0ce1fe7d5a60d83c381218e685b9fb2f5a03a826acb4d7afa21d0c3b3ec504e61588f7f3e2f159354c754927e728788461198e720468128f5bce578251eb79cb0ffffff2bd34706183e09c28e3e2991494a6977f800512fb33b406104797bf30e9a8405b9f43e256b5a72018781a85331d754743bdc0001611cff4002159ca03117d0c33c5222a6e671ad2d12a506b43e8082a865cc920fe71c016bf00533d43718015aca6f99300348dd64390055068114c073fab89ebc0179da0e71800070c49738000b55b73d8258abe228265910fc56d5d38125efd8740009bcd459a21ed8dd02142053bacf9452a35aeb8a9f2fc7467db440919eb1db5c090513099a35ac996cf72b0845b99f548819fcb8e1240f7a826d8ef0036fde8baa0ae11ad1dfc06148c385ef01f697b32c02808292e7d4033d3cce02402ea362380304cc38be383348d645f8b80226537481b0166ec20914130454fdb4366c729e0f0f0111baa1633016db6887fc08ac538ad12017447392380043ebcaa140064d32accd0bc932ffef614d6ea0865f0dcca7689a8020dcc3945710b7168e11f176c0eb3cc404ebb8538490c7c3d293c605650d904af031f6601eb80c0145e33e20a36b7646d5109d0a56b8700eaad270a401d091c9ca801caa93fd3700042d2cd34001c71c887a068621275df1e5b7650b462e45be8f0fa09c0b0ace471a11ea0fe77388b01844bd0eb5f1ad487261028b972e07153fa7cc606de5849b5a09c831274a7044d8c2c2d0000454970c9135059313cc822faa452ab185323706463d0c4341d4c392431276944010a0c9bb3073a0f05a741dad58107070e301b050cf0849db2af200629301c2ae6e0134cdb2009194d2d45f1f3249691731460c99f85314b2d1b8fcf090da06276a0abb38e78e2131d475a1031762dbae9d004e8b58621102d1c750bcc0758ddb5eab0d2ba49b739359cbbe5ea830f73c517cb4f757012c781d48c10cddf0103a9a633b108c4b3fa935ed8d724edf43020109b6008570f5b6fb150702b0aac18723e0e0600a6e219237f1ed3c31ddc508c8d4c5d5615fee414bac0fab56ae8c70487b0aad090dbb61980f20a67392efb909dd79a8ccf06efcdf8f6002c4617b388009f8b0842803c5fe12fb5021ed5f0d58035768cb6e2032a48c1bc001126102a9507b6656198b01ce9938a6401c34f2f98200209ef55adfffffffffeffffcffffcfffffffff7fffff7fe2c8673537906763063ab720001f1120362a2d5ad2e7874024672447611d573e20b7745413c70e8bdb0a662b5e00467f60617a6d2c78174c9a7d191afc786e91b040e66b53e691f98e126271065a2afe563722a77597b55aabf971cdd8faebe0427d84aa59d6e41a47a9ac3afb1acc82f533c7c0000e1d6f7b4031c5e2cd5c02bcdf51a9815abaa788e9478eb6aa00602aead0b38822293114a0e1ebefae602ba24a0fae867c7e53d716b1148111e069f23417115d879429263b499cd36600128d9644a0422571c0181f3cec959e02a1aa6f5180339b4aaf80010e459f780008078ea001a66431ed002f9018b62010b1c427e005ec7955d600b6b3ffdc0024a213346004a36591300340438630bbffffffffb1dfa02ade352887ef7cd0ad8b4874678a2a484e1bf6038f4f54e56d73dc309e2fde34ffe303ce6f839a80a6c05201d6d2215b4f7bd924fc09ddfaf4a0033ca4c676006eb04a560005bd3a575c0f61ac1b7001bac12957fffeaa103035baeb005b3961120eabba86fcb11ccdbc5ed0032ad32ff30044c922980043bb490ac17876a822fcdd75f00754031cfcde3d0379bb820371f717f1adac04a08f0b5c04af2979f4009f14aa8cc010f40789ac0c73f378f4027c52aa32fffff55e1d310f5da978c6af1b42c2912cae97806245d1f33017bd586c5e25dfdd9c29c95f0ea6ae8165fd045ae704141d86c4813048b7ff30412c304e7c0076a7f452b279c1ac46260640dad5da00264967ee18007983baa266ae996569a1ea3a843df010d2673ad592c6653e4fc50d31a9f070070c3246de8109891346c0058fd0d0cc007161d7d5e008eb04a23802f739174f800bec4f6640068e730bedff7fffbcaf877da6030409bfe376480a41ed2d280390cfb887d127cd91dbb8a582b67ca29a4e16e99494dd2a01d2400df771203f5390824fd3cf30ecd129380124157430f80036fbedb2074f13e1b81ddf91b310c8049e0ca7c84ace2aa1ea00b089203f006885a771bffaaceffd0cbd144c996d78000d6358a79e86e9f3d91e0018803c23d4f86386359c055afcb2b736bf44b209ab8ecb7db65d14e69ad5837db981e4b163240ba13958aeb5d18ac332497f89333e4a101bd15d9260565ed9b9f85e756ec18343788bfd6054babc4108eecc3fa4062b723b1f0d120e7fd020cf1b33fdbefc09e3421d92771004a8046f34488d87700e4aee54df160e014eff3249b9828c29aee1972b0d732963a05543fe3610872a5921df934fcd8233b5fa899648128f9be09761443a050444e09f898746281236982c1ed428735e772d265f44362cde881df69dd4cc18573b5e3fff37df8145ff8e8614a78818f4866f77393af42217118fcb5d7fad5076fea22101dafc8603fa16a5516ae0142b2361caa9a214e12358c27490032843a8de001a04ab9ee2b2fc2d1e8043bd2d0488625b8b6548ad4d67a385019b5f058158034e4c2050564a6fb0558185fab232801ce7c6e66002151d14580b50277b880010b718ff1fffffe55025fdaa9210a3a9784e80c7764330807d245357e1db8e27be047b892f258f838ece397280fd8d8230602ace2e15f80176997da40178badd6e201571c36f700b0ac735d000edd3ced0001f83fe2480391426647804d897aba602765bfc4780652314b8000cb28cfcb00d6d9da07003750b8f94011def72b86021a25aae00781eb53ab043eda0172986ee2258500ef40db91d188afae959d72ada02379e098d61434f846310a475382d9ad258964cd58d5f9388a9977d6f002d1a987d608e8511253e8749224cd19f343aedfe007356bc7a0195f83847505f0db92d9b8079fffd35e18fa9c13238d4d9693c503cf0c70de782720aa852e2bbe8be3b180af42fc496219df7e9dc041d39981c00aff553c2202d49d64f96090803b1ae00187d9b0a808f836b99602a9296471602b8cdde5586817565de8094b60b3bf8005c9a20ce21b0ce671385f989ba4b000337a69f785f7fe1d866031543826583856ac8bf80a11c448ee0047c295ea00a2c2e5ffb9e589991f8efc3e5780740b033d515cea6b2654e1c824cb306dce05b4e079b828f178d7a682c3748dd4188ed9585afe0016f9123c00af15a33e001921171943ef00a70f95ff482dfcb1ad0fdb3ee105c711dac4010cf04409d840f7c29b678030c2ba0bc4027986afa0c6c83b7766187455182f8c2d9e15bf8423c635dab88528dee048096653cbaf879c17883e09149d712f1887a3fd5490424ba4ec7c000982c5fe602fb1d1bbd8037ce19236018ca6a1b1806ea6dd8be2e6f5e8e0c8cf1a7c9fe01974477610143b370829e3d09dcd8f78d43c6a5ea05595d58d6a073f516f5b818fbb1678b810443efe8807531c5f41829e24ebc5e055acb866f8b1a7bf580002a0a28cc98a0348d9b6613432ccee181e150ff9de0043dece7a00aad6144400569b4d93c00c62d4ce18018b25844a00327bb3ab0029ccde69b805b9adeed800bb5a34a3012a4a8eab0028f268549814a2f47ee60495eadc460093268f3c5ffffffdff9ffff1fffe1ffefffffefffffeff8550233acd00cd4dc0f965bcfe412626e9f83c1e9237dbcdc15c4a137715619fc944d838b2fd6f453860377c66d850a3abfa1972022371401139655b3864fcdb3c98003640b0780675e9a87803b58555dfffa8e4a7d55db04af068f13c34b000412032e66ca6ec032193630c030a801a20f2fe42c2fe95b395a1a0bdb6fdf5bca2a6aaa59ca89e3f0d1c219e6cb4b02fa4d53ba008c4ae73001086b0255001dce2093c0315b8ad900580e2630fffff512813d25356bbe77911c005f24801198cfc9f1e2838d96eb45054666e3e9bf277390ed0901f63499ec0cd17a89ff1dfcc1851f4daa5c6e50b299e19fdc895e744d3aca67867f77c34adf4d022e7bd24de5ea1eb23430a1a38edf1f2dc4fc6e52cdc94de05d14a30cfb0a1a38edf2ade1372b08ca3c08d601fd959373839d5f73f70a6496fece3bfec98aa06e8a915c3836cbb2cb800668bd44ffffffcf3e56bff6023c535c72a2d022e2f1f6448f600f6cc5467bc0fc02c115f0509f0608943073f0653b02db849a0f0f9c1a73b3cc7049060a0c27e925f92258f105d6d69f56146627cad7feb5eb98dad99901e43dbc1471e0f96a96d094c00478a6b8d8bfb5947cea2d022e3133d629ef88fb2247af97f306147c0b81b7c5e72940e62309100a572173074f7800668bd44ffffffffe5c5071b2d9bb4ffd278dda7fe93b9278aa8c50dda7fe93beed3ff49e06ed3ff49deed3ff49e1bb4ffd277eed3ff49dfbb4ffd2781278aa8c4e6ed3ff49d9bb4ffd278379576f9453603275df4d80c9d780dfb1968794d80c9d7853603275dedfb1968779bf632d0f02a77ed9db92200bcc501093c98f5803345ea27ffffffcd8e29c9cc26b1ee09c09ac7b826f12e8d0c8980156e5418c13e56bff6049e2aa3130bdc6a15d6919b7c5c911a08b55af91a08b3efb47d9123d7e8fb2247b023ec891ec023ec891ebf23ec891ebe2d885075d13349b4f55a3ec891ec008e5669d8600216856bc214f6029f81ad3e8554006a4d8086096641052c20fee83d804b3208298008c74fa80096641052c12cc820a6025990414c00463a7d4012cc820a5c25990414c0432aeb96c0d2421952601e957e1900e326633180ab72a0c804f95affd6055b939b0027cad7feb80a38f07cb04bec422500b2e30900049a22a0cd88b9ef493804a26c573624d115066c80e7cd5d808b9ef4937101cf950e045cf7a49bc59b4e649208b9ef49381173de926e45cf7a49bc8b9ef493808b9ef49381173de926e142d9205ec81d38c3020f96e27e3708cfaaf3600297ed9bfc18921ca3204380c002704380c2d8e0e3266331c1c64cc6640719331990071933198e071933198c0729e7452019772b85b0476038050003510235c1288408a78ae761f078089bd118ee1137a17c3c27cad7feb89f2b5ffb004f95affd615cec3e0f044de88c7784f95affd8044de85f0e27cad7febc4f95affd809f2b5ffb013e56bff5e27cad7fec027cad7feb84f95affd705570f1be81e1e5c7c1c1901e43dc03c3cb8f830c80f21ee003c1df9c1c015d2b74d807a55f86300ab72a0c603d2afc31c0ab72735f80ab72735f0156e5418e01d2d3e710051c783e601471e0f980099d1be78036409ffb02223714f5856a3695b0056a36c31812fb10894025f621127897d88449f097d8844a0097d8844a005f0b8cbd8122014ae4038b20a55e0133a37cefe2fffffffed9017fffffffffffffffc0073fff9e3d2e97ecc61c58cfcc5dab2c205761f60830fc982a064884e7d46a5f787803f13d006db851adcbb9b1dc385e6034ee8cee2683b26860839ca6c169963b20265700e9104324068b47127616c1959c44f33cc51694d0ed93e343f73fe5c2d8618fe6a37f59175b2d5d0feb6e3829bde1dd23fdeafa98f4ba5fb2fb552b1f90e26ccbdfe77d1e974bf66152d6bff4bb7be546fbf40d0fdcff96d3665eff3bfdd8039ec505980cdfb9f8d0fdcff972849a83e4de23b5f5fc1047a5d2fd98272f96fec4cd0fdcff9716aa563f21cb552b1f90da6ccbdfe77d3665eff3c0343f73fe5b39803d0ef81250a61032c15032442717eff8f7a986a1a4ed58e8d87debd742d28a7cbe18f298468a44c51e4ed4e65b77dc6bdb55d13f5ddf0a9dcabfc18290a7c91f966d875a5af2265ce362c5c99738d8b1786906c9ffdd4f8bf184c018133ec35c08c5a821c830629ca03f63b52faeaa3d2e97ecc13665eff3c047a5d2fd9788f4ba5fb3047a5d2fd9788f4ba5fb30352fbc3c01bb4a2c2c3d882c93838f1a0b24e0e3c682c93838f1c77f0c0cb484d997bfcef91e974bf65e47a5d2fd980687ee7fcb61c7e0f7dafa3d2e97ecc02271b87d0823d2e97ecbe05f3a8ff578b61863f9a6343f73fe5c11e974bf66047a5d2fd9791e974bf65e47a5d2fd980687ee7fcb81a1fb9ff2d810513ef30820925f3a71871f83df6c00e61c704d40281fe2f0680a07f8bc1a089c6e1f41e127616c19583209b708f805f3a8ff580b61863f9a85b0c31fcd38b61863f9a854ee55fe0c48a77ade3be78c13f7cd827250a3ee9078c13f7cd84203395e01e47a5d2fd9804d997bfcee40ec77fda60b61863f9a602a064884e1e304fdf35f6a43be76881e304fdf35ec067127a6f9e304fdf35f080ce5780811e974bf65e06b95afff189b32f7f9de2d8618fe6a0150324426e23d2e97ecc11e974bf65e23d2e97ecc0687ee7fcb81a1fb9ff2d80a8192213811e7beb81e13f5bd89e1e2c0778b74c0b01de2dd302c0778b74c1811bb2d69e1a1fb9ff2e0537bc3ba4629bde1dd240537bc3ba47b17ea1bf076800bdb55df5ffe0039e00031faf5556f0dc58307eb5329fbec96814d2145daf2f850130cefa7b400ccebe527f3f16eb29bdc25732f921ee78baea53b5000005738f591f8655cf12833b6fe25c65c926c4a05800018306a80d8587a63f600000ee623e1e85902792c4336b138160000088675019fcd2f78760000032586037c4134e28000001333b00498db58df81b264af8a3c1176ca53c4004c3f808a7000334b9e61fffffd7545d2e000065faef00008d6110000014326fcab79b63148000195e08300001ab3eb000004ccebc0000b25ef000000d4ad70000c7f0098eb75e23b3000026ddd000001bd096c160f6b291b8c3236f8fac0005ebf99e353499ce7700001333af8000692868d1bfd18c18e00022e01f081e5b0deea00000a9897c1974d39df6046a70c768364bcb010588bb4a832000987c9a9ee0019a5cf30ffffffbf4dbd8ca0000db11ab800062bf0f1507e8277457682fa2ba35e55240d0e11f903d9431393b4889180c66f643fc6d9ca14eaf8198116b53193ba9cf25e5143d05bb800004a19c0000067f050c9b5fa73b5042b3824534000030fff80000136481000009905c600000dc176efff3ba9ab754136fd00002ed931c00008867500000110ce9ce5802576f79273c2a7af08d2f6f34a300004ca57a02f76e4835f00002219d3c000013195d1285958a2ace72016df0f542c9913a610d1f7bed502f72a1bbacc0000ee624000001dcc47c193d941e6300002b9487c00007d82780000306d87c00009f6f63000050f30609cb7fddcd300007fcc37d89ae79e9e800002ed9320d0ef51260300002219d3c000088675000002219d40000088674f000002a626000002667603a468c707cc10ceeec07b0997f59d4808ba546d34c45b40aafb9c1d72a0534b1c645d94ebdee6609630000005db26406e1db7b96f3dc9a17566cc3ac26d03b00003b988fcce786dea000a05bc144ac35a39b5f9000000ee623c00001333af2b122861bd1189abc90ec4d2e863661c0fce1ec01c326d3b63bfe561ebcd9031c84421a4d126bb8bfab810169b0f13ca790bd2ebf6ad0afde94000008867501086e01c7cc000032fd780d9a45f285c4fb3f660100000187ffbc000030fff800000d8dd480000f364eb000051680d01eeade11390000405b2300001016c8b7789f52221108363bba8b20c1262af440000169430000030a7dcc0000a4d32c000011fb2c0000044098300001b16040000088674f2e9ebd37980000088674f7271e209d4c59a0bf069824591b5561cb001c43f7408257eb028c00004433a7000a86bb19c3e1a43aca4698bb3dfefd344608e1ac174d0b752e00000434a5400001dcc48000000a989700000ee624000003b988f00000092571046e5916cc2f96290de0c70ba9067275444634e34c3ca464732f1212ae6e37c00004433a8430e782c7d11a9e24d7f404e392f0d903e557466cb00bb8cedfe1232507ef073a9cc6ea790a0dfbd740003ff7e3d2ec37397f8bd00b2167dad3c00003b988f00000ee624000000124ad00001a8c0dc00013d087800000999d7c00001333b000001e7f1bc00002afa180000055f42ffff763fffffff9ffbffbffffffcffffdf7b85eabb7550ac67c1e43e9e6f040507853fe0414582e53e5cca392a4d839eba0c85e246f0e38c000afa3b90964c3a580aa9b23dff05b16aa73d98a95b70deb07078451372ef70041a5d038a69a813686c5b384abb86205ce2ae21e812ed34056c614e57401b80a1427855702cb42ffb8180ab4e6a6701a79120ae18d11b9077c0ca873cb66419c88e4521e2a7985b28784d42d516d0ad0d70d4cb95886321c40074efbed91885fd75bc76271938f67d0bc1219f89e0103294707871407751a4278ca0b98e02a45a9ad862d6e53bb6d93e0a381ca0205896e84f812e7a430c91efffffffe9881022aaabc40c8fcd171ebdded8d190ae80c20e4bb2ebb40026744842fe9b23f1958cb5ba6dc8f4e54b65539f4d26983491a21dc9c6dedf4493533da6c10e42c88b01d6cab71f1fbd15400002b17901a558ef31af967dad324050b1d196d63bac0262b6ca287cc940e2f4e0a606729bc14d771ed45870a26338afbb138d5d9a75d68bfffdb082387a6df9902661b610b32fc02f4614c12ac20fe000d69317e1fd7a8577067f42408d627d079b9ccd3ac0000158bc7455fa06ded02b7da6723a007454893e8c09ac9a6d81ee0db6e34b3cf3200d7dcd45bbd49670fde077f963bef3fe0156051f7af177b7511b40141c6005c613700bf7d4f55dccd877ff5ad537361a34d421d6ee2208c2d99d83ca6586068e6442b0188ec060dc444a0db81562b6df541e42f2f8541ed2a98a296180f47956006c16013571fe2aaea40638dd81740b30313536be945ece894fa5c77a1d8ae660ff49c53c2d068e5579b69de9b6334021093f57116a85f29810bf586c6a3527538f721d8a3cecb16d88a3cec2deb190bd5e03105ac44928ef034a1c3c1c0d2054c1cba120d24ffb5c7371c47b390c903a06bdc25389c583f11af7d0bc903afdc0dfdf0d68f1ef2900d294ddc5802ab9da455ffffdeab7ba576c809662a5a8f03017d5ae00340f95a00810ba54b109d0010f8673994a49e9c0aae76915700134a8546a020d60f64c5f88bce465d7a0831a61488737d3f746fa7246a41217a179ebe6b51803e4a2c2a073d4064fd5f362e59fb4410159017afe2e593802e0200f8e0c6adf27a604fc35e752e0dc3b408e402822a848be23cf2b3ab78298f4d1a680d294ddc583ffede156a684665c025a0200c9fa60c91e70c8b2843b5e4f81ae6553da631c4e34f9787c7a922a0e4664a4fb601eddf17beef0d075312cc00d0fe10f30716f9ee84d85e6ccd9a086b39cc4c6b832ae962db825d2c3035c01a13eaad1033bf8a2c118d190ba21c00938986667f0478aa220e54e976e9e676e14e9669058cc82b0338c7138d3e5e1b6d3df5aa21972e713f87d6df9a6a788cc949f6c1086235db1bc0f25b6da70759a489ee1b0b0df5fdc8839b71258b8e6eb3de0f8ea6aa47ab827c23284bd658b31396a790c6bf360504e4170130785f4b8dc9a0279d39b9c0081e88ea34639b563a78b968e3f67c600965c6fc258700f642d7e19beb3c6238be684fe2383a73b0657f9836d9eb178196cc558838ca91dd0c980e6e528016077f96f056e19bb7559621a6e1dc0f068aa010a63a1b9b24aa6d6369934fe0982369a1f47005f99adeb78a038fd2aa850d181d95b94acd79ec200439bb8a680155ced22ae03bb30f7098114dabc3a800585e3a7a0026a13624891fd5455e668c587bde0e7f1b764bb829973bd84d07649ab702023efde0627606a153bb220f32ab77ef657b5a9b0c80068d2c80a06ea8af8d9e12a8e862e4666a6d367f98642126c2b000f7633fbf882fc0febc63568104850024e261999e2bb8003d3406d196320d633843869fdb166520a0b64907ff067013ac2fcae383e9c9c8e2a227c5e8c6503df9c6ed5a1a54dd1bbd608785db40613a6f80897e04573031fb90416c189880015f4f3a0107af7d2cee15de49bdc210063556ac60fde08cf5d8f1c0b5192008737714d037efff07f57fffb7ffff89c3ff79e3fffef0001550383824a03ded4b7146a6e3a2049b0ccfa93f1251883fd60c46c67295a70ea603e764468906edb5276b782a35b47c1a8e6425f89d8399fcc0d4dc32d136a28a0ba06b43cec310c1b03d300baa65beb5c4c11a9e12f9ce6fe9e5a8235ebd48e181865fd34a4c48237b81b813e6545b80f023450ae39604e21d7027c1eb40153af8375fc5baaf00fb73ee15829a79b9921c31904f1c3215208dfc0d7359385fa2206a188ce35002368a72789170bbf60ef303021f08894283253a0efc1de6d167a6004ee2a8b64100937618c01f4ab41d54c485d2ea6008422fdd904c1b776eeb4660658398fabc04a137ee5f81ea76a23e7060066de06016d905a01802171966c7714850b2be7b06b00ef73bc225fcf3938c07743c3dc800422a5c37006d48100430018059a71b05930a62ed8025e0111d5f13040bc8130047f478c27c015b4bbd680033af016c400bd786873e02427e17b0800ada5deb47ffffffffffffffbcae7f7a7f8bebedd590d2a364dd0ed5ae022509ab85c4a41529f4ec4d7a7a856243e93a28e825ae4e13278339356aa70611762863e1692f5bb98e123caedb7ffffaae3a674f809994e59cce21a9ef4e8b394243c2e21882a64c877577cc06f04ba116304702d4401260cca52c460b28186295e4ffcb6763a896f4232fc5f1f05b857183d70825ef1e6903e96c32cb309b46bdc34074274eae0862b28cc2ffc98c4d9c37c2dcbcd09c0069a4cbdfe82be9f42a83c0cc6f6b020426250120e0bdef2b34af16a7e999b0e4d392a8ebb3fcf267c0712e5d5835d84cbf57ed2103c31f599784ff254fa31c0bb5cf514fffffffe055147abb28474e882efad89572c8cf7e18088ac709f45c8435c74b9cb25479631ddc60b8d15b0852726da68366a77360328a570ad7f4e708d68b6bc46d0ed8360ff35443bff60aa8dd4ed09267a0d33615863507a1158db1e2cf7ffc4bd2c856c9f3e6f4cdc693a9248b7263a4a31b9d316856dab575b1b23694b1c2607a669510c24d5200001c0366e6025872472bcad88037b66951e7a3305c2d004c0f4cd2a2119784a525b12c1721eb707a3305c2d006b4d2f809f8d0a1a65abf04788ca55c008f1194ab8023c4652adf823c4652ae0ffff72bc6b19786b7ba136b192882f769d1bfae5c2e4ce98a240863df86b8d0a1a65ad04dbc6540e3f239c07664e12a002004ac27ed7a800df08f1194ab60143d84a7e007350b0228f8d0a1a65ad034286996b3e23c4652ad7cafd99d831804788ca55b008f1194ab5efffb7857f7c8ff74dea92148dc300565e11fdef8fbe47fba6f1597847f7be2b2f08fef80150135197425c824e87204d405b75d5e4a9839a70bd12b648e3ab973ba416de8642bd3f3a803327349937c4a9839a70b8664e69327019939a4c9be19939a4c9c07df23fdd400565e11fddf3ef91fee9fe2b2f08fef007df23fdd400565e11fddf0acbc23fbbe2b2f08fef002b2f08feef8739964c8a800707dab78e05d504046bc58b5d8355f986ba88bd772e0da5b7cb01268bb228bc4b2a168befa8e21ebf2b01c84b3c9e3e6b619067b8120660d599f89345d914602ddf353f98039096793c7d20660d599f9268bb228c01ad86419ee01268bb228bc24d176451789345d9146009345d9145e98c619c26925cb16bb1fb9c119fd0c34254c1cd38804a9839a71012a60e69c3f89530734e2020359a8064e5204c5c3140332734992f92d53fe648021ad7b0768e332734992fc664e6932600664e69325f19939a4c98019939a4c97d37442bd9ff9f9d048c9a81ad86419ebf017d4399d41390bbec2db8c1bc8c5c371ad86419ebe922a83e50fd20660d59a012dc88ad9a01268bb228fe6b619067b006b619067af8b3cd4374e713505638a4024d1764520049a2ec8a3f89345d914801268bb228fe24d176451fc49a2ec8a4007efff07f5610007ffff0003ff78e3fffef00015f13f64ccd932a1876b70db7a77762bc251a72ae97c00569d82a70b4cc55e73c58e7ca1d400e5a3d84efdf0e801cd2846aa863c09c695008a060b4974ea635c7ce8fdd1d83d0f88866a10684d41c3808341f419009250c031002c73e50e9fe22b348eb3b14273a2cbd17c5f6d5e905a8e73cd97c4dad6c724712f337beb41a9737d0358136b5b1c91c6bd6182358198002569c0685999ed7f3079539f731612a22de4f136b5b1c98064fd8bcf4b4be48d2735c01523f713006ffc20fc30f262158a8009799bdf5c0695008a06025e66f7d67cd2a01140bf25e66f7d6804bccdefad01f52efc1b80d2a011409f12f337beb80a4b4a9182005b2e546f3cd2a01140a00760ca6960020d07d064025e66f7d6fc4bccdefadf12f337beb3c2494300c441a54022813c25e66f7d7009799bdf5c1fffbffffff6fbf5e55e2c75d3cd9149446194f136a9e018a00e929220dc0000000011d80a6f09f9c54f6ba8cd9795b5d466cbca000000000093da8282c181228589233c655ddc1edc00000000101070d800a7a37c3bee7e8df0efb98000000002e26e4c536f65ae825d6a691ade91d16b66924fdc7af6416480bc9bce34d5a8a358b5dcf730ca24c024b332feda2e8bb5a887221c11e9b68b9cfa5cfb3b6f347a6da2e7440881be1d303ce3b9517e1bf19d0e79321fc0869fb9b83054b813d25baa8321e71dca8c0fdfffa99caf974dfc9caf974e00a1b60477289722c58273a323e1a37004f1d9c074e02be2dcf2713647ed1ab80af8b73ca0240acfd42e74dc5c69634f701cde66241989087708d4dbf5e46d69402bfbc47a6da2e73b650a72ad3c5269fb0b6870ebf52487642b37b23e0a4d3f616cdbfaffea76095051680d05648ed58692153e37c1febf81fa00db8d00e7b01911e5bc58011231d8b0170b7423881cab9ec20c51837450bbaa015d4ed40cc16e0dac83a08233cd42682062da9bc5ec508d3c66c31f9a6033618fcd300757211eb1960384fa2f066c31f9a5e29b757423800b36b7fa583147e43cbc44ea35127e0618f194df375d2626700693d564f5c705dc7542e0c51f90f302ca1be76d78f8585cfa60b286f9db5e0bca4687f02ca1be76d80c48d731a8c7be13043082493d7dc3f19ddb55ef206fd338f20c35db659f7e01bdebf24b07e4d26e698921c94acb12e1f9b3e668c8f868dc00ac171e47a00c51f90f2cb602d1bff81650df3b6c1c549206d98c63876b710d46e8376ee1cab9ec20b2b016e23121580b71188c39573d841821d01b22643e68c2012f96c05a37ff0a73fb51316bef2df377435a98256f3b21fc086a011e9b68b9ce4e503d30fb014a1d587b883d7e7a55c7152481b688f4db45ce762b14edcd20d853a572ec1b71a01cf82704dcd2c305c99e5ae6008964d62bc7feee052ce4b8aacdf3436b683831e1650df3b6bc1fbcc6ce564b8aacdf34526714e6719650df3b6c0325d129dae148152b1dc0eeddff5ea0776effaf5012a04bcf563d9886ba2b07ef31b396309a6ba7a924f9a9eb1c68c8f868dc04819e09edd9431a75481c187ee124b64a953ab04b2ca1be76d84e827fc26703344f91c4603a43aaffb0d763aa0921960bb60030b286f9db5ea632031be30cd13e4712048159fa85c72629b7b30272be5d37f050eaf70a6034f9d3826c057c5b9e4e17e24e74435d8d4eb9b1af8eecdcad11e9b68b9d08c8f868dbf195a18a9d206b478b7d7c91f801ebc85b0168dffb2d8e6bcb240db8218b78cb27196005643938597dc18c70ed6e1a39ce4c8f6cd46e8376f05938cb002c0bd995122e195ecf695cca8ed512a383e093a3c2003574a8a01a02d1700a3c38aa235d58215590e3380f30df9c3000bcf46ab6038aa235d56dfbffddffdf7ffdffffdffefffffefffffefbf5337357d6a4044e5227229ccb4705c4110938bd8f9925be0840038240642594ba89f4ee9bff3542c699910cafe721fa1cad9984b7a3c29365dca5f409b77ed14ac3c819f6bb483dd9614fc1ad8801ecdc175ee9d63a56f5c859dc139e96fc7f92efc74cde16c400f66e16c400f66dbac725278433c876e52fa3230f7ad813aa1073a7aae2eb84218eca2f578da3e43d41ce14f96c5fe09af7b5a0ba032ad88c54c7913648b132463496f6a3d36d1739c7868810656262b65389a9a310d04c598286e9efafdf7619a4112c226923912c226924179afaf1dfc955c0ffd813cfec8965a58fe6897493cfec8965a0d0c5e3cc35192705c7949fc8f9cd3f0eda6c03ac369717823edde1c59830d5a404b8112c2269239b0a74ae5d81f7db289e8727b147000337faf5c1852fd61e608337faf5c23fff7f9fdfffffffea25586fa8ce00758d6280b9dc6ec07ee7975d79db021e6d38f88c1a8aab1cc5ead8310c990e85ff07456506a302c164695c0bffc0fdeaf1ae4d53fed95f72b2481be88069e930d9cc061c51c9aa7f1fdf05d0bb9681375431211a1b5e931c0375e8f93f203cd193c01ed1800411ad7edcbeb1a857ac0a306bf2533df8117a740726a9f8c2e6074aa31d8190237c3e116b9b5f1f719a8980076b20c35a1fe016f16b0e58dc81885e2c0bb9738a65f8404a99d820af6cc10af5781853330c832063d633b056f1359117cbc3b3c6ee393550022fed185fa898002c390040e3dc0569e185a26741e91fe6416b5f035a1fd8ae161c130ee6e1e274fc31ffcc016f16c19af68638cf32022d3698409fd40515a5654eb7a25af98d9c5bc44285fd20ae62781344655810af57091b60e1885e300d4b420e8056838b78861b1cd306dd1159219fe00215eb04afab1c815cf402003544e76c907ee219c5b0bb98973cac1a3756620af6d0009445885e5d31b863a01b9d7ec57b2860ed048b01e72a013ded1c30e1a18c07d740e23af00ec582c433aee070b45702fe550178001c18cadc01830a4145ba462b488203e235802275871816f5e088e2001d53160186dab4d9f5ccf90fee80fdeacfae7fdaba7fceb47d71b93efa85903728afbe8067e2e095224c9ba4840bb3702f247c813b2bcb7f586394d100662fd88ad980169efea3f704247d1b9314e4c2ecdbe1a45041ed52d869140c7b54b82365588a62e9baee7a00d11701c719c1c719ba9a03da1aacd23f260425af7882ecdc02eed2832ac8811b2ab8fc308c7e18483f530e2837bb842f8b0e188b42f5f2f4ca0fdb8935f0c00bfe50367c0b7d3f88905ec3933003932ff0e4cc03fff7f97dff8ffb34668fabbaceea3e5c764137aea6c1e645bac9bb818a3e7055e92a3e22e634f00005be68f9d5f8426834a60e6648313719fd73c51f2a7bee70d115f5dd20ec73bedbc9536da4b34330b9ad49c63c5e7089714b0a7c54f000071ce38694b99375e55ff19e69f1751b8a1ec0019a01b08fffffe8cc8e09ea28f3414b03f2527be9486166fc909e20e17be7e6c81baef7eff481a7ff80e6c1154cebb821d3cb8fc0dc5bed2f94e50b76cbf0fcbd1d2d28f7eaafdcd8761c0772ba6252f0cdf0c83c78ef99e01e1289788930c230f88d53688d9112d41144df63fef18a25512f6585ab7a624585dadf86f97b1719738e1f03a38110585c375bf306695d69de019a6fc724c19a7c519a60669bf1c9400002df34800000b7cd1c1376d94640aa69d9b31ca018f0b9278562649741d2a3b0d3b77391ab71644427ef2905a232fb1d06dc48d6bef2706aafef9f370ba8dc50f600066806c23bfbfffa6d9fa02d750d564d2b7da40a0ed28ee32990572cc8000abd2fd03029672108fc03086f3305f2b88668a6257e7a52060300843669041ce28b4301676464f87a14792f2fa93819c1cf6190e6bc241e868559bc07a1a1566ec38ad478a541f821c19b33c78ae4a4b039ed5b7075814ef69cdc375820d70d3de87cede705432b8183d4783b29eb65249ba1e605a8a21256d3a891f40dec5f3a744690431a43704b4f8d0d1bcd86b05e019bc8f9fc6162819f454f92b01e0600121987824daf5cbe49f5e2d058625e9b3395afc9587e15c8556cfa467b3eb9c280ee6fba83b067b7829dc008820db8010c5c721f1ea7585e381004ae058613ac9cb23413419ede0a76e00002df348180d122206180b2a98e4dafed95c1c035040ab07b10ee3d4140038efb15270c9d624ea4e0096fcc1a4004d136209832c2c0707cf7e8b13492c832732ad4004cb344eb802659a276000005be69000002df34722705594a2800063c73e067afa7c17633da51b4a419ec7a07dc62d992bfce191bd4bbfaac90ebe891331d2afe24414c00b6b28c9783d194e0585b109a8c3e71f0a9358cf6946d28c67af2cd596316c3916a15110ea7bba0980741a24110e3052a56e0cfada590488db6045f84638d5d39217341efdd6ef66e046ac1d66161b998394863ef30463fc3b24e118ff0ec940f61c5c32d819b400a7bca3e64c4626585faf4f401e739d08ce087719932f00cd446e07e2278838bb8743e56b472259d258c98d989233b9ee2dd9333798113a864e2bb8479b9ce5dd0f8abc60022756882e7113a864e2c00000b7cd2000005be68e00005be690000016f9a3826e77b1ef0b0eb999300ee3f6932ef07bb6d248387385cb0bc0ff7d1c26a078d907d0bc4356434681852c29f153cd297b95e7c55ff19e69f0ba8dc50f600066806c23fb7fb3ffffffde3fffd3fe5ffff11ffefd5fffa713d9a41580e1c09c7e500005aaad9870e04e3f2c1c39cb6a05133d0fa0821809d077bf8c059d91941cc1baccd863ea5fa0743bb8207854c0c9eabd28e0989d13ac3825cd773347f446efa30f8c04e83be00602cec8c9e6443cf6a23141437ead40b2c9a4e6bc1c579afaae80724c7d0f457880afba0e1ce5b501c3870271f995f3b5654ab070ee0d10f6503e5a73d069a880908e3716cfce861b8a8bfa269fbd54a4b859ca8d11360118ff0ec932480f4f7e80463fb53c70463fc3b24e118ff0ec9417beb2340b8bdf5ae8c20e517b58d287d0a8fa8f722705594a280c24057c980c248169660309205a5ae76fdffff625cdc714c7da8b8fb51985fb7c92ef2d8ab9f25461f387c83ca4b00df2cc03f264bef1ae2d451f59a6e927fe985cc70abd543bcc201f08d931820da829f49c63abf8efd5308be9c9f1ae002670288bfffeade75cfaf3eae46878beb3c9b26244f1d35350f24e8b933124df4ae82e5ae44f0f2cfc33d3a5694d47390ee3b295da23088f98b374b4ec022572ec7c85a6fec3db379d5dd52e0f3fd9445cf75ddfe41936ae7c5b6a8c8280f00e8cdea1b186261aeded84380566813871775ae44664d90478a80a81ab3a53e2000bc19325a78e1fbfa90b77747e7197649e9246054f934924badbdf77ab5e04546ec90b3026bfc85d0ffaa4af6878e5436f0de08c7da5df660fe01f02f9e450f76efd2118fb4bbec3ffba799caa3d1ffb98cc7a43b74a62a7c091d91fb5bac6a7583bc4db98cc4e482af556b545665cd8eb7dec3cf71e2de9f8c683bfc50aa2be8235c0a229efd4547aa47312aa3fc0c106725c25bd4bcf9ca6633ac6729ef374fcd38bdc5ec4057cae7b8d9d4552a808452f650fbb80aafc9d09a14cf05e0470a5ed438b555ca990fe595f731bba5d004c68479b000011abb0028f3c365c85bebaaa52a255f90030e800001f4e00a5edcc596e000023576012ca85898612fbe9ba934a5ec19295852f60031c40000254c400a5eca1f76c3d5198690852f6a1c5ab14bda8716b7f3fffdca6a67f39cff23408ab7e450049e0c5a90a3ea2762dd16b32c8cafc59a9f50c5302e09f9e7cc9c70d5bd28353694e38e49deacb6da70bdaca3dca0925f4b25bc6d466db786cb292934c8c2497d2c96f0c110e9873c1fbc28d2bc4f5398f7eb721c578697f000503028be13f056235082f6bc1973f1a48db71ef137679b60d903e0490e0004765e12a65179badff4a162de4c7a292f67aebbc3d92607c9b1b2a6facf4c087afa7f3c9204e495f452031afd461bb19817c9a22c2014465333179e89e7b2c41b03a19482cacac7fafc632baa44e80b83e8e0828dde4008e7c0998988c00c90783cf4780a067df9afc59a97951971c8305cebc0559be9e0200bb7347164c09714a6eb33369ec0485c106512cb6c46dc9f73fcc03cf9b24d4000024ab5f007f1b2a7d31ee80fdcf502f6b28f727492fa592dddb519b6de1c3b36acadf1410331294206333bc6ba91148f9c3a2723f4b7cc90124be964b773d4e63dfae06da7d33053089d11aec242dd1b10603227fa61cdb0a2f0cc40ab0bdaf065d000ed05001d403b4140074c23c12aff472304377c840763f3bca2f13db8757fbc5ce322b7001b7121fcbf0375d29c70c1723b75a00c384b97c4c00c6c3e6f2d09263083db71435ab685a80e930bea831af8baf19cd4cc5613bbc1016c1f344c733f212f1318d61bfc41c52a4aae0641899f0b2d54083983b7780a52e605b1c139347069308f04abfd208345940a671a54f98c6bc0b9c74cab30fbdd726f30448f1b919f0c6c51dd34009be14d5b80a1da17252c6900340cf0032ff4f25ac31b0f9bcb40fb0cc3d84c0e930bea8400aecd17ffcb2b2daa7b420c5d396eed06f3abde530a0669a536055cf2c2b9823e905b16f0012cacca5713104f5692011908e846702dd29a3c4c720b2805a30c4db6953c0693f165c800a3476638e42dcd9ca5c700f4229687c0595dc0e6c08163a6049c093a73f36804199102e6c925f4b25bc6333bc6ba8c61fd08ed9c2497d2c96f08fc56d31460925fa09bcc89fe98736b06f6baa6ac00ed05001d303b41400753ffffbbffffffffffff73fffffffffffff79fecab1b0c9d33f1392ae68bac8fa427763c57e8e0ea05c405b34bba03dd03ed7ab0925f487ac764de88ef58d2f15ffccc80d85af585f1ae68c81b9b193e4e8c9300a2fac771840cc5dc0b5d111d749e5c2d313eaf5a074272a386009ea797549cb4cd9eb3af085cffa415c063b6868c81744b2afc104e08247e841b51c6ea24c5cd964678302dd7f54270a1385b7f3f0199e7a11f2dd39fe6e4077850ffa66e3462fa121324ef3720c7e3fcadf82e81a5b641f64c58c843b50f1a4153f2360155bc65d245267342b850ffce396d4303b403daf3c98de4171170a72f8e4d50405b003acf21f68ba8ea0023bc4d1141166e540a8c093a19fadb492fa43d63f123ead0f18323062c8fdc799a0762cf2497d21eb1c58c843b51027827f9a6bc09e5c90c873b636f85fbcbdfd678e80076807b5e80799a0762d002dd7f5426c0ed00f6bcf03a49ca54800e9272951ffffffffffffffffb157cfdcc90b90357e7163ac26ecbf821a484c96c095e00000763c5048d1acb9098c20b638b80664db756b400000e7d4dcf88bacfa7716a19a596b8000038cc4800000ec78a000001cfa9b0abf8aae90000003b1e2800000763c4fefff55f239b0dddfeb5da28f249cb6c113e7090a2c438d80026b9bb5f06a7e7ae16028d4575abfdb54242a39000001e0fbfc00007a6dc8000008555f0f92b07a58c19a1a8d702c58df8065ab00000e00b70476ffa3a3c00000f4db900000310fdb0c9b37170bc75d002a9cc1703899642c95fcaaf048000006370a000000d8b97000005713800000022ec700000f4db8c000007dd30054e5c1a770000032547300000a9dd0c0000325474ffffffff5530b3aacea5842532a32783facc10291800000c63baaab65bb779867f5fff0f60f74a4e11f8000018c77822af95999380000318eee00000318ef7ffab8aa6063d51a98417bf0d3ffece599cd548de912fff672cce855480e1132aa4d7888aaa4d78890aa935e222432ee474a25a691245a9cdc2063d0cbb91d28a73567191224bdc1b03ff672cce8ec429a820d84cc2f0f2197723a505b6c459e2aa46f4898d84980f13ffd9cb339b05b9be270aa901c2285549af1125549af11195526bc44bf9fffee4bdf9e310e60c4a3070e090525578797082bbb9000740e5e60582f63e45c8954a7f9c03df2b392035ad9cac3230c8b61bc04059d198d80809ec6ec0713a36d8621f4817e000404f637612efb296ca38a06db60a026e8ca1e01682a72981b96a741d14743f188c4202d460a3d3129d1ee2a73f2008be015d33686657baa37731b6add49ccc957b0dc3a0b275481788feb4bffec65103fb6a00bcd580333028158a946071e0be76ad8b65e6c1b3d9704a30c2ef6736e77e78c439c207770a31ab3c0249407d923bc08a0016fb705ca979cfa441b451dd8622b5e25ee965925f980ac153df23d59d350612dc77344872711f8dd4fa3cd42bb50c18694f2a8543d05671784c9cfee278c70461071402b4f11dde27f5d3c8d0202ce8cc700809ec6eb8389d1b6c425df652d926e5a9d07481fc3cabe211d79000ff397dbcf80c0404f6375c04dd1943ba3a1f8c46100510f0bda26242f28a89b1671ca98d2681467c1016a305204e2d56fd089c5aadfa082ad5963012122426d7875b39758502eab6743ad8439182e108730af6da6c8cd3cd40f835a678e0c402a19c4685bf897dced15a7c7c40af8c51ed86f1b7555709ddd85a6452a819b6ad1d970ef1b851d4fdbd0a3fb2af57c37d193e26c7da4a09858ad7b9f337123b8f8f9eccef96b1b4156acb1813c68798af47ec5c40c98c53b977b426a859027ba4159536f31f885b011e4cc785bc6eeaef1bafc9fdf3fb0f431bd36d1f8d0b7f12fb87a143a74606f1b75558058463223617c6bfd9b001a24298b8cf7688b8023d31e66782f80ec131c120c96517b39cb21f87757b0a694e7aa8b8d9d1b5c701fac1dcf992ed02d4c96d0c80ab94ba4d4e4ff8d4dc90dd02d60b2e98414580f2ecf3a538191a05012a92fe72a0b4d8414275602027b1bb01fc3cabe1895a6fa18001013d8dd800a21e17b84fbd9b5949362ce39541fedac57564e2d56fd049c5aadfa17ffff77fffffffffffee7ffffffffffffef3fd93d1c02009fe0ec1b0755e0483672a087ac9b65cae71c2e808a0215c92bc560100eb1e701db9fc978e62d5aac380172f060ea743b773401855ec23f1d61d19aebc8e9ab85e46f6f83fb866369c0e87c980894a9bc9a819f366e01e87f472471e4019a5127e1c47645878c8e4b1c6ae2d23e04aaea81229a10810dc7bf238096ac3a7b62c0dc7bb2ed8ab152968168a6989de4513e35a102c5152de001286bd1020b5b5995c5e48540f9e100b9d9bb0b865cb1a6b6e29a22eada827019ac42675917dce280fea50d8d82c749f50b020b107273648591543f00d22d218d0449e1ea64e66f15e1d0630f8067ab80201d63ce01e68d842061a652bc8481499cf55360100eb1e700b9d9bb0b66da9892398330cf2555e42c8632bd89936b4edfe1fd4a1b1ae1499cf5538096ac3a7b80fea50d8d80de36433d60de36433d9fffffffffffffff628887e69b60b5fde2478b5fde2482d7f7891e2d7f78920ebd97669ea8cdd108486d42a2eebd97669d21b50a8ba21f9a6d7be59fdd805afef1240ebd976698b5fde2472d7f789202d7f7891fefff47479d3b5c1aeda717cfbc63e5b907adaf6427a6b97aefee86aa97770a86f5ffbb3a63552e846255202bd479d3b5c04dbe657848821baa6b9d31aa97411dcce98988585e9e788c4aa40579479d3b5c0f0fcd2516ca46b1be035f4097e7a92f93e300fc105df0e3cff25edb4fc35706bab44089260e98d54ba051e74ed6f0ab000ec20bd8317f8c0941849b81a00c426002506126dffffffffa5aeedeb4babbb7ad2f5ddbd69815ddbd6965776f5a65776f5a5eaeedeb4c2bbb7ad30aeedeb4c5776f5a5e5776f5a67ff8a56367c5c196d69f6112b1b3e2df17ebfb9f60d776c2660d776c265e35ddb0998000000001000000000c000000006000000004000000002000000001000000000e000000002000000001800000002000000000e000000004000000002000000001c000000009fcf6f6725ab6bd839200937646e3040219018d9ec00e3788f0f68ce98eea95c8ab2d2150dfe14fc1dc5e7401f2053c59204eb93350d58100c7d7446e00e3788f0fc0000000000200544acab60c0508c72a92800000000004015567d5979806562804900059184d72d802e6b52bfcf0087d768a0e008f5418babc025b43235280a56bdb1d7408bd8a132a782b7e13a45c00728db4752626bbe3173ca0864c9699e0865f11897e8c1f93a74d6180efa94d1bd7015d5b86834040e88723c24000729e90520e6dfb29df001027246eb5812fe6e6b6e000000000036632a0b818402559508b165839269175b68ca105e7cd564e839f6acc4081e3f7a920921fac6b71ac3482894a6d00000000000b000a5b6d6861322225a4f603cbfa676fe60204e48dd7301027246ea6038bd7bf5ed8005df8758780000000000c072f2d9c1ee8000000000100000000000e00000000004000ef96033380077cb019f0025d5d1e0980221779d3b700885de74f200000000001c0000000001e001df2c067f0030d2eafe7800970154c100087662b2b00007cd94c7f0000000000200077cb019e0003be580cee3d09a918f5a528348858c38d48b6190fc06730333cee43549fc8b04c0f5af863fd7875594a6f1bc1eeb988551007a758a8aab052b5ed8eb383e73c1a5b5011b540b67e601ca36d1d4c370334498b9c0b3124c7bc04d861a0084e6586abe34d3135df18b9e8856fffab0b0010ff795f96c52f5ed2ef6c3231293db81845a3415fd880000000001063c314f6b5f11205b7e9e6138d946506501959936336e000000000040001ca7a419800000000070219325a675c0c0d8c2ce33025fcdcd6e98000e53d2108000000000360000000000a18ca82e061318ca82e060dc632a0b8184c4ac757f0fe3256e0765e7e0393d43867c09565422c5804ac757f0fc30e4f50e19fd8393d4386740000000000080000000000f072f2d9c1eb039cc484c404000000000380014b6dad200724d22eb6a839796ce0f9800296db5a360000000001c00000000002000000000010003be580cf600000000004000ef96033e00077cb0196000000000006001df2c065f000ef96033b80077cb019e3ffffbbffffffff7fff73ffffffffffbff79fecb794f48402ed6485fa319b5830e67ae1efc5be7919e20f9f93ccb4439c5c8c955800000000010132fc4ea5f08dfa7a21ac859f047e44b1c627c7227780765b3da116e98132ba3ccc21058fd0b90172e38903dfc1a6ea3216967a4288a1a0448eb07e0c5b865d03ecbe8c3718e846b6e4943e5262b022a97c1160395de419798ecc7f4b3af5c01a4b9874880068db8666d9865e3091b95c365880f5b380b6511e98dc0b740b49c1982fe211ef9cc000000000100c16773c4bc0000000000a0292070e0b8c40625fb56f80a660ef8947056fef8f3e20253fea6ffac003be580ce80997e2752e70daca1927fe00e9af8bf150006661fcb780d8d8f4a44f000c25e7ab600052db6b46c000000000100c16773c4e0000000000020253fea7008c000000000080000000000806292e5e8e38262f80733d006b75d0b83e0000000004b001df2c067380000000001c003be580cb6001df2c06740072f280d22000000000023ffffffffffffffec5bda8faf4c73c5fca3309e2fe51973c5fca3309e2fe519600000000800000000e00000000e00000001800000001000000000e00000000800000000e000000009f37ba4cdb9c7fa75b946b40e138a18098bccdb9c7fa6088716fafc26e327fdde2ba9f40fd05753e81f38aea7d03e0000000001012aadec7fd96e0cc3782986aa22ef230ca86366a61aa88b8e19ef191200cdb9c7fa7088716faf0221c5bebbc221c5bec40aea7d03ef15d4fa07e000000000105753e81ec0aea7d03f70000000020000000000c000000004000000000b000000000600000000100000000027fffffffa7f60688cc3d81a2331ec0d11979ec0d11980000000100000000e000000020000000080000000200000000e000000017ff8b51479e620096dd68ebb40f1cae46c7e0001e3f2b8c14c9a322fd02de78c7d5f0000f1f98e474d3dc357ffa9389370464d07ed7b01f3b00f6914673cee5645a65fdb99fe59806a3083959578b0df4a3784f12fbf602cba1e6ef45a096dd68e8972b000a939c61e3d24723b014c5db3cc382dd86ce47cfe7fde315e9c309bcfe2adf9f9ea8096e25374e382b01a2499c07677936e80511ef67f6d0c781923f3202d5ed1bb7b2c6911e26162b654b5d1e0000a06bc3e08f889557df0c2ba025e823fe7551a79c20e8263c4996d8a9e4b8a6cde4422714353be33b61cfc677d6a6d8905fb1109911b272121340005035ba7d550a4085fc147d96c2a0b0c24cbe0e2e0bd12978a20812cff05c43c8d49371d9060d0cf1b063258205308004bc024c3f81d0dfc943446820e1ad3276e014ee3d84a7199359007f15fabd600baa73fa2100961870649c5a52d2e14f2991bac944f3c07d4b40206ea57454c1c5594a8e6aa02bdc5ba0070c2fda586aed90f17b8190a5dc94be401c6da8aa6032d002d48b0053788dcac3c14014191778678f47731b35f18a3457c4e9c9fb7bbc1fcfc10cba8201d818b8b2a977172ba03c1de9bb5347bd1c247d70b8cd3808111bf9b058dea251174920b0b1758547dc8b94af9d73808e4b7487462eeb597dac85796bfdb54172ba03f59f09079f83548291c07bccd034f3123cb784cd622fc9c205da6f0aecf61c6db15467919076c06029ab37593d65eea938a010ef98036eb5680cbf3b25a16938226f00d8307c01983e96f8a41f43487b71fb90857525af870001a96a61082d0cedb79d40bee3402a31c4d4e90b31ab0ecbd74e44f9ba019555f41450398068e5695f932f62a53554c484917e36dd2506628f383a06334197b77f8a559ab09f729b5fe917fb0e3289187ad5dad4f40b17592daae1177ea1a88c4dcb4289800a7f857603f1048ee2750808fef0bb360abfeeb66700216fa6207e1a8df9e99a840c8cf412ac422d5eeedb854dfef88fc4035947551886807c91c4d0cecc0debf8ed558a04cc0443622cf360878f95f53037ef3f464507746c532010e3fc6e441613c0c55ab402079507e51012e6e0a86609b7091be962470708f9281c0733a7a78cd8f7a8beb102e7840ba008bec86dcf00e8800be6a7ffff77fffffffb7ffe67fffff7febf7fec3b915d2e6c2156681c79c9566a801f941e9b901e5314f84564ac2dfd108058961fd4bf60939ceaab283c2da6cb36804de10f18a077f2eb3738747fb9b76db0300136ad1ae4e2847011a8e686d9d2a10fcf67b3692ecc62f84203e9b17b5ab7903f42ecaaa860ce483f453e84dea12b64649d0ba40f00a6d6bdfe58e2eadbd16a1e55a3461d9806f8f90c8c500dc51433cf632aa70d201e32186a3d27830645fac49e083295420282dd7b07a4980619bdafad80ab2199d1660455dd2f39800ac6181ac812fa009c42807de18965f614758007b2e0183b8363a809db4af52ae159381101ce15802ce57c0084a85ff8c60115cec03c0075038d09662207b35d6580939ceaab28278761af4260fb3d81266010f99b971600deac919ce819b68dabb8e07df46274580b2bae656a00eabd6f4f6e09db4af52b002639e8c80e0001a9686a7fffffffffffbdfc42cea61947ba72c8756027612a5dbf9e2cc024297278000000010b35a4f1b905f50dbb859f288bd3f832681cae38d57acc3b7a0efba98651e21275d7488ea0590eac02d3254bb7f3401804852dc8feff653420562b48237ae532e3b210a71c1c5c886981e29f6475019df9cc96537bf6420e2f692c209bce694ebf2f54ad0e24037e82938e86fbdd8bdec264375035172b1187850cd2eb4b70a7f7bb235d472105b2923dbc00000000d9c30b1189f741497c1096ace476285c8c5fee67d022d8fb722742c45a8495d80104c6bc4f3f2edd00e0fbc9dd8ce0e232fcdd6fe80d8021167cf811fad8a099c78c85767dbffffffde55065773025868588fe43c4195dcc0c5800000000c0d0b11fc7b753dcd948844195dcc065a0caee6032cd0b11fc7b6832bb980ccffd4e6017546c503f8d0e6d4345906a5349b3565cd5c9b3565cd6163940b82945101fbee48ca62783d480000000009f62e4d96821dbc72ab649a5a7bec0000000000103f926430dcc7b9313eec9d1c71beb03f926430fbb1ff70051b04219a1300b67ad868207a966e5fa700c72b8a0f309b5845c75718eaa0bfc842b105e4895301a17460b5b105240fe970038fca2fa9c0e26bf21f7720288b739840cf3f3fba4b07427fc2cd508471abb802070646e1da702d2cd2856300a75cb64fc50fc4a24dd958412965aa62329effc4bd02776da3b0815fab6ef1013aecc2a33c821aa5cc4a60257a0f7cea712ed9fdd8b31183a27ec664df5c6eccfe000000000044680b5442a70722bb171c80912db6e9b4293680bf4c34d0df35545c076ffd96d9f0ba3c5ed6081dd2ef08e8f0f8b763a88b3731af9c1dc6e5b24831fb03c5bfcd60b0cc6c15d6775409590b6cc01765b5237f1512b7ac66e00f809fca481b27b988e8b002eddd1bf30a550ac71a00d0a1dc1a5f05237b1fbc203d85b91adb10f340d583706e10e32eda00c01ae3d4a05215f3e4bc08a1e111a680046ecb23ea2c2576b7ddb83d0e3517fc546f8150cab07bb4488c1361e0ebb9f454dfa76d23f62e53165c0581e663b07dcf047d339848307027a0b40c0678834b40f05638ff47980fa930e31ec00972db850f12db60bfb7f152cbdf67170529940791f147dffd3a440066c0f4f0b3646ad9ca375865aabe7ac324e1a9909b20d92625a201d1a3436e8b04c1c6df44f2cc15effb8400000000004010c9731ebc15d0fd0f12822eebe8b65b08d5bbfa0d308d5bbfa0d414e4e64847c02429d6c97b2a7e4eb9a0b106a8613b1701922f4b37f4a38ead61242218a6934771cdea879a4c20a951d237d010c9731eb319f620f0cd12218a693480ffddccfffeff7b4fe388fff7fefb86ef3980002cadd05d359a6179991003cfe9d9f180c49bd076cfc146b04f0718a4710f4efb2eb31f92c688f66a23469ce25c017cd438f0d2f2dcfcf05a0ced78bb4b9a2988c6ccbefac4c204b120389c0b87eed00fe8f7073595bd4ae09e9047937c16eeb7329bc93912a7f91703752d08175737a44048f956be7bc5b4ce3dddf9d14570fad25641db90982218a6934778c9a7b50d4945ed24e6e6ed468c8013fa554285578458c9ae315f820c0f4cf1906d4ae70801830fe2e25bb08c2d7ac03804e16975be01665f7c59d8245692c03707bc92dcdc6011bb2c8f9ca1a9b390e43d94b402b5b168b269a6f0770c7c5005d10c5349a400394f2497a7144678680e602cf8b1f8003883eeb2687ffffffffffe50800ae057b4b1ff0119b8f63e8801110892c4008884495d523ac94292d3b39639de5a622652d400000000020c8b6ef8f5c25d2a3456e0000000004f3f814ec48d956e80f06fe0a9b88170213d701b123655b9f27f55c7afef0d2c85f880cb47b56c1693a2143d1416cf83b2357369afb1f9660851b0525e23e168f73e01d4af88950b4389878701013d82f276777a0e6735bab6cbf1cb017f0036c2582def82fd80386405743780000000008822ce71f57ffdfbf802aa29a28fdb58dec4349d38dec4349d4cf166a0fe7ba68845c0614ade5b3e20000000002ef145dceeb5ce7d13e47beed0e1b9403e755da461f44f91ee4f04b3dc03e755da460cf08431000e28f5b40fa27c8f87d13e47bebb9dd6ba0278259ee0bb9dd6ba1773bad73e5dceeb5d0ed0e1b93eed0e1b9401f3aaed247d13e47be7d13e47c0ed0e1b940ed0e1b93e7ceabb48e3e755da480678421881f44f91f04f04b3dbe3e755da480cf08430e00e28f5b3fffffffe4bb9dd6b9c5373f383ddf6590a9d7a9cc1ae0ed507179a8188c9fac95b0bdf1145c8fd4813451e99d5af7086140dc6a30c2c21c158c48880c672c1c969b9dbcd3f4c53940098edb292f8d3be6aedb287bb13491d430cd84ad82eccc28066749570d35d8041f5893c1d6b45cf0cc28066753451e99d9df6590a9d1b1d4c3400098edb2664781336a8188c9fae68a3d33aca6e7e7081df6590aa12f8d3be649570d35d52b617be21af7086140cb0a6cea214f2c2c5c880c672c00131db652647813365daa0e2f2e8188c9fb13451e99db92d373b7e5f1a77cd2edb287bb12ae1a6bb28188c9fb12b617be1e8b91fa8fdaf708613d2f8d3be6a6923a861c041f5893c1ff6c5dd8111cfb1810ca2041a04382b188c880c672bc0098edb24cc2806678880c672bf92d373b812f8d3be65a7e98a732edb287bac9570d35d40098edb252f8d3be66edb287bae6923a8621b095b05e0041f589407009a52784ad5ed388a81304d7c12cc8d87c21c158c44880c672bdc969b9dc0ed50717980098edb252f8d3be668188c9fac95b0bdf105373f38407009a52781ff6c5dd4cb0a6cea05f7f7579c65440a4d91018ce581c969b9dbddaa0e2f2c0098edb2a8188c9fb05373f383c880c672c392d373b7d2f8d3be68d3f4c53940131db6525f1a77cd28188c9fb12b617be1eedb287bb13491d430d45c8fd47d501cef7643fed8bbb0cb0a6ce9c4ad5ed384111cfb1809a560118065440a4d4880c672bced50717991018ce57f92d373b81c969b9dc1a7e98a7300131db64e8188c9fae5f1a77ccc95b0bdf12edb287bad45c8fd4800098edb252f8d3be66edb287bae6923a8620d84ad82f1501cef7681ff6c5dd495abda710111cfb17ca81304d7c3037d356c21c158c48880c672c1c969b9dbcd3f4c53940098edb292f8d3be6aedb287bb13491d430cd84ad82ec7009a52744ad5ed384a81304d800a9eb846fffffffffffffffffffffffffffffffffffffff92e821500031b47a78008bc2915812a11684a0dae9fcd0c531fee9e00870561f417a9ee9761b5d3f9a1c42d6e84c0caa0f67ef2a4d60964005ef091c02ed1b12ce864e4bec00b3a747f1b8e164571d0c9c97d80b5a7cfc7c22e7366cf9b7b03f2bd5b06993d88ee9e0778870c2d0f7883f742b1c40635e5582b0bb995f0a45c19ed84489b7500c2f384b861106e77581971e32879fa836896018d94d83632e3c650f58e88b7240fddaa126c6660797de18d94d8370e01349c0013443c8c03e5e16f50616c7562848b6163c78bffedc5a03ab08c4d001286aaef16466da07a66ad2656081232626e40919313716d12ff63ab6fb5540274b3e54be8c9b1d5602aac4f8138d0d39c2201299dbafe9e015c4381f3769125838095ff7c3d6d877f644446de0c036b733098badf925fc25519dd4000e28f5b3fffffffffffffffff2d2a5bc5cdc64a0fb44cdf601baae5861b8c941c8b77a900dd572c305d5349000be10c81b8c9421b8c941f52a5bc6022ddea414a96f1852a5bc5f2952de30d1337d7da266fb006eab9623719283e6e325081a266fb0344cdf5f3755cb0e3755cb100baa69206e3250822ddea3e3755cb101754d23802f8431fffffffefd2a5bc5c415b673b5d0e05f53821e9051dd4b79ca2bfc5895ebdb444baa5608a33793589265f0186142db10bb12441285221d0fb44cf92428dbd13ea24c456aa8eaa37137161b6536932eace866583b707484332b7010acea706934558583b70751466f2735d0e05f3e6a7e6027d449861164a2d39457f8b8a337936415b6741ae8703015aaa3a9210ccada4af5eda189265f01778036075c0496e1285221c9f51262422c945951dd4b76e515fe311466f2743ed133f56aa8ea91b89b8b1086656e39457f8c257af6cf12ea957d89265ef95aaa3aa6d94da4e042b3a9c21a00a7001f27d03baede1042ec490c250a44409f512612c1db83c128522221f689a015aaa3a9490a36f91b89b8ac84332b689f512612b5547531b89b8adb6536942eace86802159d502fc4f47840dca3511e04807045912fe21762484250a44421f689a028eea5bc27d44984ad551d4b9457f8b12bd7b6820adb3a05f89e8f0434014d2ef006c02a2f405cc8c4db30942910f43ed133ea3ba96ec4fa893139457f8c1056d9ce1285221e1f6899f95aaa3aa24851b7a4fa893115aaa3aa39457f8c257af6cf1b89b8b0db29b49a25d52af47a76eb221a00a70bbc01af881b9469003e4fa0447c55c0c8c4db284a1488828eea5bc250a44421f689a021f689a0490a36f84fa8930dca2bfc5ab55475312bd7b691b89b8ad12ea95809f512612b5547531b89b8adb6536941756743447a76eb410d0053481b946a001f27cf23c0900e15d8b0ac42ec49104a1488743ed133e490a36f44fa893115aaa3aa8dc4dc586d94da4cbab3a198bf13d1d103728d24781202008e8c95ffffffffffffffffffffffffffffffffffffffefef053aa01fd106fcccc46c808d225e7cd2c685000a468b5c114608c11a44bcfcc78294c21e01997cab3f8260e130cafd03bcdc7d702d3b002af43f02408daafd702d3b0167c50d80335c6c811b04fdbd5c811d417c316c01ff29aafc612c6e3c36382f400e6a46004fe6657cb0fab44109bef4fc5a1084fc87e086bd65a98b802af43efc87e086bd628335c06d51577c032655c055e87dfc19e69c8061c819c04cefcffcea989c01528ca37c67f407800addea7c27a9fd607f0d723d9c1d46009e02617c9e02617c67a05c2d5ce13dc24da5c77cf0c489c0ee48e77c822c33801c660d213e68edc069261cdc2d9a839c35402dbc759148e00b10ed5c5033461c1f677d10017c218dffffffffffffffffc1270ccef48312ccd28c0ca09a3078e7dc679a79062599a51821ac45d6973ee33cd3c82c2ce1e2fc03eab26d17fc000009f1b2bf9720c6cafe5c7022e5426417c235b87063657f2e3d103ff3abf335b214f007ee1ff88803eab26d10cf844ef579dd18f5e601172a131f2183d6697da7c1ee83f2f846b70dc0421405ff440ffceb004974f54f833e113bd60860f59a5f125d3d53dc323a2dfba5a1bf5801811439ab5f24577d08df355407f80cd5501fdfc11439ab5f0450e6ad826175025887907be52dce95233c87590127f781b419dc6a750845eebe0c4b334a3066aa80ff03355407f7f357db3d643355407f80cd5501fdff355407f7fa8fd84f5202287356bf08a1cd5b011a8faa8e8224c6d9abcb36f99ed0224c6d9ac0e9f67c6ff9e3344435f1580eb8283bd7ab973d9aaa03fc0cd5501fdfd9aaa03fc066aa80feff355407f8066aa80fefc11439ab5f0450e6ad811a8faa8e846a3eaa39d094c0fd87425303f620915df423750845eebe0d0091af4707d564da20323a2dfba323a2dfb9c64745bf740c8e8b7ee896ae89f2e0c8e8b7ee464745bf730c8e8b7ee4323a2dfba31b2bf971d8d95fcb9031b2bf971c4974f54f831b2bf9720c6cafe5c731b2bf971cc6cafe5c83717b7fb9c4974f54f8125d3d53e04974f54f8125d3d53dcc4b334a30312ccd28bc915df423724577d08e00faac9b44312ccd28bcc4b334a3024577d08e0915df423707d564da1c0faac9b446ffffef3ff3ffff0fffffe600ffe30003ff80026c8e83f16067c2277ac133f86e80818d95fcb9031b2bf971c5f08d6e1c0c6cafe5c71b07b3f1ce4cfe1ba01d30ba812c399aaa03fbf0c8e83f15e63657f2e3c08a1cd5af8cf844ef5818d95fcb9066aa80ff012c755c1dc011439ab6019f089deb033e113bd5ccf844ef578cb25b50673355407f8033e113bd60cd5501fe004974f54f73a29ed033e0c8e83f16048aefa11b9561128c68212981fb102c2ce1e30024ba7aa7c00cda90f8f3c83df2970125d3d53e024ba7aa7c160e24318f87d402fa0e07d564da2023f47f6a00915df423707d564da1e3355407f8007d564da22a7fe9df637ff8fca9ef6ed43f3e707d8d87a496f80fcf9c29d9d7a496f80aded780290e7fc0000062b3e32159f18c69232c5b139050291b9e7ec0c6098946585c400521c1e8887f241838474b772f1417c5fa7ec65ad4e49da0c393b2a06fe7c0f444405e282f0dfcf7912db8857ada4314f430a3a9fa6e3320a7877e6661005715038c53d0c629e885e6eb02dfdff9c5478d3350c83d5fbf1519782113b519f0ffe6f1dae16f1d0253739c86298c94dce84314c3a3c35fce627205804c724a8b4232df50e17bc624a8b5385ef212c5afc940c9a6156700c27478834980c4ee3e62772010692f93eed513eed4e4fbb54200107a00108080041e314f4318a7a21f6b9d0fb5ce64c5f2f262f98051d4fc5465e017061f00a43811f241a3e482eb3769023e4832cdda38d75b128f920b11f24208f920447c9043915a755a07c0e4569c722b4e3915a71c8ad40759aec5834300eb35b0dfcf80b068703acd761d66bb0759ae14fb73c37f3e01bf9f00759af83acd8037f3e01bf9ef0875ed0875ecc21d7b40a99bf054ce00329a400f095e0a99c0054cdf865347c194d200f096003c2578329a38194d1a0cf08f06784800290e0194d1a0ca68e067848033c23c0290de00a4386ffffeffffffffffffffff67efffb7fffff80019d3dd50695bd18cb66019edae12caa01cb8706c269289a0fcca34f0c186fc4a763e02762ec1fb4ce1f57cedcafe8007bc19edb07b646d234b70430a1c41f3914003e1653f01e88880e1f581e88881e8887fd110fc83497e0d2600e1f581e88880e1f5812dfc6c3c258020d250a8653033c240ae334038e4006fe7c098d14151dd406fe7c06fe7c01e12bc3c25801e12be1c4abf78b13c0521c03c257c33c23c0a437cb29f800290e1f7fffeff1bffffe53115315755422a62aeaa8a89777712e6c4eed5b301207977ea0240f2efd3454c55d54f153157554115315755398d2c866f8634b219bde0903cbbf4d15315755422a62aeaa776f1e6a33f512eeee260fcad09b3a1b13bb56cb0481e5dfa60903cbbf4c1207977ea7983ffe69e2a62aeaa8056ca7d38fbf591f046e0a89777712e018659655d18ee3a1a4d86dc6a25efc0b46a2b2f0f2c48e7ed29c69ba3aa38cf9a0ef71005dfb5284620e12a977a17167eea9182619c98f94812ef5dbfa00b65c58f523f04037940699f69a970177492790625949be5ea2f3948085a8fe8333e9200481e5dfa602ee70fb422e316a5ff0a7b02e667c0454c55d54e5baeeedfd11b9d45f85eb59045b4d31bbcc486d18211b998bb74ab8fda8df9c7de6d847886099105d4735b7afd6f7e6aee74139b68ca16c3cb19b43308023ef8dffc72a4d5dd96a0dcea2fc2f83446636a9c3bbffd7f53456906df6c8e8010816f1c7de6d84767b181ac5432e57d37ce780ebdd97de148ff85c6e028ec97003460f0c6e90405a8976edc0a48d0218705632a2716c415d7a5bc7a0c2d6b5b5070d0d33ad602f1442d0604e555d6738272508501805dce1f6821815d7a5b317167eea920de1254cbb811cc20df5c13ad46bc03117cce5f8b0df309ff0e02f99b687103392d7beeb34817743ed837ecf0b160491a2346f622a62aeaa71ffd6c98a40875a50991c0481e5dfa800016998e2007fac5d90806feede65c01fbde44804e9b141d8000dfddbccc13a6c5075fc454c55d55018d2c866f81dbc79a8cf85b63802ec92267725486657830f3d8347bd3f384191e907466208dc2950de2bf4e932d800dadb15f28f4a05454e1121c34975e06980168a316db042e37aa4e7d5a8dc1b8711519ee0f7ecb16016edc844aa0ba3fa166b071bbe8559601f5ab90a0011687abfc016c29e6c6020785e38565f366e30bc0240f2efd385b63802ec45975c1e31c189cd84fef331747324e1a0b4ff6b7c74e60c5c5e48a374a9133318b0cb2f9a7b3ed51e22438692ec0890e1a4baf47b2e1bac00ba3fa166ac5eda504270202bdb1e880b0e05c3b5a19e6eafd6c362776ad9801f5ab909f0d6439fbcc08428daeacc1832e86726241787161b0240f2efd400005a6638401feb1764400a061f438007ef7911f93a6c5075fc0140c3e86e4e9b141d8001207977e981207977e9c0d85b19ef9ffffffffffffffffffffbf6ffffffffffffdfb5396e5398cbc2c409646e0927598ed9f32bc1879ec0b5fe8b61dc0179a365ce2e6f38fef782b1b40af00bfe23bd25d320163cfa851502304871dcc19554a1a245a55070e8621a142e3a73062e2fb63f678a462dfcb4601de7a42beba0e81feecb4b8351989b4201a538ec1c0dbc2c6bfbdf20d510ada03a73062e300e9cc18b8bcb9f906c6c85cde71fdef0099c5a90400190a5e4f001b5c630b60102e9c6b0008174e35793e77f790c13cae46ce464e9b141d80049856715d8253af920c031a590cdee2561d96c2f362c409753a3d5abfaaed57b728571818b2190c440b5e36bdd181e5e394fb00ea9a637162e98623c3c100595e1e9856f47fcad0177492790649a65e6fc348435f50d21f4abf1dcac2c7439d9be16bc6d7ba4277d1f8a48003fc2bdb7c541c04f4083aa95c8d3f0028187d0e00140c3e86c0903cbbf4e0481e5dfa87fffffffbffffffed4df4ceac00353bdaa68072b3b2a02e2bc967ee494a91ea740472084b6a741df4e37840c857ece65a9ded533fc12577fe8017d33aaffe967d06c0816b81dfc0b83215fb399bd1c2fea00d4ef6a99ffc54b1df63b959d950185e06c195dc2bc967ee44190afd9cca9523d4e7f8e41096d5083be9c6f04190afd9cd7f83fffe9e1f81550e007067345c7eab6df04f00698f6c51df85c2e827110379299f5d63e5cf5733f0f1b5568f61596c33bf00f4b5970a6e4e5fe313da00490f071e273ea8051d1422d3771564fb79906d71e34e3dbd589ad25e3f00da240b99c806b016bfaf01d703d7d390495dffa00c838b9797e2c5b03d90e0190afd9cc888fc6598791c691aa9feb9f53365c052d74e55d386534ee5778dbc4b75d6a6b412751005bf072364008d607c1800bcbdb5f0fe6219cd7b4037ea05b1824814d28a4fd7c3bd284ee098426f3977b97efb98e14a6ecd51107d0fa47f7e80df1cef18115fe0f76184d2c295b5c653c69cf7e40b7f7b3c33409f5e1df82499b08dbd6e87e55f164192f8493b6219cd7b40042eb021a306a2ea9ba4005fa1e487f37c24d19d013b639756504478fe3a5029a63084c72a51513d8682d5dfd27115410f311d63112486de81a9ded533f9ef022e5a1dfa6c95d6d802f7bf87bf4e1aa9d4d4158763f238ca0c38a399002ca5a7b84017bdfc3df89f568759fc342a03811e0b7aea1e8d10b454eebd801969dc69c07a1e0c1f6020c27948f0190afd9cd03b3dc52f183efb38fed22fa6755fff1381d3a0e11f3931ecc005f4ceac000d90476e5bf05f4ceac0005955f038744b3e8360400cc888c2780ee723b414017764dee1444a3972b48418a310080225bb646e0029be71c8896575aec1fe14db7b284008600b63cf128efce48fd0bad4b067e15ceeff9d4061ad12a762be366f4efc701df8d57f67ccfa39400556fa7c741b50b4c8c400cb6b12080054d1009d61ca719d6a810e2bb98b9c3ac0de62662a1387dd4312088367ad80bdefe1f008e886814fe0bb42152802a8f3b6f2b8468e818800a65ba2c50015e9b228bc0f6a3982339c29d3e6c015f1b37a78085d6a5833f1c401d72d60bbc5ad61dc4ec32fa54e29b6f6508004c9a67029a5be725ce3c0eafef0c7a1c8c61eaa022fcab929384c7cdc201cddd34e59c0052d87482903215fb39a02fa6755ffd119cca16005c1faf32bf263edd516782234933900418a31007e10e12bd28010628c402003ca3c738d81707ebccae178b8800f40473193380ffffffffffffffffffffefffffffffffffffffd4d95d6bb07f17d33ab0001e02d4fdff418a3100802484721bbb0f737aedfc08f1ddd0402fe6909e801b92944b7b9c6caedb833268b8e2403a08692f54adf28bc9583d0200a75708f1ddd03fe923051d3c73b275a47b8c063fd13f23c77740ff97e53df0401e02d4fdff79992d6b3f64c8517c0011e3bba08008f1ddd03f5b96586d3f11e3bba080048de34ef876a2aa8d6f0076d3edef10d2025b980e8bc76e505fdf08ce3c2d764febfb20c51880406b09d35b3b08f1ddd0402d0538ece010e673c893a0fba199c86776194e63c5ae84a44c471a3aad6f06b016bfaf4de2ea962b4cbfd97f17efb2a87a282effbe59d7360a9538fc367b7993e75707ff659b48c8e67bc44fb683d8b7865c69eb0406b016bfb0879346fae37260821b7f28aeabf144544b4ea6d007d0fa47f8259f41b01f3559cf691c178b8800f37fffffffbffffffed4794e0402410b116eda3050d41c04de53810090bc125fb8ccf6dc67d90050d41c051e5381008f794e0402410b116eda442c45bb68c143507014f29c080481e5381008ffed6bb6f5d0b116eda4339c9675a0143507014050d41c051e5381008fbc125fb8d0f6dc67d8f050d41c04dfc1bfff4d6bea0c06c12f430a059e8588b76d203e2e586e7b96bea0c06c10b116eda3e306c4e963f375d236506048633656bc4612481be6201edd6b341e5381008fb51221c0fc0794e04023e5afa8301af5afa8301af8794e0402418d4c39e20810b116eda30de67010338f29c080480b5f506035e1a898fb05400a1a8380a13aff3e5b3cce6a6cd91ea3dc386db035d5ccf7a9848633656bcfe583c5a20c22fb96e3f2a8e346b70351221c0fc0ce6a6cd91e4ebfcf96d0283362e4be337afb70f7cbf604c1e260167b6a80c454393753a39985526681e5381008fe0c3ab36ae06406e9cc87ad7d4180d8024319b2b606d135097601836274b1fa6ac0c7762156c29196566d1350975f4ebfcf96d01bae91b282c24b01a40a06d1350975f25d8915e0c0b1f7dc383132127755b8616f7b6a0b0ecc1e4585b20374e644320374e643f2308569ac01e5381008faa6e94a61fcda26a12ec01e5381008f71a953df744495cfeb46cb5f50603601e538100900da26a12eb842c45bb6902ef5c5ab381bcce0206706d135097604cdedf372c1037dd361001435070133689a84bb01b44d425d7c794e040240da26a12ebf6d1350976012386d5affd3aff3e5b3e3ca70201203689a84bb007eecdea26c1e144175f010b116eda43689a84baf9b44d425d80da26a12ec0a9ba52987f3689a84bb0030eacdab80794e04023e3ca702011f1e538100901b44d425d7e2d9b465fc14739f1c61f854977e280042c45bb690b8c4735379061c8c423b5c6239a9bc07eecdea26c0a1a8380a063f61c4a3307153b06bdbe1e888bd41f0f4445e9e6d13509760854977e27f8f29c08047c60d89d2c80885824bd381e538100901b44d425d80da26a12ebe2bf5eb137b0f29c080479b44d425d80976245782e5c6239a9bb0228fea565a9aae96f72132127755b61844f98e1b3910492bd80257cfc2c70050d41c04e8b66d197efb2c6b963580c1b13a58fd10b0497a6e8b66d197ef337afb70f801147f52b301b44d425d61337b7cdcc036c4f1579ffffffffffffffffff7fbfffff6efffbdfffebd4e0d89d2c806d1350975fa39cf8e3101b44d425d7cc1b13a59003ca70201203689a84bafa75fe7cb67d9bd7db87c13aff3e5b3f3689a84bb04ebfcf96cfe1525df89feda26a12ec048e1b56c0021622ddb47c187566d5be306c4e96401218cd95af830eacdab7c48633656c00c3ab36ae01836274b20308bee5b8fd0b116eda400c3ab36ae01836274b1f9836274b2016bea0c06c12f430a059f1e538100901e5381008fc794e0402402bf5eb137c2b226ffa262ad85232cb070613cfcb6901c74a5542bf5eb137b8afd7ac4df0d6471be9860c3ab36ae01453ff571210475960f8d6bea0c06c02de5adb6173521f1a3a3b4b83416f90f29c08047e2d9ce1462815faf589bd9ef5293899ce3af8bcf7e3f2da2e1482932ad578a042c45bb69042c45bb68e23e8cebb70099bdbe6e5bfff7f97dfffffff6a734e17366f669c2e6cdffddd33bf41522fd141e8000ad148f0000b2006010c550542c218afa5c700006c98c80003d6c7de000119fe300019f090c0000e5ff470000166d020009b16dfc0007c3ff60000166d0400015a292000016400bc000059b40ffb65a9c9f34e17366f0197da309000cbed1847c34e5f1670003306175af0660c2eb6018dac7f8a8091f1005ea003310e8a3f247bbf832f852a5d9661000051d19d269cad42f8b69cc5f97ca0984af3f3ccd3a3a39ac469cff1495f043502037209844f986bc4c260ff00600015a291f0001ae3d800000a50366c000091bbbc669ecf0fdf4cf71660182679e45443c669a2c1b000001dc01050001505180000150517fc34e53f669e69cbe2ce0040873a9000069cbe2cdfc45aa8fbace0001865a3c0001312df40000fa2d88c0001a30d6869cbe2cdff34e5f167001a72f8b37fc2b3875e1b61a72f8b37f17e10b30fc0311c0281140007ad3fe800027c76d30000f0420080004d7f3cc0001d1133000000644470000986596000034f38f8d397c59bfe00007ecacc34e5f167000000246eeec00020251de08624f29e704315f4b8e0cd42d69e96012888a008cd4029b00f000167b893b34f51891a533d8a0a4600001ddd70800026c5b800000ad14900669e40e79000014e8e470002c12b798000404a3c000006995ca00069754070000432d6400001218ee4000539b016000699d5dc130b0f31e18000b2baba0000a828bfe00054145ff39205c0ef20985533743c00016400be00000814670002a0a300098574add1c000321b59000006f6d330000acb6b90000aa2e5900002cdb6300001588fdb0001162f19800054f93600004ecb6300001838713000069e71f00001fb2b3008635052d60002ce04b300006f6d34010c57d2e38000135fcf200016aa60b0001162f1a00000a577cc0001a79c7a00007ecacb0000246eef0000404a3c00000deda67fffffffa3f8527fdb7ddfffe9bdf7df156afae53a30d6b9a736487b6ccd34fe3806669bca0bb334e61bfaddb4e74a2d940cd319f9650d06766eb68334b4462da000019184ac000811e25e0001af50dc34e59c3f439a7339f3d8dad8f933558669e386fa8669d336e441a7323475dccd3c70df4e0000aa4f7700008280b19a7339f3d8c4c2935b95e1a73f9dc6f261399b3bf8000cee5bc03b63b88b28294522eb3b941bba1e7190226578840000404a3c040892674dc00015441e40000219eed0d39cd7372843c5e56688000192e4ab876c771164c00007e85ae0000c1e617000048ddde3b364717daf1feb74a677e0a34bcfcad778f012cc51d5b4efc14697c713b926a122461b3a612cc51d5c7f0000012f66a2e249c00008003c0fbf3586ce38592d5783f215629403f5711dc43f21a71fb07e3c777bb0005ab8ba07e6f9203324478ce98c0043077e03ef9c64160fc2a208373f2498dffd3bf5de4380016ce371cbd7ae6cc7000d7f57807e3ca7878000ab587e00037e03f700034288009df76386f001b3493905efad4e504703c8ad000000c4910000a52e1e00000448d3001b03408c00008003b3f3229b84c0041c45f42f46fb1d10fcf478a641fa65ac1cc7e2be71e048805fd73c000000baf000031243c0014a5c3b0010c20e40004242ecf00003152fc00007d17b00107117cc0000300bc0017f75ab0002b533743f3268ff2c000d3a2bb3f3255bc300014ed3cf000404d180453536bff2f612a285c3315612a80e1806e2900043077e00010c1df7c0043077df0010c1df80002ad61f8000df80fdc000d0a2002f6665779d1657adfa8162f8606fc00156b0fb001ac5d3b00055ac3ef000ab587dc9e386a0230010104bd00080825e8000ab587dc00156b0fb277e0a34c0002ad61f700055ac3f0002ad61f7000ab587e0001dcbff800156b0fc0002ad61f7000ab587dcbd2265e08000772ffe0001dcbff8000ab587dc002ad61f82f577f77dc001dcbff700055ac3ec001dcbff80c9b6fb84c00156b0fc000772ffdc326dbee14fffffefffffffff0daaefff00defb0002b5000268ef26000047794000037148000011de50008267ed80000c607000152bc8e00007e8dbdf9386b8a0002b2dfd800003f46e0fd456e8c0010876e96002b6511f0020d94238009f7b33c0001fa3700054af2370000c607000003181bc00006e2900000fd1b70014ec81fbf3171d3f1f98ea6bb73bc60a790000063038000043600c00018c0e00000c606f00007e8dc2f5f0879acfd214d36ebd17b8faf00214cbf60011bd3d000000b00f8001d73f7c2c41981643f2a93594d7b3f844ae001e1378c000e677201f99bfc65000018c0de0000c6070000e6772045873182c0007535c6e58a0a42437ffeff2fb5fffd6812d9ae6e40b38aaa0627102478b7fc4c0003a591e0003eb66500008c031160008feafaecd4ccbaf659a99975eb8aa107775f154b0d9e7048f16ff8a59ae6e40b3b35cdc816915540c4e222aa8189c3923c5bfe27123c5bfe28e0fdff027b3676f7b70b3649063cfa55de9e9740f400c0fbfe925fe068d0477413ed75acd86c530be2aba15fba0508d44e31a365644d8208707d1334a06bde2c2eb659b3b7bdb82cd9dbdedb83da0b2a05c8aae857ee8123c5bfe28091e2dff13801275f3f7d7c89725d2166c920c79f044e4db27a2ceae247043963e03ecaf71a66a7abf59b3b7bdb7d9b24831e8275b19746be8ee827daeb9a9f467ea8455742bf7408aaa0627102ece9093f90bc399d4afacd86c530bd2aef4f4b9f237ad1d60859b0d8a6181a67ab4d18fbb78e72b00636ae776b0477413ed7601a6f130e1fb04e609a1e8ee827daec8aae857ee7c3455a4279d155d0afdd0123c5bfe2722aa8189c4091e2dff13ca11a89c632508d44e31a0e0fa266940707d13349c6bde2c2eb835ef16175b2cd9dbdedb966cedef6e08aae857ee8455742bf73091e2dff13848f16ff8a00009da60a8983b79aa840005549a99a9e90c081413073ec6346a2e46ac3bf53cd1cb287a8b7ab252000008feafae455083bbaf22aa8189c4066368ade4c4861c79db8a2d8febceb53d218102782aa3bbbb6e9505b969a09ad62521d3435fbc0f81d171d3f91006bde2c2eb73217df26e8493330b4d800027daecffd14bf8f17e0f682ca81722aba15fba115420eeebd154b0d9e704555031387123c5bfe28091e2dff13c33116b0e801988b5873f0406c16825a1afde07c1145c74fe44035ef16175c12165ba2e428b7ab251ffd155efacbf45c74fe4401af78b0badacd86c530bd66c3629860455742bf7422aba15fb9915540c4e208aaa06270e2478b7fc4f123c5bfe2837eff977ff7ffff66df87fbbf7fefb7fdef00014d68d723f500fd63ea9d701218d951b4145c74fe43e2822f6b8118348f9a5d5659b3b7bdb828b8e9fc87e33f6217bcf97352b4926e5171d3f9101206e85eb0060768e590b90ee2b84fe05171d3f9103caec682d1ea7da2703d428b8e9fc8810d1b27392795f78b84b9e973728ba442d3f2050f5145c74fe43fa8b8e9fc87e5171d3f9102cd9dbdedbeb3676f7b701b8731159d00d23e6975594f53dc9f1e53d4f727c794f53dc9f20477413ed75a2aba15fba018dab9ddac11dd04fb5d8455742bf7388aae857ee8091e2dff1386bde2c2eb607b416540b88aae857ee8091e2dff1406bde2c2eb81af78b0bad88aae857ee822aba15fb9848f16ff89e091e2dff143fffffffc07feed80aa9f8ada597ccf847b75700ded69e513ca7e5c4f2d4a7e43dc499df7a823c32033e0f2e4131f7a823c3207dea08f0c7e6e85f5dd1f67c23dbab8037b2e9d67e29f8ada597ca7e2b6966033e11edd5c0cf847b756f1bdb540c0ac37b5a7945000004020f19c1fbff055bba1fa4501a54118537f0a1ce0c7fb0768ac8c144976c2821ff0a7e2b6965f5dc45a47a0c8040f1b750080a19a9f10a7e8d34f4720116ba97c0202866a7c3098c92e28ec2873831feb4f4389be20012b746344020103c6dd3d6dc25405ef437945a8950a7e2b6965f4f4389be200e5719382671250c20fee08040f1b75004add18d100cf847b756f29f8ada597c4f4389be1f0809f15a9fc8040f1b74f300c96266806ee87e913f5f33654ce51b5c7cd38b329f8ada59802873831fec0a1ce0c7fac768ac8c1433db2ee9e2508040f1b74f29fa34d3d1ca7e2b6966020116ba97c08040f1b74f080a19a9f0c2027c56a800001872e3a00004bcee9f0000284f511250c20feeba3bdc8996a143c3b42ebf4523e96194c00c4fa414b4a95b8311004de0d468db04add18d101007d267fff602f860dd408040f1b74f88f97d9ce738ddbf62c974d9626708fe51a8cad11404dec1557f03b2ac9542c0bc78480fad6c37374eac4f4389be1fcbfd8cf533b095b54523bc12b7463440095ba31a20012b746343f97b74253df0cf847b756f33e2fdfe27d80be1837508040f1b74fc8040f1b750300c4587c5cc035d30db83fb6755d2be3be7fc6d304f4389be1fd0de516a253437945a8950bfcdd100fc04add18d10012b746343f63d4931d9accf847b757033e2fdfe27ccf847b75700001df20cc08040f1b74f20103c6dd40c035d30db8300c962667c00037a7417001ffe0a2af2ebefdffeff77effff7dccff0002a820f49c34c2083d270d44943083fbb27a274c433f4f44e988681250c20feeb05c9c29725e7a1c4df1004f4389be2002873831fec4f464952b014fc56d2cbf4943083fbad3d0e26f880988951926b3b735733bbf9e87137c3fd3d0e26f8805dd80fa8f9c48f75590c0976c2821ff10de516a254976aa0f3c4c2873831fec0a1ce0c7fad4fd1a69e8f53f15b4b30000061cb8e80002bf948fc768ac8c14320103c6dd4000057f292020103c6dd402027c56a7f1da2b2305117711691e8320103c6dd408045aea5f0080a19a9f10768ac8c1433db2ee9e2508040f1b74f20116ba97c08040f1b74f00012f3ba7c4050cd4f870809f15aa000000a13d44067fdfcfb77ffff8155476f49f762a3b7a4fbacefd85fc25677ec2fe12c052360b4462a3b7a4fbae41b43240308c79b2b243052360b44600037aa0a6a3b7a4fbb0a8ede93eeb38ab42b76edc55a15bb7838ab42b76ec77ec2fe12b1dfb0bf84b0f4f8512660b7ba3cdcc7c9814cfcee84a993f2498246d423a438130299f9dce54c9f924bf141d567d6d0458f3c2ed82a3b7a4fbacd9efa29cac1163cf0bb5d51dbd27dd85476f49f75c4c0a67e7737156856ede151dbd27dd72a3b7a4fbad3c0363068b1dfb0bf84ac3d4c4acd7772720097c10a8ede93eec260533f3b9c9814cfcee838ab42b76f0e2ad0addbb1bbd22fe9aceff8fb1f18283aacfad9c77ec2fe12c38ab42b76ece2ad0addbc1dfb0bf84b107095bc95439c8c5c0a5c77ec2fe12b1dfb0bf84acf4f851265f260533f3ba04c0a67e77391b508e90e09814cfcee7130299f9dd12a64fc925f141d567d6d1fac9bbbcc3811527cbc30507559f5b31163cf0bb5ca8ede93eec367be8a72ac458f3c2ed841c256f254d07095bc95438ab42b76ed07095bc954a3c5c9add4dc55a15bb782958300411077ec2fe12b1dfb0bf84b1880dcaee0082448e84aad07095bc9539aaeb572ef0e2ad0addbb3435d8d64b0d0d763592b620372bb8002776d5eb7775f82fc89ff96208280a84637c0d378ca560c0104313bb6af5bc1379870f84b1dfb0bf84acd9efa29cac1880dcaedfc4ed12a3efb0a46c1688bd880dcaedff8fd10ca0b5107095bc9540d8c7e1c09d6096f50287620372bb7fc507559f5b43435d8d64b107095bc9531a4c43571ed379870f84c1dfb0bf84b0d9efa29cab4a303336ea04ed12a3efb6f5ffe6bbedbfbaefaee7f37afffb4f2bf50002a8384ade4a9b101b95dc01880dcaedff848b8a1d72e7156856edda0e12b792a8c406e5770037c7f86bc4e1b18fc381468c9b1c9850122e2875cc048b8a1d7301b18fc3813848b8a1d72e1b18fc381406c63f0e04e1b18fc3813f156856ede0e2ad0addbbb8ab42b76ee7156856eddb8ab42b76f07156856edd9c55a15bb787156856ede1c55a15bb76570f1428a99477b545906491bd874041b3df453956491bd874039b3df4539588511f06499c288f8324d0491bd874038efd85fc25631af568809a1447c19268491bd87403b04202154be491bd874040efd85fc258635ead10140c6bd5a2026efd9b45f6deffbd02ac5114c09f186f0186a9614aa6807bfe6ff7bfe70020a9a347bfe7007bfe6ff82a68cf41534680b88f482954cff41534681711e8f007646b0e7ef540e49e67c82954d001e289ef84f8c37c4781ea6766a9542954cff85ff9d9c2ffced00186a9606203aa0fda80ac720d6d80802d2806dd9c40a5533fc2e7653617fe768007646b803b2360a5533fea55340032d306f827c61bc1d68b80a5534000d503a02954cffc52a99fe12fc6e0075a2df9aaa059c3540e7e6aa816814aa68000c354b0cde3ad81aa07402954cff88f03d50a5533fef1a4a2b0d5039f96ad77c0d5502d023c0f532954d0005ff9da115659805ab5def0bff3b385ff9d9c13ee43625fca4814aa67f81356dd04781ea62954d00049aaf785ff9da014c18d817fe767007646c03ac28a00dc868600ec8d71e58264395fc1edf2bf83023c0f533de0f5230aefdfc28906d638092c00bff3b40bff3b3c2ffced078abd03b66f782455965fc4781ea838092bf1c04960150e92719bc75ae38092c006effde2c011abe9add88023c0f531c0495f95f782b0e568aae2ffcecf17fe768058956e02c4ab6e3c293e8455965f950e926e2acb30023c0f53060d8d18e024b00701257e72b45571dfecfc22acb2fc14c18d872b455801f31b905ff9da02c4ab6e01d91afff7ff2fffffbfbaef8eeff77effdb6fabf50001da5534008ab2cc03bfd9f7635835c22acb2fccde3ad80c4075414aa68022acb2fca874938f1a4a2b22acb30095467bc7cc2d28c2bbf8052a99ffc55965fd15659808ab2cc01c04960060f2a8d1565980766a953455965f94aa680077fb3f08ab2cbf24b09238e41adb02aed56025fca483b354a98a55340005cb7660eb0a280bff3b385ff9da05ab5df072b455722acb301054d1a02ffcece0802d280b9d94d85ff9da001d91ae09355ef0bff3b4029831b02ffcece06e434300ec8d8003b235ffffffeff87ff77a03bd5e0f46c84619dda68c25392778337ae17eba76f5c2fd750b182ac2592befc00d5f99f6cdb1e4220bc002535f7e006b0232bbc5da39105e0012a0e6cb5013d81a2dd45857df801abf2befc00d6008c33bb4d1c8caef17690465778bb47025392778303b874cac547cf5e9b3ae0c4c169ddb16e01293c226d1bc0e055a1fc2ea7604a2ea126531bd70bf5d410bee1337ac38a699c6dcafbf00357f57df801ac004619dda68c078eaa32488c491e6e20232bbc5da42312479b87c8caef1768e094e49de0c061cab23c8071568ffd90511d118d7e0745e144b0080631b391048653c86e008b271d56015fd4c362c06260b4eee0ba9946943c2ee5345b7e571b5960de3211aa38698b76d510b9817af2fba4808382d8b970038f3a0842bddbe7c330103aa117185a6b67121f736ad84cec2312479b880deb85fae9e8c491e6e1f42fb84cdeba254bf624d08caef1768e4057d7ac742791eaa064000238dc97c93fca50cd7002dbd095746248f370f87a09bb3f0c21f8e76d165a6b67122046248f371022be722ba4c58c15612c8266c02ac4b2d80a764b402953ac1c3c817fb40c661f36561a931e481f1c8d87cd79269810d18e2b9b01f1df73e5013877a114983e94f59cd06e8fc9179e4280bff24c00e7da94631a59e1de8e0a158c784afe2febcf07b85001db559feec9f766df15680005303e20862112d65ff1ff07461a04cb00fd40e6aa000238dc97cc22db6333daa3513feacc8f249cd7091c44bd360745fda4bdc00238dc98041b4522ecc7cd79269801424cad710dd1f922f3c564f46bcce38efd028bc0e6becc56e185eb825402f5e5f7491a59e1de8dda59e1de8e03a5663604c8e7c7bb4ddca796ccbb10bee1337ac36c37bd1b08ae3c9beb03e94f59cd0b36dbf940c20e0b62e5c36c37bd1acdbb338a89786f58051934084b8c89dd535d54d8ae2f1ddc20c0082d0ed6600416876c1e0c18e47e0f060c723ec014b5542d600a5aaa16c7006e1014e00416876bc9a0425c642bcc0e9301f1a720c2833ebcb8d8d0bf5df0a75ce613baa6baa9b180105a1dad200c43964420fbfed176d200c43964341f7fda2ee025373a0147180105a1db083effb45db092463d7f71934084b8c830020b43b5d934084b8c830020b43b60600416876c47d7c97ce01aebe6bfdf7af2e36342fd3baa6baa9b4eea9aeaa6d1f5f25f37f0f060c723ec0008105f60af2e36343003c1831c8fb2bab69ff0f1ead69dc6f4235ed3739ec00a5aaa16c47d7c97ce003c1831c8fc47d7c97cdfe3ebe4be70047d7c97cdfc5f56f8e4a817d5be3929d1f5f25f37f0f060c723f05f56f8e4a747d7c97cdfc5f56f8e4a81e0c18e47dc3c1831c8fc20fbfed176c47d7c97ce00e6061d0d303accdc862347d7c97ce00014b5542d86f5b5ee1be0178e0002004268febb0020040002a8faf92f9bfc7d7c97ce008faf92f9bfcbad3e096ee2fab7c72539923e530aee2fab7c72540001020bec05bdd3832603d5ad3b8de841f7fda2ee1c925b979161e0c18e47e0f060c723ee1e0c18e47e07599b90c481d666e4311987421000069d8100abaf55ef8001f5893ad80e9dd0a486c6dcbea9a0000da9ea3a267567e9c19a94d9cdee2aaeab39d80022c11bba0001437bea0001b29c256000b4460004a7ffaee740003b284d20002a2c300e0004220b108e43e8a7b1a81251f295073bc2c404e0004c466f71b855160cc14c4d0471410ea30e5786cc4fb8d1b8308bae5ce780184b8b56c00046011d020b8e55ab71380363ab00123f9dc13c0041c83431fffffffe9eb06900000dee724c0002ea239000001d18340000307dab800026caf01cdfba67cf8000087c64800003a30678000183ed5e4c34efbdde5542562218000009b2bb800004d95e00005e7f518000f4586ab0003bb0bfe00011c07770000cc603e82445ec2b400003305c79937d06c637c0000703e20000019aab40258bbddd7800000b6853ffffffa6e2cc0600092585de80019763498b6dc3c703800014bd002000113aa3a1800042dc2205d73af1a358001a740cb893cae5f20a235d8bda40e0001fb9c8e8004a04ee68000a44d12dbd27f5151c000103fde7f800139e47c131cdeb2ead8910a77af369d5fbb0703000108fdc601925fad7438c4081232ce019767904c000129bb288000ae548f3800003d44b644d0a6e20c00027c842d600032f99618001a7789b6000b6daa9c00018f27568254c50f4740001f2c95885d7b4e6fe980027fcf12e93d1c2e62a180de878599004c9e922b80004fad46000069a455b80013cd1d68000030809980021be1a1000052010a1800001ad24600013f87378d991b9640ecbd9f36f08000040345d71a4d10684632f57c02bf8e63bc1b8ed80005a733e62dce8f44ed931e75ec4f66033c6304007fd58c30608ba4ff92880000208a31e000686c68380022119b68000281571f800048afede0004019ed400001f9d2ee9733c4c1df8a50fda4d7842caea03e600000d6dbe840d330765800be2a0688e7b0b50cb041494defeaae0c22209dec11333556bc05167c7e63381dc3a996c0003fd1928e0001ed128ae000ac5ef0380032cf18e0000760b43a00017642eb00004c8e4758005184593600001b5d1d8000ea6b5e094f68ed1be238a4fb9bbe298126cd7a072249d19ce0015f6327a00070d5861e0001c5cecd8000ed422f0000f8e66740000d5cb86000029b5efd8000e0a5d7e000028407e17df4ad2d5e55d7228caa00035f4b2f6000871e7e400016383658c0acf5a86a24c1e7a30ce24423f559f8648cdae6e68e30193735a80b47520b0571b83ba3f98ded1c7b88352656c628054613f1dc00005446cad80001564478e70032a8740000a22cb0800067830c40000055c5f8079759f0ee000042b145726233b9c5bb0296f32e806a5c4e2ea99d61394aede54efde3fec00019a52c100002df3c8b80c00e442164065a1059e054ec0ca120297f4870260c5eddd715e13d6e767b2291c2df49c60e459147ff81c0019ef9e00032ab7e780042016368000b0937278f718af51a6000afb198584dc720542e940613ac280ed158450f638e9ef9f6b872165ab07e256d6c2ad586da1584130002f705f4c7ffffffffffffffffffffffffffffffffffffff545c57cddc6e75384d1cd5c3a9c86c5d0fd1a13bba40c0d14c703d2eeea71f8bd4e800001e0ace98000159688cda297ec113d6ea7242dadd0dde0017a47398abdbdcba61a29c592373ed14eef4257f68a72f768b01a2a05ae4181d4e20d081d6d14d3d9023c3452d3161ae00006b74dd10ea720f2a166753954abe9868a6acc034e2e4e1ad39facae05195fa7e16e8478e0100000a20292c000023964ffc0000d8e9a90000001183c000006693ec980001312a0cc000259beb08000029d07cb0000339f8a200002f37db3c0000b2fbfd80000e79b11c040cdf18fd802db4a037050090d360814002437b1b1740170ceabe8a004af09f0ce013e869334360af86b41c1b00ba25504ed859ebe3eb3801bd985198de0ca2d3fa6cb059f48f0f4982e46c7605d0159a3c6157e0b0ac8c883707021979852021eb29822dc2ef91c983b00f0653c4027001af23cecf81b18bb56a1c0b4f3339db803dc1ce6fb7049feea935200e707b8387c0dd47d4fa3601da44ff6240000743ff107ffffffffffffffffb6a57653ef805ce667a33c7a67028c9841c160133a24201f3d810d460008d3fff18002ee03630099e4416d8000c1d4a7a0003cd6f3be1d4e6dc272f031d3e7d65911cb9b910ef6b1a56a0848fd38010f175f94af0004ce0510cfffd3209f328901bcfdb71f3e6ce67e51e2bafb463bc5c40416f7b0b1003ab8921c6df7a25a385eaa8e623894f0579792308c8ebc7ef547c8486459aa4b35ed2bdd076d800f069d3a21591f8061d93657899240cf5a881434b0919b8180f3d66e40000000009fffffaa2490e154d523975d1c3ac98aed2fc93533434e97a4019441c3ab4652047d1ce285606331c5889bfd28ae30047c527237151f16a49def7e8712e6ee1d79d7500216386fc1238241886349e4ee2d0b023ec791b7a01e30058339e1c135e0e2f01f45b9fb19e1d90d5a8b094989bcf8b1b448e672cf622a5a64bb437a4dd159e3740031c29f1223181caf8ff000435205d7c05dd3496bb40f833a1bb5f01da77b19824017b87d8100024ece83f00000000015ffffffffd78147e2bd9d022d663eb071b953d9c486d02c1018fe57851ff4c2c3a2fcc960057a35befd43d61c7a03d78ad57a91202246b1fc0ca295c2cffd354b7146861166f23f5f30e6859e5616021174207728e0ab8179559f07308dfb7a6e002e147e653862e508f8c7620820d4f3bdd4f0015de83a13ffea9b2c5052c20d50ccf084c000358d5ffe9922b3a54fd8c070127bf0392e12debfe9b252cf513c95cff1325f629ace49c45d10b2b9f0ec66
def blockCodesOffsets : Nat := 0x4842f9085f20eae413cc7fa88fab11b46a3322c662b8cb9d193223156c5ed68bdad179ea2ed4c5c288b85116f4e2dbf45b7e8b65916cb22d9645b2c8b51515fea2a1ec501886d790b862170c42d71856d50a17611ad4235a845630876610124202483f5507d3e0fa7c1efb83df707bee0f7dc1e5d8388d0636e0a66bfdb97fb72ff6e5fe8f3fb2c7f08afe115fc22bf7af7ef5efdebdfbd7bf7af7ef5efdebdfbd7bf7af7ef5efdebdfb69bf3617dd88fab35eb953d72a7ae54f5ca9eb953d72a7ae54f5ca9eb953d72a7ae54f5ca9eb953d72a7ae54f5ca9eb953d72a7ae54f595de9c23cf8879944efb95df72bbee577dcaefb95df72bbee577dcaefb95df72bbee577dcaefb95df72bbee577dcaefb95df72bbee577bdeee895daa1bb1d87367ce5051ca0a3933c723bee428dc685b8ced718cae2ed9c52c38a58713fae272dc4d138973712e6e2519c4a33894670bcce121dc0a5b6ea36c73cd8e79b1cf361986c14ad7055ae0ab5b6b6b4d6d64d5ac9ab58e66b1ccd62f1ac5e358bc6b178d62f1ac5e355746aae8d4895a175b392167242ce4859c213384266daccdb599b6b3365866cb0cd9619b2c3365866cb0cd9619b2c3365866cb0cd96199863330c65f24c6225875d30eba61d74c3ae9875d30eba61d74c3ae9875d30eba61d74c3ae9875d30eba61d74c3ae9875d30eba61d74c3401868030b2860070beb797d6f2fade5f5bcbeb797d6f2fade5f5bcbeb797d6f2fade5f5bcbeb797d6f2fade5f5bcbeb797d6f2fade5eea8bd04978152dae25a67eb4cfd69832d0d459d16b2a8965512caa259490b233d6467ac8cf590a2b214563feac7fd58ffab1ff563feac7fd58764b0ec955cf2a10354206a840d5081a9e215317aa62f54c5ea98bd52dbca5b794b6f2968752d0ea5a1d4b43a968752d0ea5a1d4b43a92a1525429f0ed390e2721c4e4389c87137d8a6aec4d5d89abb13576269664d2cc9a59934b3269664d2cc9a59934b3269664d2cc9a599330a26614499649059520b2a4165482ca8fd511d2823a50474a08e9411c65238ca471948e3291c65238ca471948e3291c65238ca471948d3dd1a7ba1e5b42838850710a0e2141c4233a832350646a0c8d4191a82b8d0571a0ae3415c682b8d0571a0ae3415c682b8d0571a0ae34103282064fae61ed523daa47b548f6a91eb773cf7079ee0f3dc1e7b83cd1e79a3cf3479e68f3cd1e79a3cf3479e68f3cd1e79a3cf3479e2103c42072f28e0eb9c1d7383ae7075ce0eb9c1d7383ae7075ce0eb9c1d7383ae7075ce0eb9c1d7383ae7075ce0eb9c1d7383ae7075cdef99bdf33555e688a4d1149a22934452688a4d1149a22934452688a4d1149a22934452688a4d1149a22934452688a4d1149a2293445268298d053190e43133c62678c4cf1899e3133c62678c4cf1899e3133c62678c4cf1899e3133c62678c4cf1899e3133c62678c4cf1899e3114462288bd90175992eb325d664bacc975992eb325d664bacc975992eb325d664bacc975992eb325d664bacc975992eb325d664bacc972422e484567c4a7c994f9329f2653e4ca7c994f9329f2653e4ca7c994f9329f2653e4ca7c994f9329f2653e4ca7c994f9329f2653e4ca5d114ba2265564a22c94459288b251164a22c94459288b251164a22c94459288b251164a22c94459288b251164a22c94459288b25116493f4927e90d4f2072c40e5881cb103962072c40e5881cb103962072c40e5881cb103962072c40e5881cb103962072c40e5881cb10396200cc40198769a8e66a1ccd4399a873350e66a1ccd4399a873350e66a1ccd4399a873350e66a1ccd4399a873350e66a1ccd4399a873350e5431ca8635730672d8ce5b19cb63396c672d8ce5b19cb63396c672d8ce5b19cb63396c672d8ce5b19cb63396c672d8ce5b19cb63396c65bc0cb781712e2c11858230b0461608c2c11858230b0461608c2c11858230b0461608c2c11858230b0461608c2c11858230b0461608c2b414568289c00127b624f6c49ed893db127b624f6c49ed893db127b624f6c49ed893db127b624f6c49ed893db127b624f6c49ed893db1248c24918404c079180f2301e4603c8c079180f2301e4603c8c079180f2301e4603c8c079180f2301e4603c8c079180f2301e4603c8c077370ee6e1a6c031b4863690c6d218da431b4863690c6d218da431b4863690c6d218da431b4863690c6d218da431b4863690c6d218da430b9861730a7ba13a54274a84e9509d2a13a54274a84e9509d2a13a54274a84e9509d2a13a54274a84e9509d2a13a54274a84e9509d2a133fc267f8435c080941012820250404a080941012820250404a080941012820250404a080941012820250404a080941012820250404a076780dc080e9781122022100418c072480b1200ac20150c024b8039500370006e0009a000b00010a000b4001680000
def blockCodesAt (i : Nat) : Nat :=
 if i<736 then
  let a := (blockCodesOffsets >>> (19*i)) % 524288
  let b := (blockCodesOffsets >>> (19*(i+1))) % 524288
  (blockCodesBase >>> a) % 2^(b-a)
 else 0
def blockCoordsBase : Nat := 0xfe77f2bf91fc7fe3bf1cfc6fd37e97f49f96fcb3e58f29f947c9fe3bf1d78cfc65e2ff1778b7c57e23f0ff877c39eac74eba65d2ee95f48fa3fd1de8e746f937c97e49f16f8b3c58e29f14789fc3be1d70cf865c2fe1770b7857c23e0ff077839e0dec6f617b0ad4dea4f525a7bd3d69cf4e3a70d35e9ab4b7a3bd1ce8df457a2ad13e89b447a1fd0ee8739dcc8063831b9892c3961c30dd862c2f61730b783bc1ce0df05782ac13e09b04b823c0fe077039614afa5792bb9518a8a5422a09500a7e53e29e94e8a7253829b949aa4b525292548ea4651ea8f1476a3a51ca8e146ea3651aa8cd464a31517a8b945ba2bd1568a943ba1cd0e286f435a1a50ae855427a135096849423a0fd07683941b9fdcfe67ef3eb9f54f9e7cd3e59f1cf7e7bb3dc98dcc2e615309981cc066012fb97ccbe25ef2eb9754ba65d12e79734b965c72e19704b7e5bb2dc94dca4e52527b93d49e64ef27393949c64e126f93749ae4d526793349964c726292fc97a4bb25c92dc8ee473237915c8aa44f226912c88e43f21d90e4f845f62f5978cbc457a2ad90047ec3eb1f38f987303891c40e146f43781bb0dc86d636a1b38d986ca3641b18d886b63571a98d2c68634219d8cdc66c3331990c3053029013d09d84e8272137096c4a6252128893c47623711b08cc46423111788b845a22b111888843e21d10e443710d084841c20c105c4141ea0f407983b41d90eb07543a81d20e707303970cc865432418e0c6062c31416a0b405982b41590ab05542a81520a7053029709d831c17e0bb05482941460a104e826c11408204082000fc07c03d81a80cc06503101840c005e02e81700b605a029014409c04c025c0950248114086042810407203801a80cc0650140094046022010806403001700a804c025804001c00d802000c00580120030016000
def blockCoordsOffsets : Nat := 0xa6e536e91936d8ecc21916654b29e93ec8a23590d586742d011904482200c0038015003c01c000
def blockCoordsAt (i : Nat) : Nat :=
 if i<23 then
  let a := (blockCoordsOffsets >>> (13*i)) % 8192
  let b := (blockCoordsOffsets >>> (13*(i+1))) % 8192
  (blockCoordsBase >>> a) % 2^(b-a)
 else 1

def blockUnpack (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Lin FinalTerm
  | 0, _, _, _ => []
  | n+1, ids, mask, vals =>
    if mask%2=0 then blockUnpack b n (ids >>> 13) (mask >>> 1) vals else
    let z := vals % (2^b)
    let coeff : ℤ := if z%2 = 0 then Int.ofNat (z/2) else -(Int.ofNat (z/2+1))
    (.indexed (ids%8192),coeff) :: blockUnpack b n (ids >>> 13) (mask >>> 1) (vals >>> b)

def blockE (g s : ℕ) : Lin FinalTerm :=
  let w := blockCodesAt (23*g+s)
  if w=0 then [] else
  let ids := blockCoordsAt s
  let n := ids.log2/13
  blockUnpack (w%64) n ids (w >>> 6) (w >>> (n+6))

def groupE (g : ℕ) : Lin FinalTerm := (List.range 23).flatMap (blockE g)

def blockStart (g : ℕ) : ℕ := (#[0,251,254,258,260,262,264,266,268,270,271,273,274,275,276,277,278,288,295,299,302,308,339,341,343,348,360,379,380,381,387,397,408] : Array ℕ)[g]?.getD 408

def blockRows (g : ℕ) : List (ℤ × Row) :=
  (Data.cert.extract (blockStart g) (blockStart (g+1))).toList

end Sparse128Quarter

namespace Sparse128Quarter
def rowMaskTab : Nat := 0xc10001020001fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdeed1fbdda3f7bb47ef768fdee81fbdd03e72007ce400f9c801f39003e72007ce400f9c801f39003e02007c0400f80801f0100384000708000e10001c200038400054b56aa96a2140200204000408000810001020001f3ba83e77507ceea0f9dd41f3ba83e77507ceea0f9cda9a0200340400680800b94801729002e52005ca400b94801729002e52005ca400b94801729002e52005c0400b80801701002e02005c0400b80801701002c4000588000b10001620002c4000588000b10001620002c4000588000b10001620002c4000588000b10001329842653084ca61082000102000204000408000800001000002000002c624058c480b18901631202c624058c480b18901631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c620058c400b18801631002c6200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400b00801601002c0200580400a188414310828621050c420a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a1000142000284000508000a10001420002840005080008100010200020400040800081000102000204000400000632080c0200180400300800601000c020018040021000042000084000108000210000400000800000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000610000c2000184000308000601000c0200180400300800601000c0200180400300800601000880001100002200004400008800011000022000042000084000108000210000420000840001080002100004100008200010400020800041000082000104000208000410000820001040002080004100008200010400020800041000082000104000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000042000084000108000210000420000840001080002100004200008400010800021000042000084000100000200000400000800001000002000004000008000010000020000040000080000100000200000310000390000720000e40001c8000148000290000520000a4000148000290000310000620000c4000188000310000620000c4000188000310000620000c40000640000740000e80001d000009000012000024000034000034000068000038000068000030000020000040000080000100000200000400000800001
def rowMask (j : ℕ) := packedEntry rowMaskTab j 23
end Sparse128Quarter

namespace Sparse128Quarter

def colorOK (m : ℕ) (c : List (Fin 3)) := m.testBit (shapeIndex c)
def extras (fs : List (Pattern × ℚ)) := (fs.map (fun x=>x.1.colors)).eraseDups
def maybeColor (m : ℕ) (tr : ℤ × Row) := match tr.2 with
 | .profile r _ _ => colors3.all fun a=>colors3.all fun b=>colorOK m (r.colors++[a,b])
 | .square r fs opt => (extras fs).all fun p=>(extras fs).all fun q=>
   let c:=r.colors++(p++q)
   colorOK m c && (match opt with | none => true | some _ => colors3.all fun a => colorOK m (c++[a]))
 | _ => shapeHit m tr

lemma allColors3 (i : Fin 3) : i∈colors3 := by fin_cases i <;> decide

lemma uterm_shapes {r : Pattern} {mask i j : ℕ} {u : Term} (h : u∈uterms r mask i j) :
 u.required.colors = r.colors ∨ ∃ col:Fin 3, u.required.colors = r.colors++[col] := by
 simp only [uterms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at h
 rcases h with rfl | ⟨col,_,rfl|rfl|rfl⟩
 · exact Or.inl rfl
 all_goals exact Or.inr ⟨_,rfl⟩

lemma profile_covered (m : ℕ) (r : Pattern) (p : List Probe) (t : ℚ)
 (h : colors3.all (fun a=>colors3.all (fun b=>colorOK m (r.colors++[a,b])))=true) :
 ∀z∈profileTerms r p t, colorOK m z.required.colors=true := by
 intro z hz
 simp only [profileTerms,List.mem_flatMap] at hz
 obtain ⟨u,_,v,_,hm⟩:=hz
 have hc := List.all_eq_true.mp (List.all_eq_true.mp h u.col (allColors3 _)) v.col (allColors3 _)
 split at hm
 · simp only [List.append_nil,List.mem_singleton] at hm
   subst z; exact hc
 · simp only [List.mem_append,List.mem_singleton] at hm
   rcases hm with rfl|rfl <;> exact hc

lemma square_covered (m : ℕ) (r : Pattern) (fs : List (Pattern × ℚ)) (f : Option (ℕ×ℕ))
 (h : maybeColor m (0,Row.square r fs f)=true) :
 ∀z∈sqTerms r fs f, colorOK m z.required.colors=true := by
 intro z hz
 simp only [sqTerms,List.mem_flatMap] at hz
 obtain ⟨⟨p,zp⟩,hp,⟨q,zq⟩,hq,hm⟩:=hz
 have hmem {x : Pattern} {k : ℚ} (hm : (x,k)∈fs) : x.colors∈extras fs := by
    simp [extras]; exact ⟨x, ⟨k, hm⟩, rfl⟩
 have ha:=List.all_eq_true.mp (List.all_eq_true.mp h p.colors (hmem hp)) q.colors (hmem hq)
 have ha1:= (Bool.and_eq_true_iff.mp ha).1
 have ha2:= (Bool.and_eq_true_iff.mp ha).2
 cases f with
 | none =>
   simp only [List.mem_singleton] at hm; subst z; exact ha1
 | some a =>
   obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
   change colorOK m u.required.colors = true
   rcases uterm_shapes hu with he|⟨col,he⟩
   · rw [he]; exact ha1
   · rw [he]; exact List.all_eq_true.mp ha2 col (allColors3 col)

lemma maybeColor_sound (m : ℕ) (tr : ℤ × Row) (h : maybeColor m tr = true) : shapeHit m tr = true := by
 cases tr with
 | mk w r =>
   cases r with
   | profile r p t => exact List.all_eq_true.mpr (profile_covered m r p t h)
   | square r f opt => exact List.all_eq_true.mpr (square_covered m r f opt h)
   | _ => exact h

end Sparse128Quarter

namespace Sparse128Quarter

def quickAdm (get : ℕ → ℕ) : ℕ → List (ℤ × Row) → Bool
 | _, [] => true
 | j, p::q => maybeColor (get j) p && quickAdm get (j+1) q

lemma quickAdm_sound (get : ℕ → ℕ) (j : ℕ) (c : List (ℤ × Row)) (h : quickAdm get j c=true) :
 admissible get j c := by
 induction c generalizing j with
 | nil => trivial
 | cons p q ih =>
   have hk:=Bool.and_eq_true_iff.mp h
   exact ⟨maybeColor_sound _ _ hk.1, ih _ hk.2⟩

end Sparse128Quarter

namespace Sparse128Quarter
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blocks_supported (g : ℕ) (hg : g<32) : admissible rowMask (blockStart g) (blockRows g) := by
 apply quickAdm_sound
 interval_cases g <;> decide +kernel

lemma rows_filtered (g s : ℕ) (hg : g<32) : inShape s (sourceStates (slimRows rowMask s (blockStart g) (blockRows g))) =
  inShape s (sourceStates (blockRows g)) := inShape_slim rowMask s (blockStart g) _ (blocks_supported g hg)
end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def mass : Lin ℕ → ℤ
  | [] => 0
  | (_,k)::t => |k| + mass t

def code (b : ℤ) : Lin ℕ → ℤ
  | [] => 0
  | (i,k)::t => k*b^i + code b t

def leading : Lin ℕ → ℤ
  | [] => 0
  | (0,k)::t => k+leading t
  | (_+1,_)::t => leading t

def down : Lin ℕ → Lin ℕ
  | [] => []
  | (0,_)::t => down t
  | (n+1,k)::t => (n,k)::down t

theorem leading_le (e : Lin ℕ) : |leading e| ≤ mass e := by
  induction e with
  | nil => simp [leading,mass]
  | cons p t ih =>
    rcases p with ⟨i,k⟩; cases i with
    | zero => exact (abs_add_le ..).trans (add_le_add_right ih _)
    | succ i => exact ih.trans (by simp [mass])

theorem down_le (e : Lin ℕ) : mass (down e) ≤ mass e := by
  induction e with
  | nil => simp [down,mass]
  | cons p t ih =>
    rcases p with ⟨i,k⟩; cases i with
    | zero => exact ih.trans (by simp [mass])
    | succ i => exact add_le_add_right ih _

theorem code_rec (b : ℤ) (e : Lin ℕ) : code b e = leading e + b*code b (down e) := by
  induction e with
  | nil => simp [code,leading,down]
  | cons p t ih =>
    rcases p with ⟨i,k⟩; cases i <;> simp only [code,leading,down,pow_zero,pow_succ,ih] <;> ring

def next (h z : ℤ) : ℤ := (z+h)/(2*h)
def digit (h z : ℤ) : ℤ := z-2*h*next h z

theorem next_code (h : ℤ) (e : Lin ℕ) (H : mass e < h) :
    next h (code (2*h) e) = code (2*h) (down e) := by
  have H' := (leading_le e).trans_lt H
  have hb : 0 < 2*h := by have := abs_nonneg (leading e); omega
  have h0 : 0 ≤ leading e + h := by have := neg_le_abs (leading e); omega
  have h1 : leading e + h < 2*h := by have := le_abs_self (leading e); omega
  unfold next
  rw [code_rec]
  have h2 : leading e + 2*h * code (2*h) (down e) + h =
        (leading e+h) + (2*h)*code (2*h) (down e) := by ring
  rw [h2,Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt h0 h1,zero_add]

theorem digit_code (h : ℤ) (e : Lin ℕ) (H : mass e < h) :
    digit h (code (2*h) e) = leading e := by
  rw [digit,next_code _ _ H,code_rec (2*h) e]
  ring

theorem lin_down (Y : ℕ → ℚ) (e : Lin ℕ) (off : ℕ) :
    linVal (fun n => Y (off+n)) e =
       (leading e : ℚ)*Y off + linVal (fun n => Y (off+1+n)) (down e) := by
  induction e with
  | nil => simp [leading,down]
  | cons p t ih =>
    rcases p with ⟨n,k⟩; cases n with
    | zero => simp [down,leading,ih]; ring
    | succ n =>
      have hn : off + (n+1) = off+1+n := by omega
      simp only [hn,linVal_cons,down,leading,ih]
      ring

def unpack (h : ℤ) (off : ℕ) (z : ℤ) : ℕ → Lin ℕ
  | 0 => []
  | n+1 =>
    let k := digit h z
    let tail := unpack h (off+1) (next h z) n
    if k=0 then tail else (off,k)::tail

theorem down_bounded (e : Lin ℕ) {n : ℕ} (H : ∀ p ∈ e, p.1<n+1) :
    ∀ p ∈ down e, p.1<n := by
  induction e with
  | nil => simp [down]
  | cons p t ih =>
    have ht := ih (fun q hq => H q (by simp [hq]))
    rcases p with ⟨i,k⟩; cases i with
    | zero => exact ht
    | succ i =>
      have hi := H (i+1,k) (by simp)
      simp only [down,List.mem_cons,forall_eq_or_imp]
      exact ⟨by simpa using hi,ht⟩

theorem unpack_val (h : ℤ) (Y : ℕ → ℚ) (e : Lin ℕ) (n off : ℕ)
    (H : mass e < h) (Hb : ∀ p ∈ e, p.1<n) :
    linVal Y (unpack h off (code (2*h) e) n) = linVal (fun j => Y (off+j)) e := by
  induction n generalizing e off with
  | zero =>
    cases e with
    | nil => rfl
    | cons p t => exact False.elim (Nat.not_lt_zero _ (Hb p (by simp)))
  | succ n ih =>
    rw [unpack,digit_code _ _ H,next_code _ _ H,lin_down]
    split <;> rename_i hh
    · simp [hh,ih _ _ ((down_le e).trans_lt H) (down_bounded e Hb)]
    · simp [ih _ _ ((down_le e).trans_lt H) (down_bounded e Hb)]

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

theorem or_eq_add_pow (g b : ℕ) (h : g.testBit b = false) : g ||| 2^b = g+2^b := by
  have hp : (g ||| 2^b).bitIndices.Perm (b::g.bitIndices) := by
    apply List.perm_ext_iff_of_nodup Nat.bitIndices_nodup
      (List.nodup_cons.mpr ⟨by simpa using h,Nat.bitIndices_nodup⟩) |>.mpr
    intro n; by_cases hnb : n=b
    · subst n; simp
    · simp [Nat.mem_bitIndices,Ne.symm hnb,hnb]
  have := (hp.map (fun i => 2^i)).sum_eq
  simpa [add_comm] using this

def ghost (g : ℕ) (k : ℤ) : List ℕ → Lin ℕ
  | [] => [(g,k)]
  | b::bs => ghost g k bs ++ ghost (g+2^b) (-k) bs

def phi (b : ℤ) : List ℕ → ℤ
  | [] => 1
  | v::vs => (1-b^(2^v))*phi b vs

theorem code_append (b : ℤ) (e t : Lin ℕ) : code b (e++t) = code b e + code b t := by
  induction e with
  | nil => simp [code]
  | cons p xs ih => cases p; simp [code,ih,add_assoc]

theorem mass_append (e t : Lin ℕ) : mass (e++t) = mass e + mass t := by
  induction e with
  | nil => simp [mass]
  | cons p xs ih => cases p; simp [mass,ih,add_assoc]

theorem code_ghost (base : ℤ) (bs : List ℕ) (g : ℕ) (k : ℤ) :
    code base (ghost g k bs) = k*base^g*phi base bs := by
  induction bs generalizing g k with
  | nil => simp [code,ghost,phi]
  | cons b t ih => rw [ghost,code_append,ih,ih,phi,pow_add]; ring

theorem mass_ghost (bs : List ℕ) (g : ℕ) (k : ℤ) :
    mass (ghost g k bs) = |k| * 2^bs.length := by
  induction bs generalizing g k with
  | nil => simp [mass,ghost]
  | cons b t ih => simp only [ghost,mass_append,ih,abs_neg,List.length_cons,pow_succ]; ring

def scatter (mp : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scatter mp g n ||| if g.testBit n then 2^(mp n) else 0

theorem scatter_or (mp : ℕ → ℕ) (g h n : ℕ) :
    scatter mp (g ||| h) n = scatter mp g n ||| scatter mp h n := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    simp only [scatter,Nat.testBit_or,ih]
    cases hg : g.testBit n <;> cases hh : h.testBit n <;> simp
    all_goals ac_rfl

theorem scatter_one (mp : ℕ → ℕ) (i n : ℕ) :
    scatter mp (2^i) n = if i<n then 2^(mp i) else 0 := by
  induction n with
  | zero => simp [scatter]
  | succ n ih =>
    by_cases h : i=n
    · subst i; simp [scatter,ih]
    · have h' : (i<n+1) ↔ i<n := by omega
      simp [scatter,ih,h,h']

def clean (n g : ℕ) (bs : List ℕ) : Prop :=
  bs.Nodup ∧ g<2^n ∧ ∀ b∈bs, b<n ∧ g.testBit b=false
instance (n g : ℕ) (bs : List ℕ) : Decidable (clean n g bs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ b∈bs, _ ∧ _))

theorem clean_tail {g n b : ℕ} {bs : List ℕ} (H : clean n g (b::bs)) :
    clean n g bs ∧ clean n (g+2^b) bs := by
  obtain ⟨hd,hg,ha⟩ := H
  have hb := ha b (by simp)
  have he := or_eq_add_pow g b hb.2
  have hp : 2^b < (2:ℕ)^n := Nat.pow_lt_pow_right (by decide) hb.1
  obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
  refine ⟨⟨ht,hg,fun c hc => ha c (by simp [hc])⟩,ht,?_,?_⟩
  · rw [←he]; exact Nat.or_lt_two_pow hg hp
  · intro c hc
    obtain ⟨hci,hgc⟩ := ha c (by simp [hc])
    have hcb : c≠b := by intro h; subst c; exact hn hc
    exact ⟨hci,by rw [←he]; simp [Ne.symm hcb,hgc]⟩

theorem ghost_bounded {n g : ℕ} (k : ℤ) (bs : List ℕ) (H : clean n g bs) :
    ∀ p∈ghost g k bs, p.1<2^n := by
  induction bs generalizing g k with
  | nil => simpa [ghost] using H.2.1
  | cons b t ih =>
    obtain ⟨h1,h2⟩ := clean_tail H
    intro p hp
    rcases List.mem_append.mp hp with he|he
    · exact ih _ h1 p he
    · exact ih _ h2 p he

theorem ghost_semantic (X : Pattern → ℚ) (c : List (Fin 3)) (mp : ℕ → ℕ) (n g : ℕ)
    (k : ℤ) (bs : List ℕ) (H : clean n g bs) :
    linVal (fun j => X ⟨c,scatter mp j n⟩) (ghost g k bs) =
    (k:ℚ)*ieFold X c (scatter mp g n) (bs.map mp) := by
  induction bs generalizing g k with
  | nil => simp [ghost,ieFold]
  | cons b t ih =>
    obtain ⟨h1,h2⟩ := clean_tail H
    have hb := H.2.2 b (by simp)
    rw [ghost,linVal_append,ih _ _ h1,ih _ _ h2,←or_eq_add_pow _ _ hb.2,scatter_or,
        scatter_one,if_pos hb.1]
    simp [ieFold]; ring

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def radixWidth : ℕ := 64
def radixBase : ℤ := 2^radixWidth
def radixHalf : ℤ := 2^63

def shiftProd (a : ℤ) : List ℕ → ℤ
  | [] => a
  | b::t => shiftProd (a - (a <<< (64*(2^b):ℕ))) t

theorem shiftProd_eq (a : ℤ) (bs : List ℕ) :
    shiftProd a bs = a*phi radixBase bs := by
  induction bs generalizing a with
  | nil => simp [shiftProd,phi]
  | cons b t ih =>
    rw [shiftProd,ih,Int.shiftLeft_eq,phi]
    have hb : (2:ℤ)^(64*2^b) = radixBase^(2^b) := by simp [radixBase,radixWidth,pow_mul]
    rw [hb]; ring

inductive Record where
  | zero
  | failed
  | datum (mask : ℕ) (coef : ℤ) (bits : List ℕ)
  deriving Inhabited, Repr

def recordGhost : Record → Lin ℕ
  | .zero | .failed => []
  | .datum m k bs => ghost m k bs

def recordCode : Record → ℤ
  | .zero | .failed => 0
  | .datum m k bs => shiftProd k bs <<< (64*m)

theorem recordCode_eq (r : Record) : recordCode r = code radixBase (recordGhost r) := by
  cases r with
  | zero | failed => rfl
  | datum m k bs =>
    rw [recordCode,recordGhost,code_ghost,Int.shiftLeft_eq,shiftProd_eq]
    have hb : (2:ℤ)^(64*m)=radixBase^m := by simp [radixBase,radixWidth,pow_mul]
    rw [hb]; ring

def recordBound : Record → ℤ
  | .zero | .failed => 0
  | .datum _ k bs => |k| * 2^bs.length

theorem recordBound_eq (r : Record) : recordBound r = mass (recordGhost r) := by
  cases r <;> simp [recordBound,recordGhost,mass_ghost,mass]

def shapeCode (s : ℕ) := packedEntry shapeTemplates s 74
def nDigits (s : ℕ) := field (shapeCode s) 9 4
def position (s i : ℕ) := field (shapeCode s >>> 26) (4*i) 4
def shapePattern (s g : ℕ) : Pattern := ⟨colorList (shapeCode s),scatter (position s) g (nDigits s)⟩

def good : Record → Bool
  | .failed => false
  | _ => true

def bounded (sid : ℕ) (r : Record) : Prop := match r with
  | .datum m _ bs => clean (nDigits sid) m bs
  | _ => True

def redundant (s : State) := (badAnchor s).any (fun b => badMono s b.1 b.2)
def foldCode (e : List Record) : ℤ := (e.map recordCode).sum
def foldBound (e : List Record) : ℤ := (e.map recordBound).sum

theorem foldCode_eq (e : List Record) : foldCode e = code radixBase (e.flatMap recordGhost) := by
  induction e with
  | nil => rfl
  | cons r rs ih => simpa [foldCode,code_append,recordCode_eq] using congrArg (recordCode r + ·) ih

theorem foldBound_eq (e : List Record) : foldBound e = mass (e.flatMap recordGhost) := by
  induction e with
  | nil => rfl
  | cons r rs ih => simpa [foldBound,mass_append,recordBound_eq] using congrArg (recordBound r + ·) ih

end Sparse128Quarter.Radix

namespace Sparse128Quarter
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def tileGood (i : ℕ) := (List.range 16).all (fun j => goodWord (16*i+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxRecDepth 100000 in
theorem allGeo : geometryValid := by
 intro w
 let a := w.val / 16
 have ha : a≤ 68 := by dsimp [a]; omega
 have h : tileGood a = true := by interval_cases a <;> decide +kernel
 have hh := List.all_eq_true.mp h (w.val%16) (List.mem_range.mpr (by omega))
 have he : 16*a + w.val%16 = w.val := by dsimp [a]; omega
 simpa [he] using hh
end Sparse128Quarter

namespace Sparse128Quarter
open Radix

def takeMask (pos : ℕ → ℕ) (g n : ℕ) := buildBits (fun j => g.testBit (pos j)) n

lemma test_scatter {pos : ℕ → ℕ} (g n i : ℕ) :
 (scatter pos g n).testBit i = true ↔ ∃ j<n, pos j=i ∧ g.testBit j=true := by
 induction n with
 | zero => simp [scatter]
 | succ n ih =>
   cases hb : g.testBit n <;> simp only [scatter,hb,reduceIte,Bool.false_eq_true,Nat.or_zero,
     Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
   · constructor
     · rintro ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩
     · rintro ⟨j,hj,h⟩; refine ⟨j,?_,h⟩
       have hne : j ≠ n := by intro e; subst j; simp [hb] at h
       omega
   · constructor
     · rintro (⟨j,hj,h⟩ | he)
       · exact ⟨j,by omega,h⟩
       · exact ⟨n,by omega,he,hb⟩
     · rintro ⟨j,hj,h⟩
       by_cases e : j=n
       · subst j; exact Or.inr h.1
       · exact Or.inl ⟨j,by omega,h⟩

lemma takeMask_lt (pos : ℕ → ℕ) (g n : ℕ) : takeMask pos g n < 2^n := by
 apply Nat.lt_pow_two_of_testBit; intro i hi
 simp [takeMask,test_buildBits,show ¬i<n by omega]

lemma scatter_take (pos : ℕ → ℕ) (g allow n : ℕ)
 (ha : allow = scatter pos (2^n-1) n) (h : g &&& allow = g) : scatter pos (takeMask pos g n) n = g := by
 apply Nat.eq_of_testBit_eq; intro i
 apply Bool.eq_iff_iff.mpr
 rw [test_scatter]
 constructor
 · rintro ⟨j,hj,he,hv⟩
   simpa [takeMask,test_buildBits,hj,he] using hv
 · intro hgi
   have hbit := congrArg (fun z : ℕ=>z.testBit i) h
   have hbi : allow.testBit i = true := by simpa [hgi] using hbit
   rw [ha,test_scatter] at hbi
   obtain ⟨j,hj,he,_⟩ := hbi
   exact ⟨j,hj,he,by simp [takeMask,test_buildBits,hj,he,hgi]⟩

lemma desc_mem (b n j : ℕ) : j∈descendingBits b n ↔ j<n ∧ b.testBit j=true := by
 induction n with
 | zero => simp [descendingBits]
 | succ n ih =>
   cases hh : b.testBit n
   · simp only [descendingBits,hh,Bool.false_eq_true,reduceIte,ih]
     constructor
     · rintro ⟨hj,hb⟩; exact ⟨by omega,hb⟩
     · rintro ⟨hj,hb⟩; have hne : j≠n := fun e => by subst j; simp [hh] at hb
       exact ⟨by omega,hb⟩
   · simp only [descendingBits,hh,reduceIte,List.mem_cons,ih]
     constructor
     · rintro (rfl | ⟨hj,hb⟩)
       · exact ⟨by omega,hh⟩
       · exact ⟨by omega,hb⟩
     · rintro ⟨hj,hb⟩; by_cases h : j=n
       · exact Or.inl h
       · exact Or.inr ⟨by omega,hb⟩

lemma desc_nodup (b n : ℕ) : (descendingBits b n).Nodup := by
 induction n with
 | zero => simp [descendingBits]
 | succ n ih =>
   cases h:b.testBit n <;> simp [descendingBits,h,ih,desc_mem]

def absentMask (t : Term) :=
 (t.absent ^^^ (t.required.mask &&& t.absent)) % 2^(t.required.colors.length*(t.required.colors.length-1)/2)

lemma absent_eq (t : Term) (i : ℕ) :
 (absentMask t).testBit i=true ↔ i∈forbBits t.required t.absent := by
 simp [absentMask,forbBits,allIndices,Nat.testBit_xor]

lemma sourceBits_nodup (t : Term) : (forbBits t.required t.absent).Nodup := List.Pairwise.filter _ List.nodup_range

end Sparse128Quarter

namespace Sparse128Quarter
open Radix

def oldAt (c : List (Fin 3)) (j : ℕ) :=
  if j<15 then field colorSkeletons (104*(packedEntry colorKeys (colorWord c) 12 >>> 3)+41+4*j) 4
  else field (colorTemplate (colorWord c)) (50+4*j) 4
def oldAllow (c : List (Fin 3)) :=
   (2^(c.length*(c.length-1)/2)-1) ^^^ (packedEntry wordMono (colorWord c) 15)

def goodLayout (c : List (Fin 3)) : Bool :=
 let s:=shapeIndex c
 let n:=nDigits s
 let t:=quickShape c
 decide (t.target=colorList (shapeCode s) ∧ oldAllow c = scatter (oldAt c) (2^n-1) n ∧
  (∀ i : Fin n, look t.fwd (oldAt c i.val) = position s i.val ∧
     look t.back (position s i.val)=oldAt c i.val) ∧
  (∀ i j : Fin n, oldAt c i = oldAt c j → i=j))

def goodLayoutWord (v : ℕ) := if usedWord.testBit v then goodLayout (unWord 6 v) else true
def layoutValid := ∀ w : Fin 1093, goodLayoutWord w=true

lemma scatter_agree {c d : List (Fin 3)} (e : Fin c.length ≃ Fin d.length) (p q : ℕ→ℕ)
  (z n : ℕ) (H : ∀j<n, bitAgree e (p j) (q j)) :
  edgeAgree e (scatter p z n) (scatter q z n) := by
 induction n with
 | zero => intro i j hh; simp [scatter]
 | succ n ih =>
   have h:=ih (fun j hj => H j (by omega))
   cases hb : z.testBit n <;> simp only [scatter,hb,reduceIte,Bool.false_eq_true,Nat.or_zero]
   · exact h
   · exact agree_or h (H n (by omega))

theorem same_scatter {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (c : List (Fin 3)) (z : ℕ) (hg : goodShape c (quickShape c) = true) (hl : goodLayout c = true) :
 X w cl adj ⟨c,scatter (oldAt c) z (nDigits (shapeIndex c))⟩ =
 X w cl adj (shapePattern (shapeIndex c) z) := by
 let t:=quickShape c
 let s:=shapeIndex c
 let k:=nDigits s
 have hg' : goodShape c t=true := hg
 have hs := of_decide_eq_true hl
 obtain ⟨ht,_ha,hpos,_hinj⟩ := hs
 change X w cl adj _ = X w cl adj ⟨colorList (shapeCode s),scatter (position s) z k⟩
 rw [←ht]
 unfold goodShape at hg'
 split at hg'
 · rename_i h
   let e := (decodeSwaps _ t.pos).trans (finCongr h)
   let σ := decodeSwaps 3 t.col
   obtain ⟨hlabels,hh⟩ := of_decide_eq_true hg'
   have hf : ∀ i j : Fin c.length, i≠j → look t.fwd (bitIndex i.val j.val) =
      bitIndex (e i).val (e j).val := fun i j h => (hh i j h).1
   have hb : ∀ i j : Fin c.length, i≠j → look t.back (bitIndex (e i).val (e j).val) =
      bitIndex i.val j.val := fun i j h => (hh i j h).2
   have key (j : ℕ) (hj : j<k) : bitAgree e (oldAt c j) (position s j) := by
     obtain ⟨h1,h2⟩ := hpos ⟨j,hj⟩
     have H1 : look t.fwd (oldAt c j) = position s j := h1
     have H2 : look t.back (position s j) = oldAt c j := h2
     rw [← H1]; exact bitAgree_map e _ _ _ (H1 ▸ H2) hf hb
   exact isoIE w cl adj e σ hlabels (scatter_agree e _ _ z k key) (List.Forall₂.nil)
 · contradiction
end Sparse128Quarter

namespace Sparse128Quarter
open Radix

def termState (t : Term) : State :=
 ⟨t.required.colors,t.required.mask,forbBits t.required t.absent⟩

def readyTerm (t : Term) (s : ℕ) : Prop :=
 let c:=t.required.colors; let a:=oldAllow c
 c.length≤ 6 ∧ colorWord c<1093 ∧ usedWord.testBit (colorWord c)=true ∧ s=shapeIndex c ∧
 (t.required.mask &&& a)=t.required.mask ∧ (absentMask t &&& a)=absentMask t
instance (t : Term) (s : ℕ) : Decidable (readyTerm t s) :=
 inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def rawRecord (s : ℕ) (t : Term) (z : ℤ) : Record :=
 let c:=t.required.colors; let k:=nDigits s; let f:=oldAt c
 if z=0 ∨ redundant (termState t)=true then .zero
 else if readyTerm t s then .datum (takeMask f t.required.mask k) z
   (descendingBits (takeMask f (absentMask t) k) k)
 else .failed

lemma direct_templates {t : Term} {s : ℕ} (H : readyTerm t s) (hv : layoutValid) (hg : geometryValid) :
 goodLayout t.required.colors=true ∧ goodShape t.required.colors (quickShape t.required.colors)=true := by
 obtain ⟨hn,hw,hu,_,_,_⟩:=H
 have A:=hv ⟨_,hw⟩
 have B:=hg ⟨_,hw⟩
 simp [goodLayoutWord,goodWord,hu,unWord_ok _ _ hn] at A B
 exact ⟨A,B⟩

lemma raw_data_clean (t : Term) (s : ℕ) :
 let c:=t.required.colors; let n:=nDigits s; let f:=oldAt c
 Radix.clean n (takeMask f t.required.mask n) (descendingBits (takeMask f (absentMask t) n) n) := by
 dsimp only
 refine ⟨desc_nodup _ _,takeMask_lt _ _ _,?_⟩
 intro j hj
 obtain ⟨h0,h1⟩:= (desc_mem _ _ _).mp hj
 refine ⟨h0,?_⟩
 simp [takeMask,test_buildBits,h0] at h1 ⊢
 have hmem := (absent_eq t _).mp h1
 have hc := (List.mem_filter.mp hmem).2
 simpa using (Bool.and_eq_true_iff.mp hc).2

lemma raw_record_bounded (s : ℕ) (t : Term) (z : ℤ) : bounded s (rawRecord s t z) := by
 unfold rawRecord; dsimp only
 split
 · trivial
 · split
   · exact raw_data_clean t s
   · trivial

lemma bits_align (t : Term) (s : ℕ) (H : readyTerm t s) (hc : goodLayout t.required.colors = true) :
 let p:=t.required; let f:=oldAt p.colors; let n:=nDigits s
 ((descendingBits (takeMask f (absentMask t) n) n).map f).Perm (forbBits p t.absent) := by
 dsimp only
 obtain ⟨_,_,_,rfl,_,hf⟩:=H
 obtain ⟨_,ha,_,hinj⟩:=of_decide_eq_true hc
 let c:=t.required.colors
 let f:=oldAt c
 let n:=nDigits (shapeIndex c)
 let b:=takeMask f (absentMask t) n
 let ds:=descendingBits b n
 have inj : (ds.map f).Nodup := by
   apply (desc_nodup b n).map_on
   intro x hx y hy he
   have h1 := (desc_mem _ _ _).mp hx
   have h2 := (desc_mem _ _ _).mp hy
   exact congrArg Fin.val (hinj ⟨x,h1.1⟩ ⟨y,h2.1⟩ he)
 apply (List.perm_ext_iff_of_nodup inj (sourceBits_nodup t)).mpr
 intro i; rw [←absent_eq]
 have hh : scatter f b n=absentMask t := scatter_take f _ _ n ha hf
 change i∈ds.map f ↔ (absentMask t).testBit i = true
 rw [←hh,test_scatter]
 constructor
 · intro h
   obtain ⟨j,hj,hq⟩ := List.mem_map.mp h
   obtain ⟨hlt,hb⟩ := (desc_mem _ _ _).mp hj
   exact ⟨j,hlt,hq,hb⟩
 · rintro ⟨j,hj,he,hb⟩; exact List.mem_map.mpr ⟨j,(desc_mem _ _ _).mpr ⟨hj,hb⟩,he⟩
end Sparse128Quarter

namespace Sparse128Quarter
open Radix

theorem raw_record_val {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (hp : ∀u v, adj u v→cl u≠cl v) (hv : layoutValid) (s : ℕ) (t : Term) (z : ℤ)
 (H : good (rawRecord s t z)=true) :
 linVal (fun j => X w cl adj (shapePattern s j)) (recordGhost (rawRecord s t z)) =
       (z:ℚ)*stateVal (X w cl adj) (termState t) := by
 unfold rawRecord at H ⊢
 dsimp only at H ⊢
 split
 · rename_i h; rcases h with hk|hr
   · simp [recordGhost,hk]
   · unfold redundant at hr
     cases he : badAnchor (termState t) with
      | none => simp [he] at hr
      | some x =>
       have hm : badMono (termState t) x.1 x.2=true := by simpa [he] using hr
       simp [recordGhost,ie_mono_zero w cl adj hp _ _ _ hm]
 · split
   · rename_i ht
     obtain ⟨hl,hg⟩:=direct_templates ht hv allGeo
     have hclean:=raw_data_clean t s
     have hperm:=bits_align t s ht hl
     obtain ⟨_,_,_,rfl,hm,_⟩:=ht
     let c:=t.required.colors
     let f:=oldAt c
     let s:=shapeIndex c
     let n:=nDigits s
     let m:=takeMask f t.required.mask n
     let bs:=descendingBits (takeMask f (absentMask t) n) n
     let X':= X w cl adj
     have hfun : (fun j=>X' (shapePattern s j)) = fun j=>X' ⟨c,scatter f j n⟩ :=
       funext (fun j=>(same_scatter w cl adj c j hg hl).symm)
     have hbase : scatter f m n = t.required.mask := scatter_take f _ _ n (of_decide_eq_true hl).2.1 hm
     change linVal (fun j=>X' (shapePattern s j)) (ghost m z bs) =
       (z:ℚ)*ieFold X' c t.required.mask (forbBits t.required t.absent)
     rw [hfun,ghost_semantic X' c f n m z bs hclean,hbase,ie_permute X' c _ hperm]
   · rename_i h₁ h₂; simp [h₁,h₂,good] at H

def sourceAtoms (C : List (ℤ × Row)) : Lin Term := C.flatMap fun p =>
 (terms p.2).map fun t=>(t,⌈(10*p.1:ℤ)*(t.coeff:ℚ)⌉)

lemma sourceAtoms_eq (C : List (ℤ × Row)) :
    sourceStates C = (sourceAtoms C).map (fun p=>(termState p.1,p.2)) := by
 induction C with
 | nil => rfl
 | cons p tail ih =>
   change states _ _ ++ sourceStates tail = List.map _ (_ ++ sourceAtoms tail)
   rw [List.map_append,←ih,List.map_map]
   rfl

def sourceFor (C : List (ℤ × Row)) (s : ℕ) :=
 (sourceAtoms C).filter (fun p=>shapeIndex p.1.required.colors==s)
def rawRecords (C : List (ℤ × Row)) (s : ℕ) := (sourceFor C s).map (fun p=>rawRecord s p.1 p.2)
lemma sourceFor_eq (C : List (ℤ × Row)) (s : ℕ) :
 inShape s (sourceStates C) = (sourceFor C s).map (fun p=>(termState p.1,p.2)) := by
 rw [sourceAtoms_eq,inShape,sourceFor,List.filter_map]; rfl

end Sparse128Quarter

namespace Sparse128Quarter
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def tileLayout (i : ℕ) := (List.range 16).all (fun j => goodLayoutWord (16*i+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxRecDepth 100000 in
theorem allLayout : layoutValid := by
 intro w
 let a := w.val / 16
 have ha : a≤ 68 := by dsimp [a]; omega
 have h : tileLayout a = true := by interval_cases a <;> decide +kernel
 have hh := List.all_eq_true.mp h (w.val%16) (List.mem_range.mpr (by omega))
 have he : 16*a + w.val%16 = w.val := by dsimp [a]; omega
 simpa [he] using hh
end Sparse128Quarter

namespace SparseHalfHarmonic

open Finset

/-- Core selector. Two pure colors and a fractional third can always be assigned
equal costs regardless of the relative sizes of the color classes. -/
theorem equal_cost_selector {V : Type} [Fintype V]
    (p q : V → ℚ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) :
    ∃ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
      (∀ v, p v * f v = p v * q v / (p v + q v)) ∧
      (∀ v, q v * (1 - f v) = p v * q v / (p v + q v)) := by
  refine ⟨fun v => q v / (p v + q v), ?_, ?_, ?_⟩
  · intro v
    by_cases h : p v + q v = 0
    · simp [h]
    · have hpos : 0 < p v + q v := lt_of_le_of_ne (add_nonneg (hp v) (hq v)) (Ne.symm h)
      exact ⟨div_nonneg (hq v) hpos.le, (div_le_one hpos).mpr (by linarith [hp v])⟩
  · intro v
    ring
  · intro v
    by_cases h : p v + q v = 0
    · have hqv : q v = 0 := by linarith [hp v, hq v]
      simp [hqv]
    · field_simp [h]
      ring

/-- If every sufficiently large one-color-plus-fill selection has cost above c,
the harmonic overlap across the middle color exceeds c. -/
theorem harmonic_floor {V : Type} [Fintype V] (w p q : V → ℚ)
    (a b c : ℚ) (hmass : a + b + ∑ v, w v = 1)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (hA : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      1 ≤ 2 * (a + ∑ v, w v * f v) → c < ∑ v, w v * (p v * f v))
    (hB : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      1 ≤ 2 * (b + ∑ v, w v * f v) → c < ∑ v, w v * (q v * f v)) :
    c < ∑ v, w v * (p v * q v / (p v + q v)) := by
  obtain ⟨f, hf, heA, heB⟩ := equal_cost_selector p q hp hq
  by_cases ha : 1 ≤ 2 * (a + ∑ v, w v * f v)
  · simpa only [heA] using hA f hf ha
  · have hs : (∑ v, w v * (1 - f v)) = (∑ v, w v) - ∑ v, w v * f v := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hb : 1 ≤ 2 * (b + ∑ v, w v * (1 - f v)) := by
      rw [hs]
      linarith
    have hc := hB (fun v => 1 - f v)
      (fun v => ⟨by linarith [(hf v).2], by linarith [(hf v).1]⟩) hb
    simpa only [heB] using hc

/-- Pointwise form which avoids division even when the vertex is isolated. -/
theorem harmonic_variance (p q : ℚ) :
    4 * (p * q / (p + q)) = p + q - (p - q)^2 / (p + q) := by
  by_cases h : p + q = 0
  · simp [h]
  · field_simp [h]
    ring

/-- Cubic Taylor lower bound on 1/d times a squared imbalance, valid at d = 0
provided that the imbalance vanishes there. -/
theorem cubic_minorant (d z t : ℚ) (hd : 0 ≤ d)
    (hz : d = 0 → z = 0) :
    z^2 * (2*t - d) ≤ t^2 * (z^2 / d) := by
  by_cases h : d = 0
  · simp [h, hz h]
  · have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd').2
    nlinarith only [mul_nonneg (sq_nonneg z) (sq_nonneg (d-t))]

/-- Quintic Taylor lower bound with nonnegative remainder. -/
theorem quintic_minorant (d z t : ℚ) (hd : 0 ≤ d)
    (hz : d = 0 → z = 0) :
    z^2 * (4*t^3 - 6*t^2*d + 4*t*d^2 - d^3) ≤ t^4 * (z^2 / d) := by
  by_cases h : d = 0
  · simp [h, hz h]
  · have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd').2
    nlinarith only [mul_nonneg (sq_nonneg z) (pow_nonneg (sq_nonneg (d-t)) 2)]

end SparseHalfHarmonic

namespace SparseHalfProfile

variable {V : Type} (mass : (V → ℚ) →ₗ[ℚ] ℚ)
  (B : (V → ℚ) →ₗ[ℚ] ((V → ℚ) →ₗ[ℚ] ℚ))

/-- A homogeneous form of the no-sparse-half hypothesis, for selectors with
pointwise cap k and mass k/2. Here B is adjacency centered by the target. -/
theorem scaled_selector (hhalf : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    mass f = 1/2 → 0 < B f f) (f : V → ℚ) (k : ℚ) (hk : 0 < k)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ k) (hm : mass f = k/2) : 0 < B f f := by
  let g : V → ℚ := k⁻¹ • f
  have gbound : ∀ v, 0 ≤ g v ∧ g v ≤ 1 := by
    intro v
    change 0 ≤ k⁻¹ * f v ∧ k⁻¹ * f v ≤ 1
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (hf v).1 hk.le, (div_le_one hk).2 (hf v).2⟩
  have gm : mass g = 1/2 := by
    simp [g, hm, smul_eq_mul, field]
  have h := hhalf g gbound gm
  simp only [g, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hk)).mp
    ((mul_pos_iff_of_pos_left (inv_pos.mpr hk)).mp h)

/-- An arbitrary rooted fractional selector s yields a polynomial test without
conditioning on its mass. B is any symmetric rational bilinear form positive
on all [0,1] half selectors. The upper bound H bounds its value on (1,1). -/
theorem profile (hmass : mass 1 = 1) (hsymm : ∀ f g : V → ℚ, B f g = B g f)
    (hhalf : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      mass f = 1/2 → 0 < B f f)
    (s : V → ℚ) (hs : ∀ v, -1 ≤ s v ∧ s v ≤ 1)
    (H R : ℚ) (hR : 0 < R) (hH : 0 ≤ H) (hH' : B 1 1 ≤ H) :
    0 ≤ B (1+s) (1+s) + H/R * (mass s-R)^2 := by
  let m := mass s
  change 0 ≤ B (1+s) (1+s) + H/R * (m-R)^2
  by_cases hm : 0 ≤ m
  · have hh := scaled_selector mass B hhalf (1+s) (2*(1+m))
      (by linarith) (fun v => by
        change 0 ≤ 1 + s v ∧ 1 + s v ≤ 2*(1+m)
        constructor <;> linarith [(hs v).1, (hs v).2]) (by
        rw [map_add, hmass]; dsimp [m]; ring)
    exact add_nonneg hh.le (mul_nonneg (div_nonneg hH hR.le) (sq_nonneg _))
  · have hm' : m < 0 := lt_of_not_ge hm
    have hneg := scaled_selector mass B hhalf (1-s) (2*(1-m))
      (by linarith) (fun v => by
        change 0 ≤ 1 - s v ∧ 1 - s v ≤ 2*(1-m)
        constructor <;> linarith [(hs v).1, (hs v).2]) (by
        rw [map_sub, hmass]; dsimp [m]; ring)
    have hother := scaled_selector mass B hhalf ((1-2*m) • (1 : V → ℚ)+s) (2*(1-m))
      (by linarith) (fun v => by
        change 0 ≤ (1-2*m)*1+s v ∧ (1-2*m)*1+s v ≤ 2*(1-m)
        constructor <;> linarith [(hs v).1, (hs v).2]) (by
        rw [map_add, map_smul, hmass]; change (1-2*m)*1 + m = _; ring)
    have hsy := hsymm s 1
    simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hsy] at hneg hother ⊢
    have hmain : 4*m*H ≤ B 1 1 + B 1 s + (B 1 s + B s s) := by
      have hcut : m*(H-B 1 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm'.le (by linarith)
      by_cases hz : 0 ≤ B 1 s - m*B 1 1
      · nlinarith
      · have : 0 ≤ m*(B 1 s - m*B 1 1) := mul_nonneg_of_nonpos_of_nonpos hm'.le (le_of_not_ge hz)
        nlinarith
    have hsq : 0 ≤ H * (m+R)^2 := mul_nonneg hH (sq_nonneg _)
    have hfinish : 0 ≤ 4*m*H + H/R*(m-R)^2 := by
      suffices hh : 4*m*H + H/R*(m-R)^2 = H*(m+R)^2/R by
        rw [hh]; exact div_nonneg hsq hR.le
      field_simp [ne_of_gt hR]
      ring
    linarith

end SparseHalfProfile

namespace SparseHalfGraph

variable {V : Type} [Fintype V]

/-- Linear functional for the original probability measure. -/
noncomputable def L (w : V → ℚ) : (V → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ x, w x * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- Rational bilinear pairing with a centered (or ordinary) edge kernel. -/
noncomputable def Q (K : V → V → ℚ) : (V → ℚ) →ₗ[ℚ] ((V → ℚ) →ₗ[ℚ] ℚ) where
  toFun f :=
    { toFun := fun g => ∑ x, ∑ y, K x y * f x * g y
      map_add' := fun g h => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        ring }
  map_add' f g := by
    ext h
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext g
    simp [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring

theorem Q_symm (K : V → V → ℚ) (hK : ∀ x y, K x y = K y x) (f g : V → ℚ) :
    Q K f g = Q K g f := by
  change (∑ x, ∑ y, K x y * f x * g y) = ∑ x, ∑ y, K x y * g x * f y
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [hK y x]; ring

/-- Subtracting a constant c from the edge indicator subtracts c times
the product of the selected masses, for arbitrary unnormalized selectors. -/
theorem Q_center (w : V → ℚ) (A : V → V → ℚ) (c : ℚ) (f g : V → ℚ) :
    Q (fun x y => w x * w y * (A x y - c)) f g =
      Q (fun x y => w x * w y * A x y) f g - c * L w f * L w g := by
  change (∑ x, ∑ y, w x * w y * (A x y-c) * f x * g y) =
    (∑ x, ∑ y, w x*w y*A x y*f x*g y) - c*(∑ x, w x*f x)*(∑ y, w y*g y)
  have hprod : c*(∑ x, w x*f x)*(∑ y, w y*g y) =
      ∑ x, ∑ y, (c*(w x*f x))*(w y*g y) := by
    calc
      _ = (∑ x, c*(w x*f x))*(∑ y, w y*g y) := by rw [← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hprod]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro y _
  ring

end SparseHalfGraph

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V] {n : ℕ}

theorem named_mono (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (F G : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) (h : ∀ σ a, F σ a ≤ G σ a) :
    named w F ≤ named w G := by
  unfold named
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun σ _ => E_mono w hw _ _ (h σ)

theorem named_sum {J : Type} [Fintype J] (w : V → ℚ)
    (F : J → Equiv.Perm (Fin 3) → (Fin n → V) → ℚ) :
    (∑ j, named w (F j)) = named w (fun σ x => ∑ j, F j σ x) := by
  classical
  unfold named E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

theorem total_colorMass (w : V → ℚ) (color : V → Fin 3) (σ : Equiv.Perm (Fin 3)) :
    ∑ c, colorMass w color (σ c) = ∑ v, w v := by
  classical
  rw [Equiv.sum_comp σ (colorMass w color)]
  unfold colorMass
  rw [Finset.sum_comm]
  simp

theorem isolate_one (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (root : Pattern) (c : Fin 3) (mask : ℕ)
    (hg : root.mask < 2 ^ nbits root.colors.length) (hm : mask < 2^nbits root.colors.length) :
    I (X w color adj) (append root [c] root.mask) mask =
      named w (fun σ a => χ (obsP color adj root mask σ a) * (3*colorMass w color (σ c))) := by
  have hh (σ : Equiv.Perm (Fin 3)) :
      (∏ i : Fin [c].length, colorMass w color (σ ([c].get i))) = colorMass w color (σ c) := by
    change (∏ i : Fin 1, colorMass w color (σ ([c].get i))) = _
    rw [Fin.prod_univ_one]; rfl
  unfold append
  rw [isolate_moment w color adj root [c] mask hg hm]
  congr 1
  funext σ a
  rw [hh]
  norm_num

theorem add_marginal (w : V → ℚ) (hnorm : ∑ v, w v = 1)
    (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern)
    (hg : r.mask < 2 ^ nbits r.colors.length) :
    termsEval (X w color adj) (terms (.addMarg r)) = 0 := by
  classical
  have hm : 0 < 2^nbits r.colors.length := by positivity
  have hsum : (∑ c : Fin 3, I (X w color adj) (append r [c] r.mask) 0) =
      I (X w color adj) r 0 * 3 := by
    simp_rw [isolate_one w color adj r _ _ hg hm]
    rw [named_sum, I_eq_named, ← named_const]
    congr 1
    funext σ a
    simp only [← mul_assoc, ← Finset.mul_sum, total_colorMass, hnorm, mul_one]
  simpa [terms, colors3, atom, termsEval, Fin.sum_univ_three, add_assoc] using
    (show -3 * I (X w color adj) r 0 + ∑ c : Fin 3,
      I (X w color adj) (append r [c] r.mask) 0 = 0 by rw [hsum]; ring)

theorem host_pos (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (r : Pattern) :
    0 ≤ termsEval (X w color adj) (terms (.host r)) := by
  simpa [terms, termsEval, atom] using induced_nonneg w hw color adj r (colorMask r.colors)

theorem mass_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (r : Pattern) (c : Fin 3) (upper : Bool)
    (hg : r.mask < 2^nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (hb : ∀ c, 29/100 ≤ colorMass w color c ∧ colorMass w color c ≤ 71/200) :
    0 ≤ termsEval (X w color adj) (terms (.mass r c upper)) := by
  have h1 := isolate_one w color adj r c _ hg hm
  let f := fun σ a => χ (obsP color adj r (colorMask r.colors) σ a)
  have hlo : named w f * (87/100) ≤ I (X w color adj) (append r [c] r.mask) (colorMask r.colors) := by
    rw [h1, ← named_const]
    apply named_mono w hw
    intro σ a
    exact mul_le_mul_of_nonneg_left (by linarith [(hb (σ c)).1]) (χ_nonneg _)
  have hhi : I (X w color adj) (append r [c] r.mask) (colorMask r.colors) ≤ named w f * (213/200) := by
    rw [h1, ← named_const]
    apply named_mono w hw
    intro σ a
    exact mul_le_mul_of_nonneg_left (by linarith [(hb (σ c)).2]) (χ_nonneg _)
  have eqn : named w f = I (X w color adj) r (colorMask r.colors) := (I_eq_named ..).symm
  rw [eqn] at hlo hhi
  cases upper <;> simp [terms,termsEval,atom] <;> linarith

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V]

theorem forb_add_bit (p : Pattern) (mask z : ℕ) (hz : mask.testBit z = false) :
    forbBits {p with mask := p.mask ||| 2^z} mask = forbBits p mask := by
  unfold forbBits
  apply List.filter_congr
  intro i _
  by_cases hi : z=i
  · subst i; simp [hz]
  · simp [Nat.testBit_or, hi]

omit [Fintype V] in
theorem obsP_more_bit (color : V → Fin 3) (adj : V → V → Prop)
    (p : Pattern) (mask z : ℕ) (hz : mask.testBit z = false)
    (σ : Equiv.Perm (Fin 3)) (x : Fin p.colors.length → V) :
    obsP color adj {p with mask := p.mask ||| 2^z} mask σ x ↔
      obsP color adj p mask σ x ∧ bitEvent adj p.colors.length z x := by
  unfold obsP
  rw [forb_add_bit p mask z hz]
  simp only
  rw [req_or_bit]
  tauto

omit [Fintype V] in
theorem obsP_more_edge (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (p : Pattern) (mask : ℕ) (i j : Fin p.colors.length) (hij : i≠j)
    (hz : mask.testBit (bitIndex i.val j.val) = false)
    (σ : Equiv.Perm (Fin 3)) (x : Fin p.colors.length → V) :
    obsP color adj {p with mask := p.mask ||| edgeBit i.val j.val} mask σ x ↔
      obsP color adj p mask σ x ∧ adj (x i) (x j) := by
  rw [edgeBit, obsP_more_bit color adj p mask _ hz, bitEvent_at adj hs x i j hij]

def rootIndex (cl cs : List (Fin 3)) (i : Fin cl.length) : Fin (cl++cs).length :=
  Fin.cast (List.length_append (as:=cl) (bs:=cs)).symm (Fin.castAdd cs.length i)

def newIndex (cl cs : List (Fin 3)) (i : Fin cs.length) : Fin (cl++cs).length :=
  Fin.cast (List.length_append (as:=cl) (bs:=cs)).symm (Fin.natAdd cl.length i)

omit [Fintype V] in
theorem graft_root (cl cs : List (Fin 3)) (a : Fin cl.length → V) (b : Fin cs.length → V)
    (i : Fin cl.length) : graft cl cs a b (rootIndex cl cs i) = a i := by
  simp [graft, rootIndex]

omit [Fintype V] in
theorem graft_new (cl cs : List (Fin 3)) (a : Fin cl.length → V) (b : Fin cs.length → V)
    (i : Fin cs.length) : graft cl cs a b (newIndex cl cs i) = b i := by
  simp [graft, newIndex]

noncomputable def edgeMass (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (c d : Fin 3) : ℚ := E w (fun x : Fin 2 → V =>
      χ (color (x 0) = c ∧ color (x 1) = d ∧ adj (x 1) (x 0)))

omit [Fintype V] in
theorem pair_color (color : V → Fin 3) (c d : Fin 3)
    (σ : Equiv.Perm (Fin 3)) (b : Fin [c,d].length → V) :
    labEvent color [c,d] σ b ↔ color (b 0) = σ c ∧ color (b 1) = σ d := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rintro ⟨h0,h1⟩ i
    change Fin 2 at i
    fin_cases i
    · exact h0
    · exact h1

theorem pair_edge (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (c d : Fin 3) :
    I (X w color adj) (append r [c,d] (r.mask ||| edgeBit (r.colors.length+1) r.colors.length)) mask =
      named w (fun σ a => χ (obsP color adj r mask σ a) * (9*edgeMass w color adj (σ c) (σ d))) := by
  let i := newIndex r.colors [c,d] 1
  let j := newIndex r.colors [c,d] 0
  have hi : i.val = r.colors.length+1 := rfl
  have hj : j.val = r.colors.length := by simp [j,newIndex]
  have hij : i≠j := fun e => by have h := congrArg Fin.val e; rw [hi,hj] at h; omega
  have hz : mask.testBit (bitIndex i.val j.val) = false := by
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide)
      (bitIndex_ge_left (show r.colors.length ≤ i.val by omega))))
  unfold append
  have eb : edgeBit (r.colors.length+1) r.colors.length = edgeBit i.val j.val := by rw [hi,hj]
  rw [eb]
  rw [conditional_glue w color adj r [c,d] mask _ mask
    (fun σ _ (b : Fin [c,d].length → V) => color (b 0)=σ c ∧ color (b 1)=σ d ∧ adj (b 1) (b 0))]
  · have pow9 : (3:ℚ) ^ ([c,d] : List (Fin 3)).length = 9 := by norm_num
    rw [pow9]
    rfl
  · intro σ a b
    change obsP color adj {append r [c,d] r.mask with mask := r.mask ||| edgeBit i.val j.val}
      mask σ (graft r.colors [c,d] a b) ↔ _
    have hh := obsP_more_edge color adj hs (append r [c,d] r.mask) mask i j hij hz σ
      (graft r.colors [c,d] a b)
    have hroot := isolate_split color adj r [c,d] mask hg hm σ a b
    have hc := pair_color color c d σ b
    refine hh.trans ?_
    change (obsP color adj ⟨r.colors++[c,d],r.mask⟩ mask σ (graft r.colors [c,d] a b) ∧
      adj (graft r.colors [c,d] a b (newIndex r.colors [c,d] 1))
        (graft r.colors [c,d] a b (newIndex r.colors [c,d] 0))) ↔ _
    rw [hroot, hc, graft_new r.colors [c,d] a b 1, graft_new r.colors [c,d] a b 0]
    tauto

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V] {n : ℕ}

theorem E_sum_rows {J : Type} [Fintype J] (w : V → ℚ) (F : J → (Fin n → V) → ℚ) :
    (∑ j, E w (F j)) = E w (fun x => ∑ j, F j x) := by
  classical
  unfold E
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

noncomputable def density (w : V → ℚ) (adj : V → V → Prop) : ℚ := E w (fun x : Fin 2 → V =>
  χ (adj (x 1) (x 0)))

theorem edgeMass_sum (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (σ : Equiv.Perm (Fin 3)) :
    (∑ i, ∑ j, edgeMass w color adj (σ i) (σ j)) = density w adj := by
  classical
  unfold edgeMass density
  simp_rw [E_sum_rows]
  congr 1; funext x
  by_cases h : adj (x 1) (x 0)
  · change (∑ i, ∑ j, χ (color (x 0) = σ i ∧ color (x 1) = σ j ∧ _)) = _
    have hi (i : Fin 3) : color (x 0) = σ i ↔ i = σ.symm (color (x 0)) := by
      constructor
      · intro hh; rw [hh]; simp
      · rintro rfl; simp
    have hj (j : Fin 3) : color (x 1) = σ j ↔ j = σ.symm (color (x 1)) := by
      constructor
      · intro hh; rw [hh]; simp
      · rintro rfl; simp
    simp [χ, h, hi, hj, ite_and]
  · simp [χ,h]

theorem edgeMass_diag (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hcol : ∀ a b, adj a b → color a ≠ color b) (c : Fin 3) :
    edgeMass w color adj c c = 0 := by
  classical
  have hn (x : Fin 2 → V) : ¬ (color (x 0)=c ∧ color (x 1)=c ∧ adj (x 1) (x 0)) := by
    rintro ⟨h0,h1,he⟩
    exact hcol _ _ he (h1.trans h0.symm)
  simp [edgeMass, E, χ, hn]

theorem density_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hcol : ∀ a b, adj a b → color a ≠ color b) (r : Pattern) (upper : Bool)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (hd : 6/25 ≤ density w adj ∧ density w adj ≤ 1/4) :
    0 ≤ termsEval (X w color adj) (terms (.density r upper)) := by
  let X0 := X w color adj
  let h0 := I X0 r (colorMask r.colors)
  let t (i j : Fin 3) := I X0
    (append r [i,j] (r.mask ||| edgeBit (r.colors.length+1) r.colors.length)) (colorMask r.colors)
  have he (i j) : t i j = named w (fun σ a => χ (obsP color adj r (colorMask r.colors) σ a) *
      (9 * edgeMass w color adj (σ i) (σ j))) := pair_edge w color adj hs r _ hg hm i j
  have hdiag (i : Fin 3) : t i i = 0 := by
    rw [he]; simp [edgeMass_diag w color adj hcol, named,E]
  have hsum : (∑ i, ∑ j, t i j) = h0 * (9*density w adj) := by
    simp_rw [he,named_sum]
    rw [show h0 = named w (fun σ a => χ (obsP color adj r (colorMask r.colors) σ a))
      from I_eq_named w color adj r _, ← named_const]
    congr 1
    funext σ a
    simp only [← mul_assoc, ← Finset.mul_sum, edgeMass_sum]
  have hp : 0 ≤ h0 := induced_nonneg w hw color adj r _
  have bound := mul_le_mul_of_nonneg_left hd.1 hp
  have bound' := mul_le_mul_of_nonneg_left hd.2 hp
  simp only [Fin.sum_univ_three, hdiag, add_zero, zero_add] at hsum
  cases upper
  · change 0 ≤ -((6:ℚ)/25)*h0 + ((1:ℚ)/9*t 0 1 + ((1:ℚ)/9*t 0 2 +
      ((1:ℚ)/9*t 1 0 + ((1:ℚ)/9*t 1 2 + ((1:ℚ)/9*t 2 0 + ((1:ℚ)/9*t 2 1 + 0))))))
    nlinarith only [hsum,bound]
  · change 0 ≤ ((1:ℚ)/4)*h0 + (-((1:ℚ)/9)*t 0 1 + (-((1:ℚ)/9)*t 0 2 +
      (-((1:ℚ)/9)*t 1 0 + (-((1:ℚ)/9)*t 1 2 + (-((1:ℚ)/9)*t 2 0 + (-((1:ℚ)/9)*t 2 1 + 0))))))
    nlinarith only [hsum,bound']

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V] {n : ℕ}

noncomputable def E_vertex (w : V → ℚ) (F : V → ℚ) := ∑ x, w x * F x

theorem E_single (w : V → ℚ) (F : V → ℚ) :
    E w (fun x : Fin 1 → V => F (x 0)) = E_vertex w F := by
  classical
  unfold E E_vertex
  let : DecidableEq (Fin 1) := Classical.decEq _
  let e : (Fin 1 → V) ≃ V :=
    { toFun := fun x => x 0, invFun := fun v _ => v, right_inv := fun _ => rfl,
      left_inv := fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i)) }
  apply Fintype.sum_equiv e
  intro x
  simp only [Fin.prod_univ_one]
  rfl

def markMask (m n : Nat) : List (Fin n) → Nat
 | [] => m
 | i::is => markMask m n is ||| edgeBit n i.val

omit [Fintype V] in
theorem single_color (color : V → Fin 3) (c : Fin 3) (σ : Equiv.Perm (Fin 3))
    (b : Fin [c].length → V) : labEvent color [c] σ b ↔ color (b 0)=σ c := by
  constructor
  · exact fun h => h 0
  · intro h i
    have hi : i=0 := @Subsingleton.elim (Fin 1) inferInstance i 0
    subst i; exact h

omit [Fintype V] in
theorem marked_split (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (r : Pattern) (mask : ℕ) (hg : r.mask < 2 ^ nbits r.colors.length)
    (hm : mask < 2^nbits r.colors.length) (c : Fin 3) (marks : List (Fin r.colors.length))
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : Fin [c].length → V) :
    obsP color adj (append r [c] (markMask r.mask r.colors.length marks)) mask σ
      (graft r.colors [c] a b) ↔ obsP color adj r mask σ a ∧ color (b 0)=σ c ∧
        ∀ i ∈ marks, adj (b 0) (a i) := by
  induction marks with
  | nil =>
    simp only [markMask, List.not_mem_nil, false_implies, implies_true, and_true]
    exact (isolate_split color adj r [c] mask hg hm σ a b).trans (and_congr_right fun _ => single_color ..)
  | cons i is ih =>
    let p := append r [c] (markMask r.mask r.colors.length is)
    let j := newIndex r.colors [c] 0
    let l := rootIndex r.colors [c] i
    have hj : j.val = r.colors.length := by simp [j,newIndex]
    have hl : l.val = i.val := rfl
    have hjl : j ≠ l := fun e => by
      have hh := congrArg Fin.val e
      rw [hj,hl] at hh
      omega
    have hz : mask.testBit (bitIndex j.val l.val) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide)
        (bitIndex_ge_left (show r.colors.length ≤ j.val by omega))))
    have he := obsP_more_edge color adj hs p mask j l hjl hz σ (graft r.colors [c] a b)
    simp only [markMask, List.mem_cons, forall_eq_or_imp]
    refine he.trans ?_
    change (obsP color adj (append r [c] (markMask r.mask r.colors.length is)) mask σ
      (graft r.colors [c] a b) ∧ adj (graft r.colors [c] a b (newIndex r.colors [c] 0))
        (graft r.colors [c] a b (rootIndex r.colors [c] i))) ↔ _
    rw [ih, graft_new, graft_root]
    tauto

theorem marked_value (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2^nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (c : Fin 3) (marks : List (Fin r.colors.length)) :
    I (X w color adj) (append r [c] (markMask r.mask r.colors.length marks)) mask =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3* E_vertex w (fun v => χ (color v = σ c ∧ ∀ i ∈ marks, adj v (a i))))) := by
  unfold append
  rw [conditional_glue w color adj r [c] mask _ mask
    (fun σ a (b : Fin [c].length → V) => color (b 0)=σ c ∧ ∀ i ∈ marks, adj (b 0) (a i))
    (marked_split color adj hs r mask hg hm c marks)]
  congr 1; funext σ a
  have hh := E_single w (fun v => χ (color v = σ c ∧ ∀ i ∈ marks, adj v (a i)))
  rw [show (3:ℚ) ^ ([c] : List (Fin 3)).length = 3 by norm_num]
  exact congrArg (fun z => χ (obsP color adj r mask σ a)*(3*z)) hh

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V]

theorem weighted_event_colorSum (w : V → ℚ) (color : V → Fin 3) (σ : Equiv.Perm (Fin 3))
    (P : V → Prop) : (∑ c, E_vertex w (fun v => χ (color v = σ c ∧ P v))) =
      E_vertex w (fun v => χ (P v)) := by
  classical
  unfold E_vertex
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.mul_sum]
  congr 1
  have hc (i : Fin 3) : color v = σ i ↔ i = σ.symm (color v) := by
    constructor
    · intro h; rw [h]; simp
    · rintro rfl; simp
  by_cases hp : P v <;> simp [χ,hc,hp]

theorem marked_sum (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (marks : List (Fin r.colors.length)) :
    (∑ c : Fin 3, I (X w color adj) (append r [c] (markMask r.mask r.colors.length marks)) mask) =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3* E_vertex w (fun v => χ (∀ i ∈ marks, adj v (a i))))) := by
  simp_rw [marked_value w color adj hs r mask hg hm _ marks]
  rw [named_sum]
  congr 1; funext σ a
  simp only [← mul_assoc, ← Finset.mul_sum, weighted_event_colorSum]

theorem E_union (w : V → ℚ) (P Q : V → Prop) :
    E_vertex w (fun v => χ (P v ∨ Q v)) = E_vertex w (fun v => χ (P v)) +
      E_vertex w (fun v => χ (Q v)) - E_vertex w (fun v => χ (P v ∧ Q v)) := by
  classical
  unfold E_vertex
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro v _
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [χ,hp,hq]

/-- Joint rooted union row. The equality, not just its sign, is needed when
the same factor is multiplied by a squared conditional flag expression. -/
theorem uterms_value (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (i j : Fin r.colors.length) :
    termsEval (X w color adj) (uterms r mask i.val j.val) =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
        (3*(1/2 - E_vertex w (fun v => χ (adj v (a j) ∨ adj v (a i)))))) := by
  let cx := X w color adj
  let A (m : List (Fin r.colors.length)) := ∑ c : Fin 3, I cx (append r [c]
    (markMask r.mask r.colors.length m)) mask
  have decomp : termsEval cx (uterms r mask i.val j.val) =
      I cx r mask*(3/2) - A [i] - A [j] + A [j,i] := by
    simp [uterms,termsEval,colors3,A,markMask,atom,Fin.sum_univ_three]
    ring
  change termsEval cx (uterms r mask i.val j.val) = _
  rw [decomp]
  change I (X w color adj) r mask*(3/2) - _ - _ + _ = _
  rw [I_eq_named, ← named_const]
  have ha (m : List (Fin r.colors.length)) : A m = named w
      (fun σ a => χ (obsP color adj r mask σ a) * (3*E_vertex w (fun v => χ (∀ k ∈ m, adj v (a k))))) :=
    marked_sum w color adj hs r mask hg hm m
  rw [ha,ha,ha,← named_sub,← named_sub,← named_add]
  congr 1
  funext σ a
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp]
  rw [E_union]
  ring

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfGraph SparseHalfHarmonic

variable {V : Type} [Fintype V]

noncomputable def K (w : V → ℚ) (adj : V → V → Prop) (u v : V) := w u * w v * χ (adj u v)

noncomputable def onColor (color : V → Fin 3) (c : Fin 3) (f : V → ℚ) (v : V) : ℚ :=
  if color v=c then f v else 0

noncomputable def cdeg (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) (c : Fin 3)
    (v : V) : ℚ := ∑ u, w u * (if color u=c then χ (adj u v) else 0)

noncomputable def wc (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) (v : V) : ℚ :=
  if color v=c then w v else 0

theorem on_mass (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) (f : V → ℚ) :
    L w (onColor color c f) = ∑ v, wc w color c v*f v := by
  change (∑ _, _) = _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : color v=c <;> simp [onColor,wc,h]

theorem on_mass_one (w : V → ℚ) (color : V → Fin 3) (c : Fin 3) :
    L w (onColor color c 1) = colorMass w color c := by simp [on_mass,wc,colorMass]

theorem kernel_symm (w : V → ℚ) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (f g : V → ℚ) : Q (K w adj) f g = Q (K w adj) g f := by
  apply Q_symm
  intro x y
  have he : adj x y ↔ adj y x := ⟨hs x y, hs y x⟩
  simp only [K, he.eq, mul_comm (w x) (w y)]

theorem same_class_zero (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hc : ∀ u v, adj u v → color u ≠ color v) (c : Fin 3) (f g : V → ℚ) :
    Q (K w adj) (onColor color c f) (onColor color c g) = 0 := by
  unfold Q; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  by_cases hu : color u=c <;> by_cases hv : color v=c
  · have hn : ¬ adj u v := fun h => hc u v h (hu.trans hv.symm)
    simp [K,χ,hn]
  all_goals simp [onColor, hu, hv]

theorem one_cross (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (a b : Fin 3) (f : V → ℚ) :
    Q (K w adj) (onColor color a 1) (onColor color b f) =
      ∑ v, wc w color b v*(cdeg w color adj a v * f v) := by
  change (∑ u, ∑ v, K w adj u v * (onColor color a 1 u) * (onColor color b f v)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  simp only [cdeg, Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  by_cases hu : color u=a <;> by_cases hv : color v=b <;> simp [K,onColor,wc,hu,hv]
  ring

theorem two_cost (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (hc : ∀ u v, adj u v → color u ≠ color v)
    (a b : Fin 3) (f : V → ℚ) :
    Q (K w adj) (onColor color a 1 + onColor color b f) (onColor color a 1 + onColor color b f) =
      2*(∑ v, wc w color b v * (cdeg w color adj a v * f v)) := by
  simp only [map_add,LinearMap.add_apply,same_class_zero w color adj hc, add_zero,zero_add]
  rw [kernel_symm w adj hs (onColor color b f) (onColor color a 1), one_cross]
  ring

theorem heavy_bound (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (hc : ∀ u v, adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w adj) f f)
    (a b : Fin 3) (hab : a ≠ b) (f : V → ℚ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hm : 1 ≤ 2*(colorMass w color a + ∑ v, wc w color b v*f v)) :
    1/50 < ∑ v, wc w color b v * (cdeg w color adj a v * f v) := by
  have hbox (v : V) : 0 ≤ (onColor color a 1 + onColor color b f) v ∧
      (onColor color a 1 + onColor color b f) v ≤ 1 := by
    by_cases ha : color v=a
    · have hnot : color v≠b := by rwa [ha]
      simp only [Pi.add_apply, onColor, if_pos ha, if_neg hnot, Pi.one_apply, add_zero]
      exact ⟨zero_le_one,le_rfl⟩
    · by_cases hb : color v=b
      · simpa only [Pi.add_apply,onColor,if_neg ha,if_pos hb,zero_add] using hf v
      · simp only [Pi.add_apply,onColor,if_neg ha,if_neg hb,add_zero,le_refl,zero_le_one,and_self]
  have hheavy : 1 ≤ 2 * L w (onColor color a 1 + onColor color b f) := by
    rwa [map_add,on_mass_one,on_mass]
  have h := hn _ hbox hheavy
  rw [two_cost w color adj hs hc a b f] at h
  linarith

theorem harmonic_J (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hc : ∀ u v, adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w adj) f f)
    (a b c : Fin 3) (hab : a≠b) (hcb : c≠b) (hac : a≠c) :
    1/50 < ∑ v, wc w color b v * (cdeg w color adj a v * cdeg w color adj c v /
      (cdeg w color adj a v + cdeg w color adj c v)) := by
  apply harmonic_floor (wc w color b) (cdeg w color adj a) (cdeg w color adj c)
    (colorMass w color a) (colorMass w color c) (1/50)
  · change colorMass w color a + colorMass w color c + colorMass w color b = 1
    have hh := total_colorMass w color (Equiv.refl (Fin 3))
    simp only [Equiv.refl_apply, Fin.sum_univ_three,hw1] at hh
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith
  · intro v; exact Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (ite_nonneg (χ_nonneg _) le_rfl)
  · intro v; exact Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (ite_nonneg (χ_nonneg _) le_rfl)
  · exact heavy_bound w color adj hs hc hn a b hab
  · exact heavy_bound w color adj hs hc hn c b hcb

end Sparse128Quarter

-- Reused finite rational rounding argument from the merged Left to Solve reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R1.H2.R2.H2.R2.lean
-- The rounding proof is existing project work, not new mathematics in this submission.



namespace Sparse128Quarter

open SparseHalfSample SparseHalfGraph Finset

variable {V : Type} [Fintype V]

noncomputable def uniformW (_v : V) : ℚ := (Fintype.card V : ℚ)⁻¹

def Sparse (G : SimpleGraph V) : Prop := ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
  50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2

theorem uniform_mass [Nonempty V] : ∑ v : V, uniformW v = 1 := by
  have hn : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformW,hn]

theorem uniform_L (f : V → ℚ) : L uniformW f = (∑ v, f v) / Fintype.card V := by
  change (∑ v, (Fintype.card V : ℚ)⁻¹ * f v) = _
  rw [← Finset.mul_sum,div_eq_inv_mul]

theorem uniform_Q (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) :
    Q (K uniformW G.Adj) f f =
      (∑ u, ∑ v, if G.Adj u v then f u*f v else 0) / (Fintype.card V:ℚ)^2 := by
  classical
  change (∑ u, ∑ v, K uniformW G.Adj u v * f u * f v) = _
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases h : G.Adj u v <;> simp [K, uniformW, χ, h, div_eq_mul_inv]
  ring

theorem heavy_of_no_sparse [Nonempty V] (G : SimpleGraph V) (hn : ¬Sparse G)
    (f : V → ℚ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hm : 1 ≤ 2*L uniformW f) :
    1/25 < Q (K uniformW G.Adj) f f := by
  classical
  have hnpos : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [uniform_L] at hm
  rw [uniform_Q]
  by_contra! h
  have hc := (div_le_iff₀ (sq_pos_of_pos hnpos)).mp h
  have hm' : (Fintype.card V:ℚ)/2 ≤ ∑ v, f v := by
    have hh : (1:ℚ)/2 ≤ (∑ v, f v)/Fintype.card V := by linarith
    have := (le_div_iff₀ hnpos).mp hh
    linarith
  exact hn (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half_half G f hf hm' (by linarith))

theorem E_pair (w : V → ℚ) (F : V → V → ℚ) :
    E w (fun x : Fin 2 → V => F (x 0) (x 1)) = ∑ u, ∑ v, w u * w v * F u v := by
  classical
  rw [E_append (n:=1) (k:=1)]
  have he (a b : Fin 1 → V) : F (Fin.append a b 0) (Fin.append a b 1) = F (a 0) (b 0) := by
    change F (Fin.append a b (Fin.castAdd 1 0)) (Fin.append a b (Fin.natAdd 1 0)) = _
    rw [Fin.append_left, Fin.append_right]
  simp_rw [he, E_single w (F _)]
  rw [E_single w (fun u => E_vertex w (F u))]
  simp only [E_vertex, Finset.mul_sum, mul_assoc]

theorem ordered_density_eq (w : V → ℚ) (G : SimpleGraph V) :
    density w G.Adj = Q (K w G.Adj) 1 1 := by
  unfold density
  rw [E_pair w (fun u v => χ (G.Adj v u))]
  change (∑ u, ∑ v, w u*w v*χ (G.Adj v u)) = ∑ u, ∑ v, K w G.Adj u v * 1 * 1
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  simp only [K,mul_one,G.adj_comm v u]

theorem uniform_edge_density (G : SimpleGraph V) :
    density uniformW G.Adj = (2 * G.edgeSet.ncard : ℚ) / (Fintype.card V:ℚ)^2 := by
  classical
  rw [ordered_density_eq,uniform_Q]
  congr 1
  have eqn := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.two_mul_edgeSet_ncard G
  have braces (u : V) :
      (∑ v : V, if G.Adj u v then (1:ℚ) else 0) = (G.neighborSet u).ncard := by
    rw [OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.ncard_neighborSet_eq_card_filter]
    simp
  simp only [Pi.one_apply,mul_one,braces]
  exact_mod_cast eqn.symm

theorem union_measure [Nonempty V] (G : SimpleGraph V) (a b : V) :
    E_vertex uniformW (fun v => χ (G.Adj v a ∨ G.Adj v b)) =
      ((G.neighborSet a ∪ G.neighborSet b).ncard : ℚ) / Fintype.card V := by
  classical
  unfold E_vertex
  calc
    _ = (Fintype.card V : ℚ)⁻¹ * (∑ v : V, χ (G.Adj v a ∨ G.Adj v b)) := by
      rw [Finset.mul_sum]; rfl
    _ = _ := by
      rw [div_eq_inv_mul]; congr 1
      have he : G.neighborSet a ∪ G.neighborSet b =
          (((Finset.univ : Finset V).filter fun v => G.Adj v a ∨ G.Adj v b) : Set V) := by
        ext v; simp [SimpleGraph.mem_neighborSet,G.adj_comm v a,G.adj_comm v b]
      rw [he,Set.ncard_coe_finset]
      calc
        _ = ∑ _v ∈ (Finset.univ.filter fun v => G.Adj v a ∨ G.Adj v b), (1:ℚ) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _; unfold χ; split_ifs <;> rfl
        _ = _ := by simp

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample SparseHalfGraph Finset

variable {V : Type} [Fintype V]

end Sparse128Quarter


namespace Sparse128Quarter
open SparseHalfSample
variable {V : Type} [Fintype V]
def mixedGuard (r : Pattern) (i j : Nat) : Bool :=
  if hi : i < r.colors.length then if hj : j < r.colors.length then
    decide (r.colors.get ⟨i,hi⟩ ≠ r.colors.get ⟨j,hj⟩ ∧
      bitIndex i j ∈ forbBits r (colorMask r.colors)) else false else false

omit [Fintype V] in
theorem mixed_obs (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (r : Pattern) (i j : Fin r.colors.length) (h : mixedGuard r i.val j.val = true)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hobs : obsP color adj r (colorMask r.colors) σ a) :
    color (a i) ≠ color (a j) ∧ ¬adj (a i) (a j) := by
  simp only [mixedGuard, dif_pos i.isLt, dif_pos j.isLt, decide_eq_true_eq] at h
  have hn : i ≠ j := by rintro rfl; exact h.1 rfl
  refine ⟨?_,fun he => hobs.2.2 _ h.2 ((bitEvent_at adj hs a i j hn).mpr he)⟩
  rw [hobs.1 i,hobs.1 j]; exact fun e => h.1 (σ.injective e)

theorem union_valid_mixed (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (color : V → Fin 3)
    (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a) (r : Pattern)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : colorMask r.colors < 2^nbits r.colors.length)
    (i j : Fin r.colors.length) (hy : mixedGuard r i.val j.val=true)
    (hu : ∀ a b, color a ≠ color b → ¬adj a b →
      E_vertex w (fun v => χ (adj v b ∨ adj v a)) ≤ 1/2) :
    0 ≤ termsEval (X w color adj) (terms (.union2 r i.val j.val)) := by
  change 0 ≤ termsEval _ (uterms ..)
  rw [uterms_value w color adj hs r _ hg hm i j]
  apply named_nonneg w hw
  intro σ a
  by_cases ho : obsP color adj r (colorMask r.colors) σ a
  · have hh := mixed_obs color adj hs r i j hy σ a ho
    exact mul_nonneg (χ_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu _ _ hh.1 hh.2)))
  · simp [χ,ho]

def mixedFactor (r : Pattern) (o : Option (Nat × Nat)) : Bool :=
  match o with | none => true | some (i,j) => mixedGuard r i j

theorem uniform_pred (P : V → Prop) :
    E_vertex uniformW (fun v => χ (P v)) = (({v | P v} : Set V).ncard : ℚ) / Fintype.card V := by
  classical
  unfold E_vertex
  calc
    _ = (Fintype.card V : ℚ)⁻¹ * (∑ v : V, χ (P v)) := by rw [Finset.mul_sum];rfl
    _ = _ := by
      rw [div_eq_inv_mul];congr 1
      have hh : ({v | P v} : Set V) = ((Finset.univ.filter P : Finset V) : Set V) := by ext v;simp
      rw [hh,Set.ncard_coe_finset]
      calc
        _ = ∑ _v ∈ (Finset.univ.filter P : Finset V), (1:ℚ) := by
          rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro v _;unfold χ;split_ifs <;> rfl
        _ = _ := by simp

theorem uniform_class (color : V → Fin 3) (i : Fin 3) :
    colorMass uniformW color i = (({v | color v=i} : Set V).ncard:ℚ) / Fintype.card V := by
  rw [←uniform_pred]
  unfold colorMass E_vertex
  apply Finset.sum_congr rfl;intro v _
  by_cases h : color v=i <;> simp [χ,h]

theorem uniform_pair_cap [Nonempty V] (color : V → Fin 3) (G : SimpleGraph V)
    (hu : ∀ a b, color a ≠ color b → ¬G.Adj a b →
       2*(G.neighborSet a ∪ G.neighborSet b).ncard < Fintype.card V)
    (a b : V) (hab : color a ≠ color b) (he : ¬G.Adj a b) :
    E_vertex uniformW (fun v => χ (G.Adj v b ∨ G.Adj v a)) ≤ 1/2 := by
  rw [union_measure,Set.union_comm (G.neighborSet b)]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℚ)<Fintype.card V)).mpr
  have hh : 2*((G.neighborSet a ∪ G.neighborSet b).ncard:ℚ) < Fintype.card V := by exact_mod_cast hu a b hab he
  linarith


end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample SparseHalfGraph
variable {V : Type} [Fintype V]

theorem X_zero_columns (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) :
    X w color adj ⟨[],0⟩ = 1 := by
  classical
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by rw [Fintype.card_perm]; decide
  unfold X moment
  simp [E,hc]

theorem X_box (w : V → ℚ) (hw : ∀ v, 0≤ w v) (hw1 : ∑ v,w v=1)
    (color : V → Fin 3) (adj : V → V → Prop) (p : Pattern) :
    0 ≤ X w color adj p ∧ X w color adj p ≤ 3^p.colors.length := by
  refine ⟨moment_nonneg w hw color adj _ _,?_⟩
  have hh (i : Fin 3) : (∑v, if color v=i then w v else 0) ≤ 1 := by
    rw [←hw1]
    exact Finset.sum_le_sum fun v _ => by by_cases h : color v=i <;> simp [h,hw]
  simpa only [X,mul_one,Fintype.card_fin] using moment_upper w hw color adj p.colors.get (reqAdj p) 1 hh

/-- All input needed from the graph to validate a weighted certificate instance,
without appealing to any reduction premise not intrinsic to the target. -/
structure Context (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) : Prop where
  nonneg : ∀ v, 0≤ w v
  massOne : ∑v,w v=1
  proper : ∀ u v, G.Adj u v → color u≠color v
  triangle : ∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False
  heavy : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f
  masses : ∀ i, 29/100 ≤ colorMass w color i ∧ colorMass w color i ≤ 71/200
  densityRange : 6/25 ≤ density w G.Adj ∧ density w G.Adj ≤ 1/4
  unionBound : ∀ a b, color a ≠ color b → ¬G.Adj a b → E_vertex w (fun v => χ (G.Adj v b ∨ G.Adj v a)) ≤ 1/2

/-- Reduction to the weighted row-positivity and checked finite certificate. -/
def NumericSound (cert : List (ℤ × Row)) : Prop :=
  ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
  (∀ u v z, G.Adj u v → G.Adj u z → G.Adj v z → False) → Context w color G →
    intEval (X w color G.Adj) (capped cert)<0

theorem finish_H2 (cert : List (ℤ × Row)) (hv : NumericSound cert)
    (rows : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V),
      Context w color G → ∀ r∈cert, 0 ≤ (r.1:ℚ)*termsEval (X w color G.Adj) (terms r.2)) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H2 := by
  intro V _ G color n e N P p hcf hproper _ hn12 hedlo hedhi _ _ hp21 hp10 hpmax hpmin _ _ _ _ _ hunion _ _ _ _ _
  classical
  change Sparse G
  by_contra hn
  have hnpos : 0 < Fintype.card V := by change 12 ≤ Fintype.card V at hn12; omega
  let : Nonempty V := Fintype.card_pos_iff.mp hnpos
  let : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  have hpos : (0:ℚ)<Fintype.card V := by exact_mod_cast hnpos
  have htri (u v z) (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) : False :=
    hcf {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,huz,hvz⟩)
  have hw (v : V) : 0 ≤ uniformW v := by unfold uniformW; positivity
  have hw1 := uniform_mass (V:=V)
  have hhi : density uniformW G.Adj ≤ 1/4 := by
    rw [uniform_edge_density];apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh : 8*(G.edgeSet.ncard:ℚ) ≤ (Fintype.card V:ℚ)^2 := by exact_mod_cast hedhi
    linarith
  have hlo : 6/25 ≤ density uniformW G.Adj := by
    rw [uniform_edge_density];apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
    have hh : 3*(Fintype.card V:ℚ)^2 < 25*(G.edgeSet.ncard:ℚ) := by exact_mod_cast hedlo
    linarith
  have hclasses (i : Fin 3) : 29/100 ≤ colorMass uniformW color i ∧ colorMass uniformW color i ≤ 71/200 := by
    rw [uniform_class,le_div_iff₀ hpos,div_le_iff₀ hpos]
    have hmin : p 2 ≤ p i := by fin_cases i <;> first | exact le_rfl | exact hp21 | exact hp21.trans hp10
    have hmax : p i ≤ p 0 := by fin_cases i <;> first | exact le_rfl | exact hp10 | exact hp21.trans hp10
    have hnat : 29*n < 100*p i ∧ 200*p i < 71*n :=
      ⟨hpmin.trans_le (Nat.mul_le_mul_left 100 hmin), (Nat.mul_le_mul_left 200 hmax).trans_lt hpmax⟩
    change 29*(Fintype.card V) < 100*({v | color v=i} : Set V).ncard ∧
      200*({v | color v=i} : Set V).ncard < 71*(Fintype.card V) at hnat
    have hq : 29*(Fintype.card V:ℚ) < 100*(({v | color v=i} : Set V).ncard:ℚ) ∧
      200*(({v | color v=i} : Set V).ncard:ℚ) < 71*(Fintype.card V:ℚ) := by exact_mod_cast hnat
    constructor <;> linarith [hq.1,hq.2]
  have ctx : Context uniformW color G := ⟨hw,hw1,hproper,htri,heavy_of_no_sparse G hn,hclasses,⟨hlo,hhi⟩,
    uniform_pair_cap color G hunion⟩
  have neg := hv V uniformW color G htri ctx
  have nn := capped_nonneg (X uniformW color G.Adj) cert (fun t => induced_nonneg _ hw _ _ _ _)
    (rows V uniformW color G ctx)
  exact (not_lt_of_ge nn) neg

end Sparse128Quarter

namespace Sparse128Quarter

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- All certificate rows, split into the computational blocks used by the witness. -/
theorem merge_row_blocks : (List.range 32).flatMap blockRows = Data.cert.toList := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def allE : Lin FinalTerm := (List.range 32).flatMap groupE

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def totalE : Lin FinalTerm := patPack (fun t => match t with | .indexed n => n | .spill _ => 8000) allE

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- Strict negativity at the endpoints of the independent moment boxes,
after collecting all repeated moment occurrences with their signed coefficients. -/
def block_verdict : verdict totalE = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem blockSum_eq (X : Pattern → ℚ) (gs : List ℕ)
    (h : ∀ g∈gs, linVal (finalVal X) (groupE g) = intEval X (capped (blockRows g))) :
    linVal (finalVal X) (gs.flatMap groupE) = intEval X (capped (gs.flatMap blockRows)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,linVal_append,List.flatMap_cons]
    have ha (a b : List (ℤ × Row)) : capped (a++b) = capped a ++ capped b := List.flatMap_append
    rw [ha,intEval_append,h g (by simp),ih (fun g hg => h g (by simp [hg]))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- Outstanding row-block computations may be proved in any order.  Their conclusion
is an equality of genuine graph moments; no assumptions about per-row positivity
or symbolic certificate labels are made here. -/
theorem numeric_of_blocks
    (hb : ∀ (V : Type) [Fintype V] [Inhabited V] (w : V → ℚ) (color : V → Fin 3)
      (G : SimpleGraph V), Context w color G → ∀ g : ℕ, g<32 →
      linVal (finalVal (X w color G.Adj)) (groupE g) =
        intEval (X w color G.Adj) (capped (blockRows g))) : NumericSound Data.cert.toList := by
  intro V _ _ w color G _ ctx
  let Y := X w color G.Adj
  have he : Y (decodeDense 0) = 1 := by
    have hh : decodeDense 0 = ⟨[],0⟩ := by decide +kernel
    rw [hh]
    exact X_zero_columns w color G.Adj
  have hx := X_box w ctx.nonneg ctx.massOne color G.Adj
  have hv := block_verdict
  rw [verdict,Bool.and_eq_true,decide_eq_true_eq] at hv
  have cap := upperCost_sound Y he hx totalE hv.1
  have sg := blockSum_eq Y (List.range 32)
    (fun g hg => hb V w color G ctx g (List.mem_range.mp hg))
  rw [merge_row_blocks] at sg
  rw [totalE,val_patPack,allE,sg] at cap
  exact lt_of_le_of_lt cap (by exact_mod_cast hv.2)

end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter

theorem record_bounded {sid : ℕ} (r : Record) (h : bounded sid r) :
    ∀ q∈recordGhost r, q.1<2^nDigits sid := by
  cases r with
  | failed | zero => simp [recordGhost]
  | datum m k bs => exact ghost_bounded _ _ h

end Sparse128Quarter.Radix

namespace Sparse128Quarter
open Radix

theorem raw_all_bound (C : List (ℤ × Row)) (s : ℕ) :
 ∀ p∈(rawRecords C s).flatMap recordGhost, p.1<2^nDigits s := by
 intro p hp
 obtain ⟨r,hr,hp⟩:=List.mem_flatMap.mp hp
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hr
 exact record_bounded _ (raw_record_bounded _ _ _) p hp

theorem raw_all_val {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (hp : ∀u v, adj u v→cl u≠cl v) (C : List (ℤ × Row)) (s : ℕ)
 (H : (rawRecords C s).all good=true) :
 linVal (fun j => X w cl adj (shapePattern s j)) ((rawRecords C s).flatMap recordGhost) =
       linVal (stateVal (X w cl adj)) (inShape s (sourceStates C)) := by
 rw [sourceFor_eq]
 unfold rawRecords at H ⊢
 generalize sourceFor C s = atoms at H ⊢
 induction atoms with
 | nil => rfl
 | cons p tail ih =>
   have ha:=Bool.and_eq_true_iff.mp H
   simp only [List.map_cons,List.flatMap_cons,linVal_append,linVal_cons,
      raw_record_val w cl adj hp allLayout s p.1 p.2 ha.1, ih ha.2]

end Sparse128Quarter

namespace Sparse128Quarter
open Radix

def filteredBlock (g s : ℕ) := slimRows rowMask s (blockStart g) (blockRows g)
def vacuousPass (g s : ℕ) :=
  if (filteredBlock g s).isEmpty then (blockE g s).isEmpty else true
def vacuousOK := ∀g : Fin 32, ∀s : Fin 23, vacuousPass g s = true
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allVacuous : vacuousOK := by
 intro g; fin_cases g <;> decide +kernel

theorem filteredInputs (g s : ℕ) (hg : g<32) :
  inShape s (sourceStates (filteredBlock g s)) = inShape s (sourceStates (blockRows g)) :=
 rows_filtered g s hg

theorem emptyEvidence {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
 (g s : ℕ) (hg : g<32) (hs : s<23) (he : (filteredBlock g s).isEmpty=true) :
 linVal (finalVal (X w cl adj)) (blockE g s) =
 linVal (stateVal (X w cl adj)) (inShape s (sourceStates (blockRows g))) := by
  have hc:=allVacuous ⟨g,hg⟩ ⟨s,hs⟩
  have hh : (blockE g s).isEmpty=true := by simpa [vacuousPass,he] using hc
  rw [←filteredInputs _ _ hg,List.isEmpty_iff.mp he,List.isEmpty_iff.mp hh]
  rfl
end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter
def PieceSound (g s : ℕ) := ∀ {V : Type} [Fintype V] (w : V → ℚ) (c : V → Fin 3)
    (adj : V → V → Prop), (∀ u v, adj u v → c u≠c v) →
    (∀ u v t, adj u v → adj u t → adj v t → False) →
    linVal (finalVal (X w c adj)) (blockE g s) =
      linVal (stateVal (X w c adj)) (inShape s (sourceStates (blockRows g)))

theorem vacuous_piece (g s : ℕ) (hg : g<32) (hs : s<23) (he : (filteredBlock g s).isEmpty=true) :
    PieceSound g s := by intro V _ w c adj _ _; exact emptyEvidence w c adj g s hg hs he

theorem numeric_of_pieces
    (H : ∀ g : ℕ, g<32 → ∀ s : ℕ, s<23 → PieceSound g s) :
    NumericSound Data.cert.toList := by
  apply numeric_of_blocks
  intro V _ _ w color G ctx g hg
  let Y:=X w color G.Adj
  have hh (f : ℕ → Lin FinalTerm) (n : ℕ) :
      linVal (finalVal Y) ((List.range n).flatMap f) =
        (Finset.range n).sum (fun i => linVal (finalVal Y) (f i)) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]
  rw [groupE,hh,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ s : Fin 23, linVal (stateVal Y) (inShape s.val (sourceStates (blockRows g))) := by
      apply Finset.sum_congr rfl; intro s _
      exact H g hg s s.isLt w color G.Adj ctx.proper ctx.triangle
    _ = _ := (sum_shapes _ _).trans (source_val _ _)

end Sparse128Quarter.Radix

namespace Sparse128Quarter

open SparseHalfSample

variable {V : Type} [Fintype V]

/-- A concrete finite condition checked on each input harmonic term. It
asserts exactly a disjoint rooted pattern followed by a labeled star. -/
def starOK (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ) : Prop :=
  let cs := B::word
  let p := append r cs g
  let p0 := append r cs r.mask
  let center := newIndex r.colors cs 0
  let lf (k : Fin word.length) := newIndex r.colors cs k.succ
  forbBits p mask = forbBits p0 mask ∧
  ∀ i j : Fin (r.colors++cs).length, reqAdj p i j ↔ reqAdj p0 i j ∨
    ∃ k : Fin word.length, (i=lf k ∧ j=center) ∨ (i=center ∧ j=lf k)

instance (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ) :
    Decidable (starOK r B word g mask) := by
  unfold starOK
  dsimp only
  simp only [reqAdj, append]
  infer_instance

omit [Fintype V] in
theorem star_split (color : V → Fin 3) (G : SimpleGraph V)
    (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (hok : starOK r B word g mask) (σ : Equiv.Perm (Fin 3))
    (a : Fin r.colors.length → V) (b : Fin (B::word).length → V) :
    obsP color G.Adj (append r (B::word) g) mask σ (graft r.colors (B::word) a b) ↔
      obsP color G.Adj r mask σ a ∧ labEvent color (B::word) σ b ∧
        ∀ j : Fin word.length, G.Adj (b j.succ) (b 0) := by
  let cs := B::word
  let x := graft r.colors cs a b
  let p := append r cs g
  let p0 := append r cs r.mask
  let center := newIndex r.colors cs 0
  let lf (k : Fin word.length) := newIndex r.colors cs k.succ
  have hedge (q : Pattern) (y : Fin q.colors.length → V) :
      reqEvent G.Adj q.colors.length q.mask y ↔ ∀ i j, reqAdj q i j → G.Adj (y i) (y j) := by
    simp only [reqEvent,reqAdj,and_imp]
  obtain ⟨hb,hE⟩ := hok
  have hie : reqEvent G.Adj p.colors.length p.mask x ↔ reqEvent G.Adj p0.colors.length p0.mask x ∧
      ∀ j : Fin word.length, G.Adj (b j.succ) (b 0) := by
    rw [hedge p x,hedge p0 x]
    have hcenter : x center = b 0 := graft_new _ _ _ _ _
    have hf (k) : x (lf k) = b k.succ := graft_new _ _ _ _ _
    constructor
    · intro h
      constructor
      · exact fun i j h0 => h i j ((hE i j).mpr (Or.inl h0))
      · intro k
        have h1 := h (lf k) center ((hE _ _).mpr (Or.inr ⟨k,Or.inl ⟨rfl,rfl⟩⟩))
        simpa only [hf,hcenter] using h1
    · rintro ⟨h0,h1⟩ i j he
      rcases (hE i j).mp he with he | ⟨k, ⟨hi,hj⟩|⟨hi,hj⟩⟩
      · exact h0 i j he
      · subst i; subst j; change G.Adj (x (lf k)) (x center); rw [hf,hcenter]; exact h1 k
      · subst i; subst j; change G.Adj (x center) (x (lf k)); rw [hf,hcenter]; exact (h1 k).symm
  have hobs : obsP color G.Adj p mask σ x ↔ obsP color G.Adj p0 mask σ x ∧
      ∀ j : Fin word.length, G.Adj (b j.succ) (b 0) := by
    unfold obsP
    rw [hie,hb]
    tauto
  refine hobs.trans ?_
  have hroot := isolate_split color G.Adj r cs mask hg hm σ a b
  change (obsP color G.Adj ⟨r.colors++cs,r.mask⟩ mask σ x ∧ _) ↔ _
  rw [hroot]; tauto

theorem E_cons (w : V → ℚ) {n : ℕ} (F : V → (Fin n → V) → ℚ) :
    E w (fun x : Fin (n+1) → V => F (x 0) (Fin.tail x)) =
      E_vertex w (fun u => E w (F u)) := by
  classical
  unfold E E_vertex
  let : DecidableEq (Fin (n+1)) := Classical.decEq _
  let : DecidableEq (Fin n) := Classical.decEq _
  let e : (Fin (n+1) → V) ≃ V × (Fin n → V) :=
    { toFun := fun x => (x 0, Fin.tail x)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => by simp
      right_inv := fun p => by simp }
  calc
    _ = ∑ p : V × (Fin n → V), w p.1*(∏ j, w (p.2 j))*F p.1 p.2 := by
      apply Fintype.sum_equiv e
      intro x; rw [Fin.prod_univ_succ]; rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]; simp [Finset.mul_sum,mul_assoc]

omit [Fintype V] in
theorem star_cond (color : V → Fin 3) (G : SimpleGraph V) (B : Fin 3) (word : List (Fin 3))
    (σ : Equiv.Perm (Fin 3)) (b : Fin (B::word).length → V) :
    χ (labEvent color (B::word) σ b ∧ ∀ j : Fin word.length, G.Adj (b j.succ) (b 0)) =
      χ (color (b 0)=σ B) * ∏ j : Fin word.length,
        χ (color (b j.succ) = σ (word.get j) ∧ G.Adj (b j.succ) (b 0)) := by
  classical
  have eqn : labEvent color (B::word) σ b ↔ color (b 0)=σ B ∧
      ∀ j : Fin word.length, color (b j.succ) = σ (word.get j) := by
    constructor
    · exact fun h => ⟨h 0,fun j => h j.succ⟩
    · rintro ⟨h0,hs⟩ i
      exact Fin.cases h0 hs i
  rw [eqn]
  by_cases h0 : color (b 0)=σ B
  · have eq2 : ((color (b 0)=σ B ∧ ∀ j : Fin word.length, color (b j.succ)=σ (word.get j)) ∧
        ∀ j : Fin word.length, G.Adj (b j.succ) (b 0)) ↔
        ∀ j : Fin word.length, color (b j.succ)=σ (word.get j) ∧ G.Adj (b j.succ) (b 0) := by
      grind
    rw [eq2,show χ (color (b 0)=σ B)=1 from if_pos h0,one_mul]
    by_cases h : ∀ j : Fin word.length, color (b j.succ)=σ (word.get j) ∧ G.Adj (b j.succ) (b 0)
    · rw [show χ _=1 from if_pos h]
      symm; exact Finset.prod_eq_one fun j _ => if_pos (h j)
    · obtain ⟨j,hj⟩ := not_forall.mp h
      rw [show χ _=0 from if_neg h]
      symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · simp [χ,h0]

theorem star_inner (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (B : Fin 3) (word : List (Fin 3)) (σ : Equiv.Perm (Fin 3)) :
    E w (fun b => χ (labEvent color (B::word) σ b ∧ ∀ j : Fin word.length, G.Adj (b j.succ) (b 0))) =
      ∑ v, wc w color (σ B) v * ∏ j : Fin word.length, cdeg w color G.Adj (σ (word.get j)) v := by
  classical
  simp_rw [star_cond]
  let P (v : V) (ys : Fin word.length → V) := ∏ j : Fin word.length,
    χ (color (ys j)=σ (word.get j) ∧ G.Adj (ys j) v)
  have he (v : V) : E w (P v) = ∏ j : Fin word.length, cdeg w color G.Adj (σ (word.get j)) v := by
    unfold P
    rw [E_prod w (fun j y => χ (color y=σ (word.get j) ∧ G.Adj y v))]
    apply Finset.prod_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro u _
    rw [χ_and]
    by_cases h : color u=σ (word.get j)
    · rw [show χ (color u=σ (word.get j))=1 from if_pos h, if_pos h, one_mul]
    · rw [show χ (color u=σ (word.get j))=0 from if_neg h, if_neg h, zero_mul]
  change E w (fun x : Fin (word.length+1) → V => χ (color (x 0)=σ B) * P (x 0) (Fin.tail x)) = _
  rw [E_cons w (fun v ys => χ (color v=σ B) * P v ys)]
  unfold E_vertex
  apply Finset.sum_congr rfl; intro v _
  dsimp only
  rw [show (fun ys => χ (color v=σ B)*P v ys) = (fun ys => P v ys*χ (color v=σ B)) by funext; ring,
    E_mul_const,he]
  by_cases h : color v=σ B <;> simp [wc,χ,h]

theorem star_value (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (r : Pattern) (B : Fin 3) (word : List (Fin 3)) (g mask : ℕ)
    (hg : r.mask < 2 ^ nbits r.colors.length) (hm : mask < 2^nbits r.colors.length)
    (hok : starOK r B word g mask) :
    I (X w color G.Adj) (append r (B::word) g) mask = named w (fun σ a =>
      χ (obsP color G.Adj r mask σ a) * (3^(word.length+1) *
        ∑ v, wc w color (σ B) v * ∏ j : Fin word.length, cdeg w color G.Adj (σ (word.get j)) v)) := by
  unfold append
  rw [conditional_glue w color G.Adj r (B::word) mask g mask
    (fun σ _ b => labEvent color (B::word) σ b ∧ ∀ j : Fin word.length, G.Adj (b j.succ) (b 0))
    (star_split color G r B word g mask hg hm hok)]
  simp_rw [star_inner]; rfl

end Sparse128Quarter

namespace Sparse128Quarter

/-- Bivariate polynomial, kept as a list of signed rational monomials. -/
structure HMon where
  c : ℚ
  i : ℕ
  j : ℕ
  deriving DecidableEq, BEq, Repr, Inhabited

def HMon.at (z : HMon) (p q : ℚ) : ℚ := z.c * p^z.i * q^z.j
def hpval (l : List HMon) (p q : ℚ) : ℚ := (l.map (·.at p q)).sum
def hsmul (c : ℚ) (l : List HMon) := l.map fun z => {z with c := c*z.c}
def hpmul (l r : List HMon) := l.flatMap fun x => r.map fun y => (⟨x.c*y.c, x.i+y.i, x.j+y.j⟩ : HMon)
def hconst (c : ℚ) : List HMon := [⟨c,0,0⟩]
def hvarD : List HMon := [⟨1,1,0⟩,⟨1,0,1⟩]
def hvarZ : List HMon := [⟨1,1,0⟩,⟨-1,0,1⟩]
def htarget (k : ℕ) (T : ℚ) : List HMon :=
  let d := hvarD
  let z2 := hpmul hvarZ hvarZ
  let d2 := hpmul d d
  let d3 := hpmul d d2
  if k=2 then d ++ hsmul (-1/T^2) (hpmul z2 (hconst (2*T) ++ hsmul (-1) d))
  else d ++ hsmul (-1/T^4) (hpmul z2
    (hconst (4*T^3) ++ hsmul (-6*T^2) d ++ hsmul (4*T) d2 ++ hsmul (-1) d3))

@[simp] theorem hpval_append (l r : List HMon) (p q : ℚ) :
    hpval (l++r) p q = hpval l p q + hpval r p q := by simp [hpval]
@[simp] theorem hpval_smul (c : ℚ) (l : List HMon) (p q : ℚ) :
    hpval (hsmul c l) p q = c*hpval l p q := by
  induction l with
  | nil => simp [hpval,hsmul]
  | cons a t ih => change c*a.c*p^a.i*q^a.j + hpval (hsmul c t) p q = c*(a.c*p^a.i*q^a.j+hpval t p q)
                   rw [ih]; ring

theorem hmul_one (x : HMon) (l : List HMon) (p q : ℚ) :
    hpval (l.map fun y => ⟨x.c*y.c,x.i+y.i,x.j+y.j⟩) p q = x.at p q * hpval l p q := by
  induction l with
  | nil => simp [hpval]
  | cons a t ih =>
    change x.c*a.c*p^(x.i+a.i)*q^(x.j+a.j)+hpval _ p q = x.at p q*(a.at p q+hpval t p q)
    rw [ih,pow_add,pow_add]; unfold HMon.at; ring

@[simp] theorem hpval_mul (l r : List HMon) (p q : ℚ) :
    hpval (hpmul l r) p q = hpval l p q*hpval r p q := by
  induction l with
  | nil => simp [hpmul,hpval]
  | cons a t ih => rw [show hpmul (a::t) r = _++hpmul t r by rfl,hpval_append,hmul_one,ih]
                   change _ = (a.at p q+hpval t p q)*hpval r p q; ring

theorem htarget_ge (k : ℕ) (hk : k=2 ∨ k=4) (T p q : ℚ) (hT : 0<T)
    (hp : 0≤ p) (hq : 0≤ q) : 4*(p*q/(p+q)) ≤ hpval (htarget k T) p q := by
  have hd := add_nonneg hp hq
  have hz : p+q=0 → p-q=0 := by intro h; linarith
  rw [SparseHalfHarmonic.harmonic_variance]
  rcases hk with rfl|rfl
  · have hh := SparseHalfHarmonic.cubic_minorant (p+q) (p-q) T hd hz
    simp only [htarget,if_true,hpval_append,hpval_smul,hpval_mul]
    simp [hvarD,hvarZ,hconst,hpval,HMon.at] at ⊢
    have hh' := (div_le_iff₀ (sq_pos_of_pos hT)).mpr
      (show (p-q)^2*(2*T-(p+q)) ≤ (p-q)^2/(p+q)*T^2 by linarith)
    linear_combination hh'
  · have hh := SparseHalfHarmonic.quintic_minorant (p+q) (p-q) T hd hz
    simp only [htarget,show ¬(4:ℕ)=2 by decide,if_false,hpval_append,hpval_smul,hpval_mul]
    simp [hvarD,hvarZ,hconst,hpval,HMon.at] at ⊢
    have hh' := (div_le_iff₀ (pow_pos hT 4)).mpr
      (show (p-q)^2*(4*T^3-6*T^2*(p+q)+4*T*(p+q)^2-(p+q)^3) ≤ (p-q)^2/(p+q)*T^4 by linarith)
    linear_combination hh'

/-- Accumulator. Sorted monomial keys, zeros dropped. -/
def insertMon (a : HMon) : List HMon → List HMon
  | [] => if a.c=0 then [] else [a]
  | b::t =>
    if (a.i,a.j) = (b.i,b.j) then
      if a.c+b.c=0 then t else {b with c:=a.c+b.c}::t
    else if a.i<b.i || (a.i==b.i && a.j<b.j) then
      if a.c=0 then b::t else a::b::t
    else b::insertMon a t
def normMon : List HMon → List HMon
  | [] => []
  | a::t => insertMon a (normMon t)

theorem val_insert (a : HMon) (l : List HMon) (p q : ℚ) :
    hpval (insertMon a l) p q = a.at p q + hpval l p q := by
  induction l with
  | nil => by_cases h : a.c=0 <;> simp [insertMon,h,HMon.at,hpval]
  | cons b t ih =>
    by_cases h : (a.i,a.j) = (b.i,b.j)
    · have h1 : a.i=b.i := congrArg Prod.fst h
      have h2 : a.j=b.j := congrArg Prod.snd h
      by_cases hz : a.c+b.c=0
      · simp only [insertMon,hz,if_true,hpval,List.map_cons,List.sum_cons,HMon.at,h1,h2]
        have hh : a.c= -b.c := by linarith
        rw [hh]; ring
      · simp only [insertMon,hz,if_true,if_false,hpval,List.map_cons,List.sum_cons,HMon.at,h1,h2]; ring
    · simp only [insertMon,h,if_false]
      split
      · split
        · rename_i hz; simp [HMon.at,hz]
        · rfl
      · change b.at p q+hpval (insertMon a t) p q = a.at p q+(b.at p q+hpval t p q)
        rw [ih]; ring

theorem val_norm (l : List HMon) (p q : ℚ) : hpval (normMon l) p q = hpval l p q := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [normMon,val_insert,ih]; rfl

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample SparseHalfGraph
variable {V : Type} [Fintype V]

structure HSpec where
  word : List (Fin 3)
  g : ℕ
  z : ℚ
  deriving DecidableEq, BEq, Repr, Inhabited

def hspecs (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) : List HSpec :=
  let t := r.colors.length
  let a := colors3.filter (· != B)
  a.map (fun x => ⟨[x], r.mask ||| edgeBit (t+1) t, 1/9⟩) ++
    (List.range k).flatMap fun n => (words a (n+2)).map fun w =>
      let c : ℚ := -( (-1 : ℚ)^n * k.choose (n+1) / (T^(n+1) * 3^(n+3)))
      let m := ((List.range w.length).map fun i => edgeBit (t+i+1) t).sum
      ⟨w, r.mask ||| m, if w[0]? == w[1]? then c else -c⟩

def HSpec.toTerm (r : Pattern) (B : Fin 3) (s : HSpec) :=
  atom s.z (append r (B::s.word) s.g) (colorMask r.colors)

def HSpec.monom (a c : Fin 3) (s : HSpec) : HMon :=
  ⟨s.z*3^(s.word.length+1),s.word.count a,s.word.count c⟩

def hLocal (B : Fin 3) : Fin 3 × Fin 3 :=
  if B=0 then (1,2) else if B=1 then (0,2) else (0,1)

def hChecks (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) : Prop :=
  let a := (hLocal B).1
  let c := (hLocal B).2
  let ss := hspecs r B k T
  (k=2 ∨ k=4) ∧ 0<T ∧ r.mask<2^nbits r.colors.length ∧ colorMask r.colors<2^nbits r.colors.length ∧
  harmonicTerms r B k T =
    (atom (-(2/25)) r (colorMask r.colors)) :: ss.map (HSpec.toTerm r B) ∧
  (∀ s ∈ ss, starOK r B s.word s.g (colorMask r.colors) ∧ ∀ x∈s.word, x=a ∨ x=c) ∧
  normMon (ss.map (HSpec.monom a c)) = normMon (htarget k T)

instance (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) : Decidable (hChecks r B k T) := by
  unfold hChecks
  dsimp only
  infer_instance

theorem word_prod (l : List (Fin 3)) (d : Fin 3 → ℚ) (a c : Fin 3) (hac : a≠c)
    (h : ∀ x ∈ l, x=a ∨ x=c) :
    (∏ j : Fin l.length, d (l.get j)) = d a ^ l.count a * d c ^ l.count c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [show (∏ j : Fin (x::l).length, d ((x::l).get j)) =
      d x * ∏ j : Fin l.length, d (l.get j) from Fin.prod_univ_succ _ ,h']
    rcases h x (List.mem_cons_self ..) with rfl|rfl <;>
      simp [hac,Ne.symm hac,pow_succ] <;> ring

theorem hslist_value (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V)
    (r : Pattern) (B a c : Fin 3) (hac : a≠c) (ss : List HSpec)
    (hg : r.mask<2^nbits r.colors.length) (hm : colorMask r.colors<2^nbits r.colors.length)
    (hs : ∀ s ∈ ss, starOK r B s.word s.g (colorMask r.colors) ∧ ∀ x∈s.word, x=a ∨ x=c) :
    termsEval (X w color G.Adj) (ss.map (HSpec.toTerm r B)) = named w
      (fun σ x => χ (obsP color G.Adj r (colorMask r.colors) σ x) *
        ∑ v, wc w color (σ B) v * hpval (ss.map (HSpec.monom a c))
          (cdeg w color G.Adj (σ a) v) (cdeg w color G.Adj (σ c) v)) := by
  induction ss with
  | nil => simp [hpval,named,E]
  | cons s t ih =>
    have h := hs s (List.mem_cons_self ..)
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    change s.z * I (X w color G.Adj) (append r (B::s.word) s.g) (colorMask r.colors) + termsEval (X w color G.Adj) (t.map (HSpec.toTerm r B)) = _
    rw [star_value w color G r B s.word s.g _ hg hm h.1,ht,mul_comm s.z,←named_const,←named_add]
    congr 1; funext σ x
    have wh (v : V) : (∏ j : Fin s.word.length, cdeg w color G.Adj (σ (s.word.get j)) v) =
        cdeg w color G.Adj (σ a) v ^ s.word.count a * cdeg w color G.Adj (σ c) v ^ s.word.count c :=
      word_prod s.word (fun i => cdeg w color G.Adj (σ i) v) a c hac h.2
    simp only [wh]
    simp only [hpval,List.map_cons,List.sum_cons,HSpec.monom,HMon.at,mul_add,Finset.sum_add_distrib]
    simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _; ring

theorem harmonic_valid (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v=1)
    (color : V → Fin 3) (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → color u ≠ color v)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (r : Pattern) (B : Fin 3) (k : ℕ) (T : ℚ) (h : hChecks r B k T) :
    0 ≤ termsEval (X w color G.Adj) (terms (.harmonic r B k T)) := by
  let a := (hLocal B).1
  let c := (hLocal B).2
  have hh : a≠B ∧ c≠B ∧ a≠c :=
    (by decide : ∀ B : Fin 3, (hLocal B).1 ≠ B ∧ (hLocal B).2 ≠ B ∧ (hLocal B).1 ≠ (hLocal B).2) B
  obtain ⟨hk,hT,hg,hm,ht,hs,hp⟩ := h
  change 0 ≤ termsEval _ (harmonicTerms r B k T)
  rw [ht,eval_cons,hslist_value w color G r B a c hh.2.2 _ hg hm hs,I_eq_named]
  simp only [atom]
  rw [mul_comm (-(2/25):ℚ),←named_const,←named_add]
  apply named_nonneg w hw
  intro σ x
  have hj := harmonic_J w hw hw1 color G.Adj (fun _ _ => G.adj_symm) hc hn
    (σ a) (σ B) (σ c) (σ.injective.ne hh.1) (σ.injective.ne hh.2.1) (σ.injective.ne hh.2.2)
  have dn (i v) : 0 ≤ cdeg w color G.Adj i v :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (ite_nonneg (χ_nonneg _) le_rfl)
  have hsum : 4 * (∑ v, wc w color (σ B) v * (cdeg w color G.Adj (σ a) v*cdeg w color G.Adj (σ c) v/
      (cdeg w color G.Adj (σ a) v + cdeg w color G.Adj (σ c) v))) ≤
      ∑ v, wc w color (σ B) v * hpval ((hspecs r B k T).map (HSpec.monom a c))
        (cdeg w color G.Adj (σ a) v) (cdeg w color G.Adj (σ c) v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [mul_left_comm,← val_norm, hp, val_norm]
    exact mul_le_mul_of_nonneg_left (htarget_ge k hk T _ _ hT (dn _ _) (dn _ _))
      (ite_nonneg (hw v) le_rfl)
  rw [← mul_add]
  exact mul_nonneg (χ_nonneg _) (by linarith)

end Sparse128Quarter

namespace Sparse128Quarter

def hGuardB : Row → Bool
  | .harmonic r B k T => decide (hChecks r B k T)
  | _ => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def hGuards : Data.cert.toList.all (fun s => hGuardB s.2) = true := by decide +kernel

theorem hCertCheck {z : ℤ} {r : Pattern} {B : Fin 3} {k : ℕ} {T : ℚ}
    (h : (z,Row.harmonic r B k T) ∈ Data.cert.toList) : hChecks r B k T := by
  exact of_decide_eq_true (List.all_eq_true.mp hGuards _ h)

end Sparse128Quarter

namespace Sparse128Quarter

def rootFits (r : Pattern) := decide (r.mask<2^nbits r.colors.length ∧ colorMask r.colors<2^nbits r.colors.length)

def lightChecks (entry : ℤ × Row) : Bool :=
  let z := entry.1
  match entry.2 with
  | .addMarg r => rootFits r
  | .mass r _ _ | .density r _ => decide (0≤ z) && rootFits r
  | .union2 r i j => (decide (0≤ z) && rootFits r && decide (i<r.colors.length ∧ j<r.colors.length)) && mixedGuard r i j
  | _ => decide (0≤ z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def lightGuards : Data.cert.toList.all lightChecks = true := by decide +kernel

variable {V : Type} [Fintype V]
theorem all_rows (w : V → ℚ) (color : V → Fin 3) (G : SimpleGraph V) (ctx : Context w color G)
    (profiles : ∀ z r tab rad, (z,Row.profile r tab rad) ∈ Data.cert.toList →
      0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab rad)))
    (squares : ∀ z r f u, (z,Row.square r f u) ∈ Data.cert.toList →
      0 ≤ termsEval (X w color G.Adj) (terms (.square r f u))) :
    ∀ x∈Data.cert.toList, 0 ≤ (x.1:ℚ)*termsEval (X w color G.Adj) (terms x.2) := by
  rintro ⟨z,row⟩ hmem
  have hh := List.all_eq_true.mp lightGuards _ hmem
  cases row with
  | addMarg r =>
    simp only [lightChecks,rootFits,decide_eq_true_eq] at hh
    rw [add_marginal w ctx.massOne color G.Adj r hh.1,mul_zero]
  | mass r i u =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    exact mul_nonneg (by exact_mod_cast hh.1) (mass_valid w ctx.nonneg color G.Adj r i u hh.2.1 hh.2.2 ctx.masses)
  | density r u =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    exact mul_nonneg (by exact_mod_cast hh.1) (density_valid w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
      ctx.proper r u hh.2.1 hh.2.2 ctx.densityRange)
  | union2 r i j =>
    simp only [lightChecks,Bool.and_eq_true,rootFits,decide_eq_true_eq] at hh
    rcases hh with ⟨⟨⟨hz,hg,hm⟩,hi,hj⟩,hy⟩
    exact mul_nonneg (by exact_mod_cast hz) (union_valid_mixed w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm)
      r hg hm ⟨i,hi⟩ ⟨j,hj⟩ hy ctx.unionBound)
  | harmonic r B k T =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (harmonic_valid w ctx.nonneg ctx.massOne
      color G ctx.proper ctx.heavy r B k T (hCertCheck hmem))
  | host r =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (host_pos w ctx.nonneg color G.Adj r)
  | profile r p u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (profiles _ _ _ _ hmem)
  | square r f u =>
    exact mul_nonneg (by exact_mod_cast (of_decide_eq_true hh : 0≤ z)) (squares _ _ _ _ hmem)

end Sparse128Quarter

namespace Sparse128Quarter

/-- Required ordered edge in a finite prefix, now indexed by naturals. -/
def reqN (n mask i j : Nat) : Prop :=
  i<n ∧ j<n ∧ i≠j ∧ mask.testBit (bitIndex i j) = true
instance (n mask i j : Nat) : Decidable (reqN n mask i j) :=
  inferInstanceAs (Decidable (i<n ∧ j<n ∧ i≠j ∧ mask.testBit (bitIndex i j) = true))

def reqNEvent {V : Type} (adj : V → V → Prop) (n mask : Nat) (f : Nat → V) : Prop :=
  ∀ i j, reqN n mask i j → adj (f i) (f j)

def extendSample {V : Type} [Inhabited V] {n} (f : Fin n → V) (i : Nat) : V :=
  if hi : i<n then f ⟨i,hi⟩ else default

def spliceNat {V : Type} (t : Nat) (a b : Nat → V) (i : Nat) : V :=
  if i<t then a i else b (i-t)

theorem reqN_spec {V : Type} {adj : V → V → Prop} {n m : Nat} {f : Fin n → V} {v : Nat → V}
    (h : ∀ i : Fin n, f i = v i.val) : reqEvent adj n m f ↔ reqNEvent adj n m v := by
  constructor
  · intro H i j ⟨hi,hj,hn,he⟩
    let x : Fin n := ⟨i,hi⟩
    let y : Fin n := ⟨j,hj⟩
    simpa only [h x,h y] using H x y (fun e => hn (congrArg Fin.val e)) he
  · intro H i j hn he
    rw [h i,h j]
    exact H i.val j.val ⟨i.isLt,j.isLt,fun k => hn (Fin.ext k),he⟩

theorem graft_as_splice {V : Type} [Inhabited V] (cl cs : List (Fin 3))
    (a : Fin cl.length → V) (b : Fin cs.length → V) (i : Fin (cl++cs).length) :
    graft cl cs a b i = spliceNat cl.length (extendSample a) (extendSample b) i.val := by
  by_cases h : i.val < cl.length
  · let j : Fin cl.length := ⟨i.val,h⟩
    have e : i = rootIndex cl cs j := Fin.ext rfl
    rw [e, graft_root]
    change a j = spliceNat cl.length (extendSample a) (extendSample b) i.val
    simp [spliceNat,h,extendSample,j]
  · have hh : i.val < cl.length + cs.length := i.isLt.trans_le (le_of_eq List.length_append)
    let j : Fin cs.length := ⟨i.val-cl.length,by omega⟩
    have er : (newIndex cl cs j).val = cl.length+j.val := rfl
    have e : i = newIndex cl cs j := Fin.ext (by rw [er]; dsimp [j]; omega)
    rw [e, graft_new, er]
    simp [spliceNat,extendSample,j,show i.val-cl.length < cs.length by omega]

def jointCode (r p q : Pattern) : Nat :=
  let t:=r.colors.length
  let k:=p.colors.length
  ((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIndex i j)).foldl
    (fun z (i,j) => z ||| edgeBit (i+k) (if j<t then j else j+k)) (r.mask ||| p.mask)

def jointFlag (r p q : Pattern) : Pattern := append r (p.colors++q.colors) (jointCode r p q)

def rightPos (t k i : Nat) : Nat := if i<t then i else i+k
def unRight (t k i : Nat) : Nat := if i<t then i else i-k
def rightOK (t k i : Nat) : Prop := i < t ∨ t + k ≤ i
instance (t k i : Nat) : Decidable (rightOK t k i) := inferInstanceAs (Decidable (i < t ∨ t + k ≤ i))

/-- This decidable compatibility guard has no graph parameter. It compares all
ordered edge slots; a root slot is shared, left extras unshifted, right extras
shifted by the whole left block. -/
def joinEdges (t k l a b c g : Nat) : Prop :=
  ∀ i j : Fin (t+k+l),
    reqN (t+k+l) g i.val j.val ↔
      reqN t a i.val j.val ∨ reqN (t+k) b i.val j.val ∨
      (rightOK t k i.val ∧ rightOK t k j.val ∧ reqN (t+l) c (unRight t k i.val) (unRight t k j.val))
instance (t k l a b c g : Nat) : Decidable (joinEdges t k l a b c g) :=
  inferInstanceAs (Decidable (∀ i j : Fin (t+k+l), reqN (t+k+l) g i.val j.val ↔ _))

def goodJoint (r p q : Pattern) (mask : Nat) : Bool :=
  decide (joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask (jointCode r p q)) &&
    (forbBits (jointFlag r p q) mask == forbBits r mask)

theorem join_reqN {V : Type} (adj : V → V → Prop) (t k l a b c g : Nat)
    (H : joinEdges t k l a b c g) (f v w : Nat → V) :
    reqNEvent adj (t+k+l) g (spliceNat t f (spliceNat k v w)) ↔
      reqNEvent adj t a f ∧ reqNEvent adj (t+k) b (spliceNat t f v) ∧
        reqNEvent adj (t+l) c (spliceNat t f w) := by
  let T := spliceNat t f (spliceNat k v w)
  have ht (i) (hi : i<t) : T i = f i := by simp [T,spliceNat,hi]
  have hl (i) (hi : i<t+k) : T i = spliceNat t f v i := by
    by_cases h : i<t
    · simp [T,spliceNat,h]
    · have h1 : i-t<k := by omega
      simp [T,spliceNat,h,h1]
  have hr (i) (hi : rightOK t k i) : T i = spliceNat t f w (unRight t k i) := by
    rcases hi with h|h
    · simp [T,spliceNat,unRight,h]
    · have h1 : ¬ i<t := by omega
      have h2 : ¬ i-t<k := by omega
      have h3 : ¬ i-k<t := by omega
      simp only [T,spliceNat,unRight,if_neg h1,if_neg h2,if_neg h3]
      congr 1; omega
  have he (i) : rightOK t k (rightPos t k i) ∧ unRight t k (rightPos t k i)=i := by
    by_cases h:i<t
    · simp [rightOK,unRight,rightPos,h]
    · have h1 : ¬ i+k<t := by omega
      simp [rightOK,unRight,rightPos,h,h1]; omega
  have hp (i) (hi:i<t+l) : rightPos t k i<t+k+l := by unfold rightPos; split <;> omega
  constructor
  · intro ht0
    change reqNEvent adj (t+k+l) g T at ht0
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      have hi:=hij.1; have hj:=hij.2.1
      have hlat := (H ⟨i,by omega⟩ ⟨j,by omega⟩).mpr (Or.inl hij)
      simpa only [ht i hi,ht j hj] using ht0 i j hlat
    · intro i j hij
      have hi:=hij.1; have hj:=hij.2.1
      have hlat := (H ⟨i,by omega⟩ ⟨j,by omega⟩).mpr (Or.inr (Or.inl hij))
      simpa only [hl i hi,hl j hj] using ht0 i j hlat
    · intro i j hij
      obtain ⟨ai,ei⟩:=he i; obtain ⟨aj,ej⟩:=he j
      have h0 := (H ⟨_,hp i hij.1⟩ ⟨_,hp j hij.2.1⟩).mpr (Or.inr (Or.inr
        ⟨ai,aj,by simpa only [ei,ej] using hij⟩))
      simpa only [hr _ ai,hr _ aj,ei,ej] using ht0 _ _ h0
  · rintro ⟨h0,h1,h2⟩ i j hij
    change adj (T i) (T j)
    rcases (H ⟨_,hij.1⟩ ⟨_,hij.2.1⟩).mp hij with ha | hb | ⟨hi,hj,hc⟩
    · rw [ht i ha.1,ht j ha.2.1]; exact h0 i j ha
    · rw [hl i hb.1,hl j hb.2.1]; exact h1 i j hb
    · rw [hr i hi,hr j hj]; exact h2 _ _ hc

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample

variable {V : Type} [Inhabited V]

def flagEvent (color : V → Fin 3) (adj : V → V → Prop) (r p : Pattern)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : Fin p.colors.length → V) : Prop :=
  labEvent color p.colors σ b ∧ reqNEvent adj (r.colors.length+p.colors.length) p.mask
    (spliceNat r.colors.length (extendSample a) (extendSample b))

theorem graft3_splice (r p q : Pattern) (a : Fin r.colors.length → V)
    (b : Fin p.colors.length → V) (c : Fin q.colors.length → V)
    (i : Fin (jointFlag r p q).colors.length) :
    graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c) i =
       spliceNat r.colors.length (extendSample a)
        (spliceNat p.colors.length (extendSample b) (extendSample c)) i.val := by
  change Fin (r.colors++(p.colors++q.colors)).length at i
  rw [graft_as_splice r.colors (p.colors++q.colors) a (graft p.colors q.colors b c) i]
  by_cases hi : i.val < r.colors.length
  · simp [spliceNat,hi]
  · have hh : i.val < r.colors.length + (p.colors++q.colors).length :=
      i.isLt.trans_le (le_of_eq List.length_append)
    have hj : i.val-r.colors.length < (p.colors++q.colors).length := by omega
    simpa only [spliceNat, if_neg hi, extendSample, dif_pos hj] using
      graft_as_splice p.colors q.colors b c ⟨i.val-r.colors.length,hj⟩

theorem join_obsP (color : V → Fin 3) (adj : V → V → Prop)
    (r p q : Pattern) (mask : Nat) (hok : goodJoint r p q mask = true)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (b : Fin p.colors.length → V) (c : Fin q.colors.length → V) :
    obsP color adj (jointFlag r p q) mask σ
        (graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)) ↔
      obsP color adj r mask σ a ∧ flagEvent color adj r p σ a b ∧ flagEvent color adj r q σ a c := by
  obtain ⟨hc,hm⟩ := Bool.and_eq_true_iff.mp hok
  have hedge : joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask
      (jointCode r p q) := of_decide_eq_true hc
  have hmask : forbBits (jointFlag r p q) mask = forbBits r mask := by simpa using hm
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  let T:=graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)
  have heq : (jointFlag r p q).colors.length=t+k+l := by simp [jointFlag,append,t,k,l, Nat.add_assoc]
  have reqRoot : reqEvent adj t r.mask a ↔ reqNEvent adj t r.mask (extendSample a) :=
    reqN_spec (fun (i : Fin r.colors.length) => by simp [extendSample,i.isLt])
  have reqTot := reqN_spec (adj:=adj) (m:=jointCode r p q) (graft3_splice r p q a b c)
  
  have hb (z) (hz : z ∈ forbBits r mask) : bitEvent adj (jointFlag r p q).colors.length z T ↔
      bitEvent adj t z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ (forb_small _ _ _ _ hz) a _)
  change (_ ∧ reqEvent adj (jointFlag r p q).colors.length (jointCode r p q) T ∧
      ∀ z ∈ forbBits (jointFlag r p q) mask, ¬bitEvent adj (jointFlag r p q).colors.length z T)
    ↔ (_ ∧ reqEvent adj t r.mask a ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  rw [hmask, reqRoot]
  have hreq : reqEvent adj (jointFlag r p q).colors.length (jointCode r p q) T ↔
      reqNEvent adj t r.mask (extendSample a) ∧ _ :=
    reqTot.trans (by rw [heq]; exact join_reqN adj t k l _ _ _ _ hedge _ _ _)
  rw [hreq]
  change (labEvent color (r.colors++(p.colors++q.colors)) σ T ∧ _) ↔ _
  rw [lab_graft, lab_graft]
  have hz0 : (∀ z ∈ forbBits r mask, ¬bitEvent adj (jointFlag r p q).colors.length z T) ↔
      ∀ z ∈ forbBits r mask, ¬bitEvent adj t z a := forall_congr' fun z =>
    forall_congr' fun hz => not_congr (hb z hz)
  rw [hz0]
  tauto

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample

variable {V : Type} [Inhabited V] [Fintype V]

omit [Inhabited V] in
theorem E_graft (w : V → ℚ) (cl cs : List (Fin 3)) (F : (Fin (cl++cs).length → V) → ℚ) :
    E w F = E w (fun b => E w (fun c => F (graft cl cs b c))) := by
  rw [E_relabel w (finCongr (show (cl++cs).length=cl.length+cs.length from List.length_append)) F,
    E_append (n:=cl.length) (k:=cs.length)]
  rfl

noncomputable def flagVal (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (r p : Pattern) (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) : ℚ :=
  3^p.colors.length * E w (fun b => χ (flagEvent color adj r p σ a b))

def rootOf (r p q : Pattern) (x : Fin (jointFlag r p q).colors.length → V) :
    Fin r.colors.length → V := fun i => x (rootIndex r.colors (p.colors++q.colors) i)

omit [Inhabited V] in
theorem E_sep {k l : Nat} (w : V → ℚ) (u v : ℚ)
    (P : (Fin k → V) → ℚ) (Q : (Fin l → V) → ℚ) :
    E w (fun a => E w (fun b => u*(P a * Q b)*v)) = u * E w P * E w Q * v := by
  have hh (a) : E w (fun b => u*(P a * Q b)*v) = E w Q * (u*P a*v) := by
    conv_lhs=>arg 2; ext b; rw [show u*(P a*Q b)*v = Q b * (u*P a*v) by ring]
    rw [E_mul_const]
  simp_rw [hh]
  rw [show (fun a => E w Q * (u*P a*v)) = fun a => P a * (E w Q*u*v) by funext a; ring,E_mul_const]
  ring

theorem joint_weight (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (r p q : Pattern) (mask : Nat) (hok : goodJoint r p q mask = true)
    (U : Equiv.Perm (Fin 3) → (Fin r.colors.length → V) → ℚ) :
    named w (fun σ x => χ (obsP color adj (jointFlag r p q) mask σ x) * U σ (rootOf r p q x)) =
     named w (fun σ a => (χ (obsP color adj r mask σ a)*U σ a) *
       (flagVal w color adj r p σ a * flagVal w color adj r q σ a)) := by
  let F := fun σ (x : Fin (r.colors++(p.colors++q.colors)).length → V) =>
    χ (obsP color adj (jointFlag r p q) mask σ x) * U σ (rootOf r p q x)
  change named w F = _
  rw [named_graft w r.colors (p.colors++q.colors) F]
  dsimp only [F]
  congr 1
  funext σ a
  rw [E_graft w p.colors q.colors]
  have hr (b : Fin p.colors.length → V) (c : Fin q.colors.length → V) :
      rootOf r p q (graft r.colors (p.colors++q.colors) a (graft p.colors q.colors b c)) = a :=
    funext fun i => graft_root .. 
  simp_rw [hr,join_obsP color adj r p q mask hok,χ_and]
  rw [E_sep]
  simp only [flagVal,List.length_append,pow_add]
  ring

theorem joint_unweighted (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (r p q : Pattern) (mask : Nat) (hok : goodJoint r p q mask = true) :
    I (X w color adj) (jointFlag r p q) mask =
      named w (fun σ a => χ (obsP color adj r mask σ a) *
      (flagVal w color adj r p σ a * flagVal w color adj r q σ a)) := by
  rw [I_eq_named]
  simpa only [mul_one] using joint_weight w color adj r p q mask hok (fun _ _=>1)

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample

variable {V : Type} [Inhabited V] [Fintype V]

def sqPair (r : Pattern) (p q : Pattern × ℚ) (o : Option (Nat × Nat)) : List Term :=
  let m:=colorMask r.colors
  let joint:=jointFlag r p.1 q.1
  match o with
  | none => [atom (p.2*q.2) joint m]
  | some (i,j) => scaleTerms (p.2*q.2) (uterms joint m i j)

theorem sqFlat (r : Pattern) (flags : List (Pattern × ℚ)) (o) :
    sqTerms r flags o = flags.flatMap (fun p => flags.flatMap (fun q => sqPair r p q o)) := rfl

theorem eval_scaled (Y : Pattern → ℚ) (c : ℚ) (a : List Term) :
    termsEval Y (scaleTerms c a) = c*termsEval Y a := by
  induction a with
  | nil => simp [scaleTerms,termsEval]
  | cons h t ih =>
    change (c*h.coeff)*I Y h.required h.absent + termsEval Y (scaleTerms c t) =
       c*(h.coeff*I Y h.required h.absent + termsEval Y t)
    rw [ih]; ring

noncomputable def Ufactor (w : V → ℚ) (adj : V → V → Prop) (r : Pattern)
    (o : Option (Nat × Nat)) (a : Fin r.colors.length → V) : ℚ :=
  match o with
  | none => 1
  | some (i,j) => 3*(1/2 - E_vertex w (fun v => χ (adj v (extendSample a j) ∨ adj v (extendSample a i))))

def factorFits (r : Pattern) (o : Option (Nat×Nat)) : Prop :=
  match o with
  | none => True
  | some (i,j) => i<r.colors.length ∧ j<r.colors.length

def jointSmall (r p q : Pattern) : Prop :=
    (jointFlag r p q).mask < 2 ^ nbits (jointFlag r p q).colors.length ∧
    colorMask r.colors < 2 ^ nbits (jointFlag r p q).colors.length

theorem sqPair_sem (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a) (r : Pattern) (p q : Pattern × ℚ) (o : Option (Nat × Nat))
    (hf : factorFits r o) (hok : goodJoint r p.1 q.1 (colorMask r.colors)=true)
    (hl : jointSmall r p.1 q.1) :
    termsEval (X w color adj) (sqPair r p q o) = named w (fun σ a =>
       (χ (obsP color adj r (colorMask r.colors) σ a) * Ufactor w adj r o a) *
       (p.2*flagVal w color adj r p.1 σ a) * (q.2*flagVal w color adj r q.1 σ a)) := by
  let g:=jointFlag r p.1 q.1; let m:=colorMask r.colors
  suffices hh : termsEval (X w color adj) (sqPair r p q o) =
       (p.2*q.2)*named w (fun σ a => (χ (obsP color adj r m σ a)*Ufactor w adj r o a) *
         (flagVal w color adj r p.1 σ a*flagVal w color adj r q.1 σ a)) by
    rw [hh,mul_comm (p.2*q.2),← named_const]
    congr 1; funext σ a; ring
  cases o with
  | none =>
    change (p.2*q.2)*I _ g m+0 = _
    rw [add_zero,joint_unweighted w color adj r p.1 q.1 m hok]
    simp [Ufactor]
  | some ij =>
    obtain ⟨i,j⟩:=ij
    obtain ⟨hi,hj⟩:=hf
    let ia : Fin r.colors.length := ⟨i,hi⟩
    let ja : Fin r.colors.length := ⟨j,hj⟩
    let ib : Fin g.colors.length := rootIndex r.colors (p.1.colors++q.1.colors) ia
    let jb : Fin g.colors.length := rootIndex r.colors (p.1.colors++q.1.colors) ja
    change termsEval _ (scaleTerms (p.2*q.2) (uterms g m ib.val jb.val)) = _
    rw [eval_scaled,uterms_value w color adj hs g m hl.1 hl.2 ib jb]
    congr 1
    have hu (x : Fin g.colors.length → V) : Ufactor w adj r (some (i,j)) (rootOf r p.1 q.1 x) =
        3*(1/2-E_vertex w (fun v => χ (adj v (x jb) ∨ adj v (x ib)))) := by
      simp only [Ufactor,extendSample,dif_pos hi,dif_pos hj]; rfl
    simpa only [hu] using joint_weight w color adj r p.1 q.1 m hok
      (fun _ a=>Ufactor w adj r (some (i,j)) a)

omit [Inhabited V] in
theorem eval_collect {n : Nat} {A : Type} (R : Pattern → ℚ) (w : V → ℚ)
    (xs : List A) (ts : A → List Term) (U : Equiv.Perm (Fin 3) → (Fin n → V) → ℚ)
    (F : A → Equiv.Perm (Fin 3) → (Fin n → V) → ℚ)
    (h : ∀ x∈xs, termsEval R (ts x) = named w (fun σ a=>U σ a * F x σ a)) :
    termsEval R (xs.flatMap ts) = named w (fun σ a=>U σ a * (xs.map (fun x=>F x σ a)).sum) := by
  induction xs with
  | nil => simp [termsEval,named,E]
  | cons x xs ih =>
    rw [List.flatMap_cons, eval_append,h x (by simp), ih (fun y hy=> h y (by simp [hy])), ← named_add]
    congr 1; funext σ a; simp [mul_add]

theorem square_valid_mixed (w : V → ℚ) (hw : ∀ v, 0≤w v) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b, adj a b → adj b a)
    (hu : ∀ a b, color a ≠ color b → ¬adj a b → E_vertex w (fun v=>χ (adj v b ∨ adj v a)) ≤ 1/2)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat)) (hf : factorFits r o) (hy : mixedFactor r o = true)
    (hg : ∀ p∈flags, ∀ q∈flags, goodJoint r p.1 q.1 (colorMask r.colors)=true ∧ jointSmall r p.1 q.1) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  let R:=X w color adj; let m:=colorMask r.colors
  let U:=fun σ a=>χ (obsP color adj r m σ a)*Ufactor w adj r o a
  let F:=fun (p : Pattern×ℚ) σ a=>p.2*flagVal w color adj r p.1 σ a
  let S:=fun σ a=>(flags.map (fun p=>F p σ a)).sum
  change 0 ≤ termsEval R (sqTerms r flags o)
  rw [sqFlat]
  have hi (p) (hp : p∈flags) : termsEval R (flags.flatMap (fun q=>sqPair r p q o)) =
      named w (fun σ a=>(U σ a * S σ a)*F p σ a) := by
    rw [eval_collect R w flags (fun q=>sqPair r p q o) (fun σ a=>U σ a * F p σ a) F
      (fun q hq=>sqPair_sem w color adj hs r p q o hf (hg p hp q hq).1 (hg p hp q hq).2)]
    congr 1; funext σ a; change U σ a * F p σ a * S σ a = _; ring
  rw [eval_collect R w flags _ (fun σ a=>U σ a*S σ a) F hi]
  apply named_nonneg w hw
  intro σ a
  change 0 ≤ U σ a*S σ a*S σ a
  rw [mul_assoc]
  apply mul_nonneg _ (mul_self_nonneg _)
  by_cases ho : obsP color adj r m σ a
  · apply mul_nonneg (χ_nonneg _)
    cases o with
    | none => exact zero_le_one
    | some ij =>
      obtain ⟨i,j⟩:=ij
      have ⟨hi,hj⟩:=hf
      have hc := mixed_obs color adj hs r ⟨i,hi⟩ ⟨j,hj⟩ hy σ a ho
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by simpa [extendSample,hi,hj] using hu _ _ hc.1 hc.2))
  · simp [U,χ,ho]

end Sparse128Quarter

namespace Sparse128Quarter

def guardedSq : Row → Bool
  | .square r f o =>
    let m:=colorMask r.colors
    ((match o with | none => true | some (i,j) => decide (i<r.colors.length ∧ j<r.colors.length)) && mixedFactor r o) &&
    f.all (fun p=>f.all (fun q=>goodJoint r p.1 q.1 m &&
      decide ((jointFlag r p.1 q.1).mask < 2 ^ nbits (jointFlag r p.1 q.1).colors.length ∧
        m < 2 ^ nbits (jointFlag r p.1 q.1).colors.length)))
  | _ => true

theorem square_of_guard {V : Type} [Inhabited V] [Fintype V] (w : V → ℚ) (hw : ∀ v, 0≤ w v)
    (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b, adj a b → adj b a)
    (hu : ∀ a b, color a ≠ color b → ¬adj a b → E_vertex w (fun v=>χ (adj v b ∨ adj v a)) ≤ 1/2)
    (r : Pattern) (flags : List (Pattern × ℚ)) (o : Option (Nat × Nat))
    (h : guardedSq (.square r flags o)=true) :
    0 ≤ termsEval (X w color adj) (terms (.square r flags o)) := by
  obtain ⟨hf0,hg⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨hf,hy⟩:=Bool.and_eq_true_iff.mp hf0
  apply square_valid_mixed w hw color adj hs hu r flags o
  · cases o with
    | none => trivial
    | some ij => unfold factorFits; exact of_decide_eq_true hf
  · exact hy
  · intro p hp q hq
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hg p hp) q hq
    obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hh
    refine ⟨ha,?_⟩; unfold jointSmall; exact of_decide_eq_true hb

end Sparse128Quarter

namespace Sparse128Quarter

open SparseHalfSample SparseHalfGraph

variable {V : Type} [Fintype V]

theorem subKernel_symm (w : V → ℚ) (G : SimpleGraph V) (c : ℚ) (f g : V → ℚ) :
    Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) f g = Q (fun u v => w u*w v*(χ (G.Adj u v)-c)) g f := by
  apply Q_symm
  intro u v
  rw [G.adj_comm u v,mul_comm (w u) (w v)]

theorem profile_graph_test (w : V → ℚ) (hnorm : ∑ v, w v=1) (G : SimpleGraph V)
    (hn : ∀ f : V → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 1 ≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hρ : density w G.Adj ≤ 1/4) (q : V → ℚ) (hq : ∀ v, 0≤ q v ∧ q v≤ 1) (R : ℚ) (hR : 0<R) :
    0 ≤ E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1) * (χ (G.Adj (x 0) (x 1)) - 4/25) +
      ((1/4:ℚ)-4/25)/R * (2*q (x 0)-1-R) * (2*q (x 1)-1-R)) := by
  let s : V → ℚ := fun v => 2*q v-1
  let B := Q (fun u v => w u*w v*(χ (G.Adj u v)-(4:ℚ)/25))
  have hL : L w 1 = 1 := by simpa [L] using hnorm
  have hh (f : V → ℚ) (hf : ∀ v, 0≤ f v ∧ f v≤ 1) (hm : L w f=1/2) : 0 < B f f := by
    change 0 < Q _ _ _
    rw [Q_center,hm]
    have h := hn f hf (by rw [hm]; norm_num)
    change 1/25 < Q (fun u v => w u*w v*χ (G.Adj u v)) f f at h
    linarith
  have hB : B 1 1 ≤ 1/4-4/25 := by
    change Q _ _ _ ≤ _
    rw [Q_center, hL]
    rw [ordered_density_eq] at hρ
    change Q (K w G.Adj) 1 1 - 4/25*1*1 ≤ _
    linarith
  have h := SparseHalfProfile.profile _ B hL (subKernel_symm w G _) hh s
    (fun v => ⟨by dsimp [s]; linarith [(hq v).1], by dsimp [s]; linarith [(hq v).2]⟩)
    (1/4-4/25) R hR (by norm_num) hB
  let Z : V → ℚ := fun v => 2*q v-1-R
  have hLZ : L w Z = L w s-R := by
    change (∑ v, w v * (s v-R)) = (∑ v, w v*s v)-R
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hnorm,one_mul]
  have eZ : (∑ u, ∑ v, w u*w v*(((1/4:ℚ)-4/25)/R*Z u*Z v)) =
      ((1/4:ℚ)-4/25)/R * (L w Z)^2 := by
    change _ = _*(∑ v, w v*Z v)^2
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    ring
  have eqn : E w (fun x : Fin 2 → V =>
      4*q (x 0)*q (x 1)*(χ (G.Adj (x 0) (x 1))-4/25) +
      ((1/4:ℚ)-4/25)/R*Z (x 0)*Z (x 1)) =
      B (1+s) (1+s)+ ((1/4:ℚ)-4/25)/R *(L w s-R)^2 := by
    rw [E_pair w (fun u v => 4*q u*q v*(χ (G.Adj u v)-4/25)+((1/4:ℚ)-4/25)/R*Z u*Z v)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [eZ,hLZ]
    congr 1
    change _ = ∑ u, ∑ v, w u*w v*(χ (G.Adj u v)-4/25)*(1+s u)*(1+s v)
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    dsimp [s]; ring
  exact eqn.symm ▸ h

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample

def posBits (p : Pattern) := (allIndices p.colors.length).filter (p.mask.testBit ·)

theorem req_pos {V : Type} (adj : V → V → Prop) (p : Pattern) (x : Fin p.colors.length → V) :
    reqEvent adj p.colors.length p.mask x ↔ ∀ z ∈ posBits p, bitEvent adj p.colors.length z x := by
  constructor
  · intro h z hz i j hn he
    exact h i j hn (he ▸ (List.mem_filter.mp hz).2)
  · intro h i j hn hb
    let z := bitIndex i.val j.val
    have hz : z∈posBits p := List.mem_filter.mpr ⟨List.mem_range.mpr
      (bitIndex_less i.isLt j.isLt (fun e=>hn (Fin.ext e))),hb⟩
    exact h z hz i j hn rfl

def profPat (r : Pattern) (u v : Probe) : Pattern :=
  let t:=r.colors.length
  append r [u.col,v.col] (r.mask ||| (u.bits * 2^nbits t) ||| (v.bits*2^nbits (t+1)))
def profMask (r : Pattern) (u v : Probe) : Nat :=
  dropBit (colorMask (profPat r u v).colors) (bitIndex (r.colors.length+1) r.colors.length)

def starSrc (r : Pattern) (u : Probe) (positive : Bool) : List Nat :=
  (List.range r.colors.length).filter fun j =>
    if positive then u.bits.testBit j else r.colors[j]! != u.col && !(u.bits.testBit j)

def starList (r : Pattern) (u : Probe) (k : Nat) (positive : Bool) : List Nat :=
  (starSrc r u positive).map (fun i=>nbits k+i)

def profShape (r : Pattern) (u v : Probe) : Bool :=
  let p:=profPat r u v; let m:=profMask r u v; let t:=r.colors.length
  posBits p == posBits r ++ starList r u t true ++ starList r v (t+1) true &&
  forbBits p m == forbBits r (colorMask r.colors) ++ starList r u t false ++ starList r v (t+1) false &&
  !(m.testBit (bitIndex (t+1) t))

variable {V : Type} [Inhabited V]

def starEvent (adj : V → V → Prop) (r : Pattern) (u : Probe) (a : Fin r.colors.length → V) (b : V) : Prop :=
  (∀ i ∈ starSrc r u true, adj b (extendSample a i)) ∧
  (∀ i ∈ starSrc r u false, ¬ adj b (extendSample a i))

def probeHolds (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (u : Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : V) : Prop :=
  color b = σ u.col ∧ starEvent adj r u a b

theorem starBit (adj : V → V → Prop) (hs : ∀ a b,adj a b→adj b a)
    (cl : List (Fin 3)) (c d : Fin 3) (a : Fin cl.length → V) (b : Fin [c,d].length → V)
    (k : Fin [c,d].length) (i : Nat) (hi : i<cl.length) :
    bitEvent adj (cl++[c,d]).length (nbits (cl.length+k.val)+i) (graft cl [c,d] a b) ↔
      adj (b k) (extendSample a i) := by
  let l : Fin cl.length := ⟨i,hi⟩
  let v:=newIndex cl [c,d] k; let u:=rootIndex cl [c,d] l
  have hv : v.val=cl.length+k.val := rfl
  have hu : u.val=i := rfl
  have hh : v≠u := by intro e; have he:=congrArg Fin.val e; rw [hv,hu] at he; omega
  have he : bitIndex v.val u.val = nbits (cl.length+k.val)+i := by rw [hv,hu,bitIndex_order (by omega)]
  rw [← he,bitEvent_at adj hs _ v u hh, graft_new, graft_root]
  simp [extendSample,hi,l]

theorem prof_obs (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b,adj a b→adj b a)
    (r : Pattern) (u v : Probe) (ok : profShape r u v=true)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (b : Fin [u.col,v.col].length → V) :
    obsP color adj (profPat r u v) (profMask r u v) σ (graft r.colors [u.col,v.col] a b) ↔
      obsP color adj r (colorMask r.colors) σ a ∧ probeHolds color adj r u σ a (b 0) ∧
      probeHolds color adj r v σ a (b 1) := by
  simp only [profShape,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨hp,hn⟩,_⟩ := ok
  let t:=r.colors.length
  let x:=graft r.colors [u.col,v.col] a b
  let n:=(r.colors++[u.col,v.col]).length
  have rootB (z : Nat) (hz : z < nbits t) : bitEvent adj n z x ↔ bitEvent adj t z a :=
    (bit_cast _ _ _ _).trans (bit_prefix adj _ hz a b)
  have ex (p : Probe) (s : Bool) (k : Fin [u.col,v.col].length) (Q : Prop → Prop) :
      (∀ z∈starList r p (t+k.val) s, Q (bitEvent adj n z x)) ↔
      ∀ i∈starSrc r p s, Q (adj (b k) (extendSample a i)) := by
    simp only [starList, List.forall_mem_map]
    apply forall_congr'; intro i; apply forall_congr'; intro h
    exact congrArg Q (propext (starBit adj hs _ _ _ a b k i (List.mem_range.mp (List.mem_filter.mp h).1))) |> Iff.of_eq
  have rr (zs : List Nat) (Q : Prop→Prop) (hz : ∀ z∈zs,z<nbits t) :
      (∀ z∈zs,Q (bitEvent adj n z x)) ↔ ∀ z∈zs,Q (bitEvent adj t z a) := by
    apply forall_congr'; intro z; apply forall_congr'; intro h
    exact Iff.of_eq (congrArg Q (propext (rootB z (hz z h))))
  have e0 (s) (Q) := ex u s 0 Q
  have e1 (s) (Q) := ex v s 1 Q
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_one] at e0 e1
  unfold obsP probeHolds starEvent
  rw [req_pos adj r a,req_pos adj (profPat r u v) (graft r.colors [u.col,v.col] a b),hp,hn]
  change ((labEvent color (r.colors++[u.col,v.col]) σ x) ∧ _) ↔ _
  rw [lab_graft, pair_color]
  simp only [List.mem_append, or_imp, forall_and]
  have preq := rr (posBits r) id (fun z hz => List.mem_range.mp (List.mem_filter.mp hz).1)
  have pneg := rr (forbBits r (colorMask r.colors)) Not (fun z hz => forb_small _ _ _ _ hz)
  dsimp only [id] at preq
  have e0p:=e0 true id; have e1p:=e1 true id
  dsimp only [id] at e0p e1p
  have e0n:=e0 false Not; have e1n:=e1 false Not
  change _ ∧ (((∀ z ∈ posBits r, bitEvent adj n z x) ∧ (∀ z∈starList r u t true,bitEvent adj n z x)) ∧
        (∀ z∈starList r v (t+1) true,bitEvent adj n z x)) ∧
    (((∀ z ∈ forbBits r (colorMask r.colors), ¬ bitEvent adj n z x) ∧
        (∀ z∈starList r u t false,¬bitEvent adj n z x)) ∧
        (∀ z∈starList r v (t+1) false,¬bitEvent adj n z x)) ↔ _
  rw [preq,pneg,e0p,e0n,e1p,e1n]
  tauto

end Sparse128Quarter

namespace Sparse128Quarter

def feasibleCell (r : Pattern) (c : Fin 3) (b : Fin r.colors.length → Bool) : Prop :=
  (∀ i, b i = true → r.colors.get i ≠ c) ∧
  ∀ i j, i ≠ j → r.mask.testBit (bitIndex i.val j.val) = true →
    b i = true → b j = true → False
instance (r) (c) (b) : Decidable (feasibleCell r c b) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (∀ _i _j : Fin r.colors.length, _)))

def hits (r : Pattern) (c : Fin 3) (b : Fin r.colors.length → Bool) (u : Probe) : Bool :=
  u.col == c && decide (∀ i : Fin r.colors.length, u.bits.testBit i.val = b i)

def fullTable (r : Pattern) (tab : List Probe) : Prop :=
  ∀ c : Fin 3, ∀ b : Fin r.colors.length → Bool, feasibleCell r c b → (tab.filter (hits r c b)).length = 1

instance (r) (tab) : Decidable (fullTable r tab) :=
  inferInstanceAs (Decidable (∀ c : Fin 3, ∀ b : Fin r.colors.length → Bool,
    feasibleCell r c b → (tab.filter (hits r c b)).length = 1))

variable {V : Type} [Inhabited V]
noncomputable def probes (adj : V → V → Prop) (r : Pattern) (a : Fin r.colors.length → V) (x : V)
    : Fin r.colors.length → Bool := by classical exact fun i => decide (adj x (a i))

omit [Inhabited V] in
theorem probes_true (adj : V → V → Prop) (r : Pattern) (a : Fin r.colors.length → V) (x : V)
    (i : Fin r.colors.length) : probes adj r a x i = true ↔ adj x (a i) := by
  classical simp [probes]

omit [Inhabited V] in
theorem cell_ok (color : V → Fin 3) (adj : V → V → Prop)
    (hproper : ∀ a b, adj a b → color a ≠ color b)
    (hfree : ∀ a b c, adj a b → adj a c → adj b c → False)
    (r : Pattern) (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hr : obsP color adj r (colorMask r.colors) σ a) (x : V) :
    feasibleCell r (σ.symm (color x)) (probes adj r a x) := by
  constructor
  · intro i hi h
    have hh := hr.1 i
    rw [h,σ.apply_symm_apply] at hh
    exact hproper x (a i) ((probes_true ..).1 hi) hh.symm
  · intro i j hn hb hi hj
    exact hfree x (a i) (a j) ((probes_true ..).1 hi) ((probes_true ..).1 hj) (hr.2.1 i j hn hb)

theorem hold_iff_hit (color : V → Fin 3) (adj : V → V → Prop)
    (hproper : ∀ a b,adj a b→color a ≠ color b) (r : Pattern) (u : Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hc : labEvent color r.colors σ a) (x : V) :
    probeHolds color adj r u σ a x ↔ hits r (σ.symm (color x)) (probes adj r a x) u = true := by
  simp only [hits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have col : color x = σ u.col ↔ u.col=σ.symm (color x) := by
    constructor
    · intro h; rw [h,σ.symm_apply_apply]
    · intro h; rw [h,σ.apply_symm_apply]
  constructor
  · rintro ⟨hl,ha,hn⟩
    refine ⟨col.1 hl,fun i => ?_⟩
    by_cases h : u.bits.testBit i.val = true
    · have hmem : i.val∈starSrc r u true := by simp [starSrc,i.isLt,h]
      have hA := ha _ hmem
      have hh := (probes_true adj r a x i).2 (by simpa [extendSample,i.isLt] using hA)
      rw [h,hh]
    · have he : u.bits.testBit i.val=false := Bool.eq_false_iff.mpr h
      have hN : ¬ adj x (a i) := by
        by_cases hcol : r.colors.get i = u.col
        · intro hx; have hh:=hc i; rw [hcol,← hl] at hh; exact hproper x _ hx hh.symm
        · have hcol2 : r.colors[i.val] ≠ u.col := hcol
          have hmem : i.val ∈ starSrc r u false := by simp [starSrc,i.isLt,hcol2,he]
          simpa [extendSample,i.isLt] using hn _ hmem
      have hp : probes adj r a x i=false := Bool.eq_false_iff.mpr fun hh => hN ((probes_true ..).1 hh)
      rw [he,hp]
  · rintro ⟨hcol,hb⟩; refine ⟨col.2 hcol,?_,?_⟩
    · intro i hi
      have hi' := List.mem_filter.mp hi
      let k : Fin r.colors.length := ⟨i,List.mem_range.mp hi'.1⟩
      have hit : u.bits.testBit k.val = true := by simpa [k,starSrc] using hi'.2
      have hA := (probes_true adj r a x k).1 ((hb k).symm.trans hit)
      simpa [extendSample,k,k.isLt] using hA
    · intro i hi
      have hi' := List.mem_filter.mp hi
      let k : Fin r.colors.length := ⟨i,List.mem_range.mp hi'.1⟩
      have miss : u.bits.testBit k.val = false := by
        have htest := hi'.2; simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.not_eq_true'] at htest
        exact htest.2
      intro hx
      have hA : adj x (a k) := by simpa [extendSample,k,k.isLt] using hx
      have hp := (probes_true adj r a x k).2 hA
      rw [← hb k,miss] at hp; contradiction

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample
variable {V : Type} [Inhabited V] [Fintype V]

abbrev ProFun (V : Type) (r : Pattern) := Equiv.Perm (Fin 3) → (Fin r.colors.length → V) → (Fin 2 → V) → ℚ

omit [Inhabited V] in
noncomputable def profL (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) :
    ProFun V r →ₗ[ℚ] ℚ where
  toFun F := named w (fun σ a => (χ (obsP color adj r (colorMask r.colors) σ a) * 9) * E w (F σ a))
  map_add' F G := by
    change named w _ = named w _ + named w _
    rw [←named_add]; congr 1; funext σ a
    change _ * E w (fun x => F σ a x + G σ a x) = _
    rw [E_add,mul_add]
  map_smul' c F := by
    change named w _ = c * named w _
    rw [mul_comm c, ←named_const]; congr 1; funext σ a
    change _ * E w (fun x => c * F σ a x) = _
    simp_rw [mul_comm c (F σ a _)]
    rw [E_mul_const]; ring

noncomputable def pHits (color : V → Fin 3) (adj : V → V → Prop)
    (r : Pattern) (u v : Probe) (e : Bool) : ProFun V r :=
  fun σ a x => χ (probeHolds color adj r u σ a (x 0) ∧ probeHolds color adj r v σ a (x 1) ∧
                   (e=true → adj (x 0) (x 1)))

def pGraph (r : Pattern) (u v : Probe) (e : Bool) : Pattern :=
  let p:=profPat r u v
  {p with mask:=if e then p.mask ||| edgeBit (r.colors.length+1) r.colors.length else p.mask}

theorem profileMoment (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop) (hs : ∀ a b,adj a b→adj b a)
    (r : Pattern) (u v : Probe) (e : Bool) (ok : profShape r u v=true) :
    I (X w color adj) (pGraph r u v e) (profMask r u v) =
        profL w color adj r (pHits color adj r u v e) := by
  let T:= fun σ (a : Fin r.colors.length → V) (x : Fin [u.col,v.col].length → V) =>
    probeHolds color adj r u σ a (x 0) ∧ probeHolds color adj r v σ a (x 1) ∧
      (e=true → adj (x 0) (x 1))
  have hz : (profMask r u v).testBit (bitIndex (r.colors.length+1) r.colors.length) = false := by
    have hh := (Bool.and_eq_true_iff.mp ok).2
    simpa using hh
  have hh (σ) a b : obsP color adj (pGraph r u v e) (profMask r u v) σ
      (graft r.colors [u.col,v.col] a b) ↔ obsP color adj r (colorMask r.colors) σ a ∧ T σ a b := by
    dsimp only [T]
    cases e with
    | false => simpa [pGraph] using (prof_obs color adj hs r u v ok σ a b)
    | true =>
      let i:=newIndex r.colors [u.col,v.col] 1; let j:=newIndex r.colors [u.col,v.col] 0
      have ei : i.val=r.colors.length+1 := rfl
      have ej : j.val=r.colors.length := by simp [j,newIndex]
      have hne : i ≠ j := by intro h; have h':=congrArg Fin.val h; rw [ei,ej] at h'; omega
      have hb := obsP_more_edge color adj hs (profPat r u v) (profMask r u v) i j hne (by simpa only [ei,ej] using hz) σ
        (graft r.colors [u.col,v.col] a b)
      change obsP color adj {profPat r u v with mask := (profPat r u v).mask ||| edgeBit i.val j.val}
        (profMask r u v) σ (graft r.colors [u.col,v.col] a b) ↔ _
      refine hb.trans ?_
      rw [prof_obs color adj hs r u v ok σ a b]
      change (_ ∧ adj (graft r.colors [u.col,v.col] a b (newIndex r.colors [u.col,v.col] 1))
                         (graft r.colors [u.col,v.col] a b (newIndex r.colors [u.col,v.col] 0))) ↔ _
      rw [graft_new,graft_new]
      have h1:=hs (b 0) (b 1); have h2:=hs (b 1) (b 0)
      tauto
  have he := conditional_glue w color adj r [u.col,v.col] (colorMask r.colors) (pGraph r u v e).mask
    (profMask r u v) T hh
  have eqn : pGraph r u v e = ⟨r.colors++[u.col,v.col],(pGraph r u v e).mask⟩ := by cases e <;> rfl
  rw [eqn,he]; change named w _ = named w _
  congr 1; funext σ a
  change _ * (3^(2:Nat) * E w _) = (_*9) * E w _
  change _*(9 * E w (pHits color adj r u v e σ a)) = (_ * 9) * E w (pHits color adj r u v e σ a)
  ring

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample SparseHalfGraph
variable {V : Type} [Inhabited V] [Fintype V]

def pConst (R x y : ℚ) : ℚ := -4*(4/25)*x*y + ((1/4)-(4/25))/R*(2*x-1-R)*(2*y-1-R)
def pVal (R x y e : ℚ) : ℚ := 4*x*y*(e-4/25) + ((1/4)-(4/25))/R*(2*x-1-R)*(2*y-1-R)

def profPair (r : Pattern) (u v : Probe) (R : ℚ) : List Term :=
  let p:=profPat r u v; let mask:=profMask r u v
  [atom (pConst R u.val v.val) p mask] ++
    (if u.col = v.col then [] else [atom (4*u.val*v.val) (pGraph r u v true) mask])

theorem profile_flat (r : Pattern) (tab : List Probe) (R : ℚ) :
  profileTerms r tab R = tab.flatMap fun u => tab.flatMap fun v => profPair r u v R := rfl

noncomputable def pfVal (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (u v : Probe)
    (R : ℚ) : ProFun V r := by
  classical
  exact fun σ a x =>
    if probeHolds color adj r u σ a (x 0) then
      if probeHolds color adj r v σ a (x 1) then pVal R u.val v.val (χ (adj (x 0) (x 1))) else 0
    else 0

theorem profile_pair_eval (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b,adj a b→adj b a) (hc : ∀ a b,adj a b→color a ≠ color b)
    (r : Pattern) (u v : Probe) (R : ℚ) (ok : profShape r u v=true) :
    termsEval (X w color adj) (profPair r u v R) = profL w color adj r (pfVal color adj r u v R) := by
  classical
  let L:=profL w color adj r
  let f:=pHits color adj r u v false
  let g:=pHits color adj r u v true
  let c:=pConst R u.val v.val; let t:=4*u.val*v.val
  have he := profileMoment w color adj hs r u v false ok
  have hh : I (X w color adj) (profPat r u v) (profMask r u v) = L f := he
  have ht := profileMoment w color adj hs r u v true ok
  by_cases eq : u.col = v.col
  · simp only [profPair,if_pos eq,List.append_nil,eval_cons,eval_nil,add_zero,atom,hh]
    change c • L f = L _
    rw [←L.map_smul]; apply congrArg L
    funext σ a x
    by_cases hu : probeHolds color adj r u σ a (x 0) <;> by_cases hv : probeHolds color adj r v σ a (x 1)
    · have hnot : ¬ adj (x 0) (x 1) := fun h => hc _ _ h (by rw [hu.1,hv.1,eq])
      change c * χ (_ ∧ _ ∧ _) = _
      simp [pfVal,hu,hv,hnot,χ,c,pConst,pVal]; ring
    all_goals
      change c * χ (_ ∧ _ ∧ _) = _
      simp [pfVal,hu,hv,χ]
  · simp only [profPair,if_neg eq,List.singleton_append,eval_cons,eval_nil,add_zero,atom,hh,ht]
    change c • L f + t • L g = L _
    rw [← L.map_smul,← L.map_smul,←L.map_add]; apply congrArg L
    funext σ a x
    change c * χ (_ ∧ _ ∧ _) + t * χ (_ ∧ _ ∧ _) = _
    by_cases hu : probeHolds color adj r u σ a (x 0) <;> by_cases hv : probeHolds color adj r v σ a (x 1) <;>
      by_cases he : adj (x 0) (x 1) <;> simp [pfVal,hu,hv,he,χ,c,t,pConst,pVal] <;> ring

theorem eval_linflat {M A : Type} [AddCommMonoid M] [Module ℚ M] (L : M →ₗ[ℚ] ℚ)
    (Y : Pattern → ℚ) (xs : List A) (ts : A → List Term) (F : A → M)
    (h : ∀ a ∈ xs, termsEval Y (ts a) = L (F a)) :
    termsEval Y (xs.flatMap ts) = L ((xs.map F).sum) := by
  induction xs with
  | nil => simp
  | cons a t ih => rw [List.flatMap_cons, eval_append,h a (by simp),ih (fun x hx=>h x (by simp [hx]))]
                   simp

theorem profile_collect (w : V → ℚ) (color : V → Fin 3) (adj : V → V → Prop)
    (hs : ∀ a b,adj a b→adj b a) (hc : ∀ a b,adj a b→color a ≠ color b)
    (r : Pattern) (tab : List Probe) (R : ℚ) (ok : ∀ u ∈ tab,∀ v∈tab,profShape r u v=true) :
    termsEval (X w color adj) (terms (.profile r tab R)) =
       profL w color adj r ((tab.map fun u => (tab.map fun v => pfVal color adj r u v R).sum).sum) := by
  change termsEval _ (profileTerms _ _ _) = _
  rw [profile_flat]
  apply eval_linflat; intro u hu
  apply eval_linflat; intro v hv
  exact profile_pair_eval w color adj hs hc r u v R (ok u hu v hv)

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample SparseHalfGraph
variable {V : Type} [Inhabited V] [Fintype V]

noncomputable def hitList (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (tab : List Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (x : V) :=
   tab.filter (hits r (σ.symm (color x)) (probes adj r a x))

noncomputable def selector (color : V → Fin 3) (adj : V → V → Prop) (r : Pattern) (tab : List Probe)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (x : V) :=
   ((hitList color adj r tab σ a x).head?.getD default).val

theorem scalarFilter {A : Type} (xs : List A) (C : A → Bool) (f : A → ℚ) :
   (xs.map (fun x=>if C x then f x else 0)).sum = ((xs.filter C).map f).sum := by
   induction xs with
   | nil => simp
   | cons x xs ih => cases h:C x <;> simp [h,ih]

omit [Inhabited V] [Fintype V] in
theorem pointList {A : Type} (r : Pattern) (xs : List A) (f : A → ProFun V r)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V) (x : Fin 2 → V) :
    (xs.map f).sum σ a x = (xs.map fun p=>f p σ a x).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change f p σ a x + (xs.map f).sum σ a x = _
    rw [ih]; rfl

omit [Fintype V] [Inhabited V] in
theorem chooseProfile (color : V → Fin 3) (adj : V → V → Prop)
    (hc : ∀ a b,adj a b→color a ≠ color b) (hfree : ∀ x y z,adj x y→adj x z→adj y z→False)
    (r : Pattern) (tab : List Probe) (ht : fullTable r tab)
    (hv : ∀ u∈tab,0≤ u.val ∧ u.val≤ 1)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hr : obsP color adj r (colorMask r.colors) σ a) (x : V) :
    ∃ k, hitList color adj r tab σ a x=[k] ∧ selector color adj r tab σ a x=k.val ∧ 0≤ k.val ∧ k.val≤ 1 := by
  let l:=hitList color adj r tab σ a x
  have hh : l.length=1 := ht _ _ (cell_ok color adj hc hfree r σ a hr x)
  obtain ⟨k,hk⟩:=List.length_eq_one_iff.mp hh
  have hm : k∈tab := List.mem_of_mem_filter (show k ∈ hitList color adj r tab σ a x by change k∈l; simp [hk])
  refine ⟨k,hk,?_,hv _ hm⟩
  change (l.head?.getD default).val=k.val
  rw [hk]; rfl

omit [Fintype V] in
theorem collapse_profile (color : V → Fin 3) (adj : V → V → Prop)
    (hc : ∀ a b,adj a b→color a ≠ color b) (hfree : ∀ x y z,adj x y→adj x z→adj y z→False)
    (r : Pattern) (tab : List Probe) (R : ℚ) (ht : fullTable r tab)
    (hv : ∀ u∈tab,0≤ u.val ∧ u.val≤ 1)
    (σ : Equiv.Perm (Fin 3)) (a : Fin r.colors.length → V)
    (hr : obsP color adj r (colorMask r.colors) σ a) (x : Fin 2 → V) :
    ((tab.map fun u => (tab.map fun v => pfVal color adj r u v R).sum).sum) σ a x =
      pVal R (selector color adj r tab σ a (x 0)) (selector color adj r tab σ a (x 1)) (χ (adj (x 0) (x 1))) := by
  classical
  obtain ⟨p,hp,sp,_⟩ := chooseProfile color adj hc hfree r tab ht hv σ a hr (x 0)
  obtain ⟨q,hq,sq,_⟩ := chooseProfile color adj hc hfree r tab ht hv σ a hr (x 1)
  let hit := fun (y : V) u => hits r (σ.symm (color y)) (probes adj r a y) u
  let F:=fun u v : Probe => pVal R u.val v.val (χ (adj (x 0) (x 1)))
  have hp0 : tab.filter (hit (x 0))=[p] := hp
  have hq1 : tab.filter (hit (x 1))=[q] := hq
  have hvv (u v : Probe) : pfVal color adj r u v R σ a x =
      if hit (x 0) u then (if hit (x 1) v then F u v else 0) else 0 := by
    simp only [pfVal,hold_iff_hit color adj hc r _ σ a hr.1 _,hit,F]
  have hi (u) : (tab.map fun v => pfVal color adj r u v R σ a x).sum =
      if hit (x 0) u then F u q else 0 := by
    simp_rw [hvv]
    cases hit (x 0) u with
    | true => simp only [if_true,eq_self]; rw [scalarFilter,hq1]; simp
    | false => simp
  rw [pointList]; simp_rw [pointList,hi]; rw [scalarFilter,hp0,sp,sq]
  simp [F]

theorem profile_valid (w : V → ℚ) (hw : ∀ v,0≤ w v) (hw1 : ∑ v,w v=1)
    (color : V → Fin 3) (G : SimpleGraph V)
    (hc : ∀ a b,G.Adj a b→color a ≠ color b) (hfree : ∀ x y z,G.Adj x y→G.Adj x z→G.Adj y z→False)
    (heavy : ∀ f : V → ℚ, (∀ v,0≤ f v ∧ f v≤ 1) → 1≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hd : density w G.Adj ≤ 1/4) (r : Pattern) (tab : List Probe) (R : ℚ) (hR : 0<R)
    (ht : fullTable r tab) (hv : ∀ u∈tab,0≤ u.val ∧ u.val≤ 1)
    (ok : ∀ u∈tab,∀ v∈tab,profShape r u v=true) :
    0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab R)) := by
  classical
  rw [profile_collect w color G.Adj (fun _ _ h=>h.symm) hc r tab R ok]
  change 0 ≤ named w _
  apply named_nonneg w hw
  intro σ a
  by_cases h : obsP color G.Adj r (colorMask r.colors) σ a
  · have hb (x) : 0≤ selector color G.Adj r tab σ a x ∧ selector color G.Adj r tab σ a x≤ 1 := by
      obtain ⟨_,_,eq,lo,hi⟩:=chooseProfile color G.Adj hc hfree r tab ht hv σ a h x
      rw [eq]; exact ⟨lo,hi⟩
    apply mul_nonneg (mul_nonneg (χ_nonneg _) (by norm_num))
    have hh := profile_graph_test w hw1 G heavy hd (selector color G.Adj r tab σ a) hb R hR
    convert hh using 1
    congr 1; apply congrArg (E w); funext x
    exact collapse_profile color G.Adj hc hfree r tab R ht hv σ a h x
  · simp [χ,h]

end Sparse128Quarter

namespace Sparse128Quarter
open SparseHalfSample SparseHalfGraph

def guardedProf : Row → Bool
  | .profile r tab R =>
    decide (0<R) && decide (fullTable r tab) &&
    tab.all (fun u=>decide (0≤ u.val ∧ u.val≤ 1)) &&
    tab.all (fun u=>tab.all (fun v=>profShape r u v))
  | _ => true

theorem profile_of_guard {V : Type} [Inhabited V] [Fintype V] (w : V → ℚ) (hw : ∀ v,0≤ w v) (hw1 : ∑ v,w v=1)
    (color : V → Fin 3) (G : SimpleGraph V)
    (hc : ∀ a b,G.Adj a b→color a ≠ color b) (hfree : ∀ x y z,G.Adj x y→G.Adj x z→G.Adj y z→False)
    (heavy : ∀ f : V → ℚ, (∀ v,0≤ f v ∧ f v≤ 1) → 1≤ 2*L w f → 1/25 < Q (K w G.Adj) f f)
    (hd : density w G.Adj ≤ 1/4) (r : Pattern) (tab : List Probe) (R : ℚ)
    (h : guardedProf (.profile r tab R)=true) :
    0 ≤ termsEval (X w color G.Adj) (terms (.profile r tab R)) := by
  simp only [guardedProf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact profile_valid w hw hw1 color G hc hfree heavy hd r tab R h.1.1.1 h.1.1.2 h.1.2 h.2
end Sparse128Quarter

namespace Sparse128Quarter

set_option maxRecDepth 10000 in
theorem mem_cert_guard (pred : Row → Bool)
    (guard : ∀ i : ℕ, i<408 → pred (Data.cert[i]!).2 = true)
    (z : ℤ) (r : Row) (h : (z,r) ∈ Data.cert.toList) : pred r = true := by
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
  have hc : Data.cert.size = 408 := rfl
  have hh := guard i (hc ▸ hi)
  simp only [getElem!_pos Data.cert i hi,he] at hh
  exact hh

theorem h2_from_numeric (numeric : NumericSound Data.cert.toList)
    (Gs : ∀ i : ℕ, i<408 → guardedSq (Data.cert[i]!).2 = true)
    (Gp : ∀ i : ℕ, i<408 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H2 := by
  apply finish_H2 Data.cert.toList numeric
  intro V _ _ w color G ctx
  apply all_rows w color G ctx
  · intro z r tab rad hmem
    exact profile_of_guard w ctx.nonneg ctx.massOne color G ctx.proper ctx.triangle ctx.heavy ctx.densityRange.2
      r tab rad (mem_cert_guard guardedProf Gp z _ hmem)
  · intro z r f u hmem
    exact square_of_guard w ctx.nonneg color G.Adj (fun _ _ => G.adj_symm) ctx.unionBound
      r f u (mem_cert_guard guardedSq Gs z _ hmem)

end Sparse128Quarter

namespace Sparse128Quarter

def noLow (t m : Nat) : Prop := ∀ j : Fin (nbits t), m.testBit j = false
instance (t m : Nat) : Decidable (noLow t m) :=
  inferInstanceAs (Decidable (∀ j : Fin (nbits t), m.testBit j = false))

theorem ePair_mem (n i j : Nat) : (i,j) ∈ edgePairs n ↔ i < n ∧ j < i := by
  simp [edgePairs]

theorem orEdges_bit (es : List (Nat×Nat)) (B : Nat×Nat → Nat) (z init : Nat) :
    ((es.foldl (fun w e=> w ||| 2^(B e)) init).testBit z = true) ↔
      init.testBit z=true ∨ ∃ e∈es, B e=z := by
  induction es generalizing init with
  | nil => simp
  | cons p es ih =>
    rw [List.foldl_cons,ih]
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons,
      exists_eq_or_imp]
    tauto

theorem right_pos_inv (t k i : Nat) : rightOK t k (rightPos t k i) ∧ unRight t k (rightPos t k i)=i := by
  by_cases h : i < t
  · simp [rightOK,rightPos,unRight,h]
  · have h1 : ¬ i+k < t := by omega
    simp [rightOK,rightPos,unRight,h,h1]; omega

theorem right_inv_pos (t k i : Nat) (h : rightOK t k i) : rightPos t k (unRight t k i)=i := by
  rcases h with h | h
  · simp [rightPos,unRight,h]
  · have h1 : ¬ i < t := by omega
    have h2 : ¬ i-k < t := by omega
    simp [rightPos,unRight,h1,h2]; omega

theorem rightPos_lt {t k i j : ℕ} (h : i < j) : rightPos t k i < rightPos t k j := by
  unfold rightPos; split <;> split <;> omega

theorem codeLit (r p q : Pattern) (hlo : noLow r.colors.length q.mask) (z : Nat) :
    (jointCode r p q).testBit z = true ↔ r.mask.testBit z=true ∨ p.mask.testBit z=true ∨
    ∃ i j : Nat, i < r.colors.length+q.colors.length ∧ j < i ∧ q.mask.testBit (bitIndex i j) = true ∧
        bitIndex (rightPos r.colors.length p.colors.length i) (rightPos r.colors.length p.colors.length j) = z := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  let es:= (edgePairs (t+l)).filter fun e=>q.mask.testBit (bitIndex e.1 e.2)
  let B:=fun e : Nat×Nat => bitIndex (e.1+k) (rightPos t k e.2)
  change ((es.foldl (fun w e=>w ||| 2^(B e)) (r.mask ||| p.mask)).testBit z=true) ↔ _
  rw [orEdges_bit,Nat.testBit_or,Bool.or_eq_true]
  have hb (i j : Nat) (hi:i < t+l) (hj:j < i) (h:q.mask.testBit (bitIndex i j)=true) :
      rightPos t k i=i+k := by
    have hn : ¬i < t := by
      intro h1; have h2 := hlo ⟨_,bitIndex_less h1 (hj.trans h1) hj.ne'⟩
      change q.mask.testBit (bitIndex i j)=false at h2
      rw [h] at h2; contradiction
    simp [rightPos,hn]
  constructor
  · rintro (ha|⟨⟨i,j⟩,hmem,hbidx⟩)
    · tauto
    · obtain ⟨hp0,he⟩ := List.mem_filter.mp hmem
      obtain ⟨hi,hj⟩ := (ePair_mem ..).mp hp0
      refine Or.inr (Or.inr ⟨i,j,hi,hj,he,?_⟩)
      change bitIndex (rightPos t k i) (rightPos t k j) = z
      rw [hb i j hi hj he]; exact hbidx
  · rintro (ha | hp0 | ⟨i,j,hi,hj,he,hbidx⟩)
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr hp0)
    · refine Or.inr ⟨⟨i,j⟩, List.mem_filter.mpr ⟨(ePair_mem ..).mpr ⟨hi,hj⟩,he⟩,?_⟩
      change bitIndex (i+k) (rightPos t k j)=z
      rw [←hb i j hi hj he]; exact hbidx

theorem small_test {t m i j : Nat} (hs : m < 2^nbits t) (h : m.testBit (bitIndex i j)=true) :
    i < t ∧ j < t := by
  have hh (z) (hz:nbits t ≤ z) : m.testBit z = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hz))
  constructor
  · by_contra! h'; rw [hh _ (bitIndex_ge_left h')] at h; contradiction
  · by_contra! h'; rw [hh _ (bitIndex_ge_right h')] at h; contradiction

theorem codeEdges (r p q : Pattern)
    (hs : r.mask <2^nbits r.colors.length) (hp : p.mask <2^nbits (r.colors.length+p.colors.length))
    (hlo : noLow r.colors.length q.mask) :
    joinEdges r.colors.length p.colors.length q.colors.length r.mask p.mask q.mask (jointCode r p q) := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  intro i j
  let a:=i.val; let b:=j.val
  change reqN (t+k+l) _ a b ↔ reqN t _ a b ∨ reqN (t+k) _ a b ∨
    (rightOK t k a ∧ rightOK t k b ∧ reqN (t+l) _ (unRight t k a) (unRight t k b))
  have hi : a < t+k+l := i.isLt; have hj : b < t+k+l := j.isLt
  constructor
  · rintro ⟨_,_,hne,hb⟩
    rcases (codeLit r p q hlo _).mp hb with ha | hb | ⟨u,v,hu,hv,hed,eq⟩
    · have h:=small_test hs ha; exact Or.inl ⟨h.1,h.2,hne,ha⟩
    · have h:=small_test hp hb; exact Or.inr (Or.inl ⟨h.1,h.2,hne,hb⟩)
    · have huv : rightPos t k u ≠ rightPos t k v := (rightPos_lt (t:=t) (k:=k) hv).ne'
      have hpc:=bitIndex_pair huv hne eq
      have hu0:=right_pos_inv t k u; have hv0:=right_pos_inv t k v
      refine Or.inr (Or.inr ?_)
      rcases hpc with ⟨e0,e1⟩|⟨e0,e1⟩
      · rw [←e0,←e1,hu0.2,hv0.2]
        exact ⟨hu0.1,hv0.1,hu,hv.trans hu,hv.ne',hed⟩
      · rw [←e0,←e1,hu0.2,hv0.2]
        exact ⟨hv0.1,hu0.1,hv.trans hu,hu,hv.ne,by simpa only [bitIndex_symm v u] using hed⟩
  · rintro (⟨_,_,hn,hb⟩|⟨_,_,hn,hb⟩|⟨ha,hb,hu,hv,hn,hed⟩)
    · exact ⟨hi,hj,hn,(codeLit r p q hlo _).mpr (Or.inl hb)⟩
    · exact ⟨hi,hj,hn,(codeLit r p q hlo _).mpr (Or.inr (Or.inl hb))⟩
    · refine ⟨hi,hj,fun he=>hn (congrArg (unRight t k) he), (codeLit r p q hlo _).mpr (Or.inr (Or.inr ?_))⟩
      have ra:=right_inv_pos t k a ha; have rb:=right_inv_pos t k b hb
      rcases Nat.lt_or_gt_of_ne hn with h | h
      · exact ⟨unRight t k b,unRight t k a,hv,h,by simpa only [bitIndex_symm (unRight t k b) (unRight t k a)] using hed,by rw [ra,rb,bitIndex_symm]⟩
      · exact ⟨unRight t k a,unRight t k b,hu,h,hed,by rw [ra,rb]⟩

end Sparse128Quarter

namespace Sparse128Quarter

end Sparse128Quarter

namespace Sparse128Quarter

theorem upperBit {m z K : Nat} (h : m<2^K) (hb : m.testBit z=true) : z<K := by
  by_contra! h'; have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h'))
  rw [hb] at hf; contradiction

theorem weakSquare (r p q : Pattern) (m : Nat) (hr : r.mask < 2 ^ nbits r.colors.length)
    (hm : m < 2 ^ nbits r.colors.length) (hpl : noLow r.colors.length p.mask)
    (hql : noLow r.colors.length q.mask) (hph : p.mask <2^nbits (r.colors.length+p.colors.length)) :
    goodJoint r p q m = true ∧ (jointFlag r p q).mask < 2^nbits (jointFlag r p q).colors.length ∧
        m < 2^nbits (jointFlag r p q).colors.length := by
  let t:=r.colors.length; let k:=p.colors.length; let l:=q.colors.length
  have hn : (jointFlag r p q).colors.length=t+k+l := by simp [jointFlag,append,t,k,l,Nat.add_assoc]
  have htk : nbits t ≤ nbits (t+k+l) := nbits_mono (by omega)
  have heq (z : Nat) (hz : z < nbits t) : (jointCode r p q).testBit z = r.mask.testBit z := by
    apply Bool.eq_iff_iff.mpr
    rw [codeLit r p q hql z]
    constructor
    · rintro (ha|hb|⟨i,j,hi,hj,hed,eq⟩)
      · exact ha
      · have hh:=hpl ⟨z,hz⟩; change p.mask.testBit z=false at hh; rw [hb] at hh; contradiction
      · have hnot : ¬ i<t := by
          intro h; have hh:=hql ⟨_,bitIndex_less h (hj.trans h) hj.ne'⟩
          change q.mask.testBit (bitIndex i j) = false at hh; rw [hed] at hh; contradiction
        have hge : t ≤ rightPos t k i := by simp [rightPos,hnot]; omega
        have ht := bitIndex_ge_left (j:=rightPos t k j) hge
        change bitIndex (rightPos t k i) (rightPos t k j) = z at eq
        omega
    · exact Or.inl
  have hf : forbBits (jointFlag r p q) m = forbBits r m := by
    change forbBits ⟨r.colors++(p.colors++q.colors),jointCode r p q⟩ m=_
    rw [forb_extend r.colors _ _ m hm]
    unfold forbBits
    apply List.filter_congr; intro z hz
    rw [heq z (List.mem_range.mp hz)]
  refine ⟨?_,?_,?_⟩
  · simp only [goodJoint,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨codeEdges r p q hr hph hql,hf⟩
  · rw [hn]; change jointCode r p q < 2^nbits (t+k+l)
    by_cases h0 : jointCode r p q=0
    · rw [h0]; positivity
    apply (Nat.log2_lt h0).mp
    let z:=(jointCode r p q).log2
    have hh := Nat.testBit_log2 h0
    rcases (codeLit r p q hql z).mp hh with ha|hb|⟨i,j,hi,hj,_,eq⟩
    · exact (upperBit hr ha).trans_le htk
    · exact (upperBit hph hb).trans_le (nbits_mono (by dsimp only [t,k]; omega))
    · have hbig (y : Nat) (hy : y<t+l) : rightPos t k y<t+k+l := by unfold rightPos; split <;> omega
      change z<nbits (t+k+l)
      rw [← eq]
      exact bitIndex_less (hbig i hi) (hbig j (hj.trans hi)) (rightPos_lt (t:=t) (k:=k) hj).ne'
  · rw [hn]; exact hm.trans_le (Nat.pow_le_pow_right (by decide) htk)

def linearSq : Row → Bool
  | .square r f o =>
    let t:=r.colors.length
    ((match o with | none => true | some (i,j) => decide (i<t ∧ j<t)) && mixedFactor r o) &&
    decide (r.mask <2^nbits t ∧ colorMask r.colors <2^nbits t) &&
    f.all (fun p=>decide (noLow t p.1.mask ∧ p.1.mask <2^nbits (t+p.1.colors.length)))
  | _ => true

theorem linearSq_sound (r : Row) (h : linearSq r=true) : guardedSq r=true := by
  cases r <;> try rfl
  case square r f o =>
    simp only [linearSq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨hf,hy⟩,hr,hm⟩,hp⟩:=h
    apply Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hf,hy⟩,List.all_eq_true.mpr ?_⟩
    intro p hp0; apply List.all_eq_true.mpr; intro q hq0
    have hh:=weakSquare r p.1 q.1 _ hr hm (hp _ hp0).1 (hp _ hq0).1 (hp _ hp0).2
    exact Bool.and_eq_true_iff.mpr ⟨hh.1, decide_eq_true hh.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def completeSq : (Data.cert.all fun j => linearSq j.2) = true := by decide +kernel

theorem squareGuardAt (i : ℕ) (h : i < Data.cert.size) : guardedSq (Data.cert[i]).2=true := by
  apply linearSq_sound
  exact Array.all_eq_true.mp completeSq i h

end Sparse128Quarter

namespace Sparse128Quarter

set_option maxRecDepth 10000 in
theorem h2_numeric_profile (numeric : NumericSound Data.cert.toList)
    (Gp : ∀ i : ℕ, i < 408 → guardedProf (Data.cert[i]!).2 = true) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H2 := by
  apply h2_from_numeric numeric _ Gp
  intro i hi
  have hh : i < Data.cert.size := (show Data.cert.size = 408 by decide +kernel) ▸ hi
  simpa only [getElem!_pos Data.cert i hh] using squareGuardAt i hh

end Sparse128Quarter

namespace Sparse128Quarter
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof9 : guardedProf (Data.cert[9]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock0 : ((List.range 24).all fun j => guardedProf (Data.cert[0+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prof9
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock1 : ((List.range 24).all fun j => guardedProf (Data.cert[24+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock2 : ((List.range 24).all fun j => guardedProf (Data.cert[48+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock3 : ((List.range 24).all fun j => guardedProf (Data.cert[72+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock4 : ((List.range 24).all fun j => guardedProf (Data.cert[96+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock5 : ((List.range 24).all fun j => guardedProf (Data.cert[120+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock6 : ((List.range 24).all fun j => guardedProf (Data.cert[144+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock7 : ((List.range 24).all fun j => guardedProf (Data.cert[168+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock8 : ((List.range 24).all fun j => guardedProf (Data.cert[192+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock9 : ((List.range 24).all fun j => guardedProf (Data.cert[216+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof249 : guardedProf (Data.cert[249]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof250 : guardedProf (Data.cert[250]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof251 : guardedProf (Data.cert[251]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof252 : guardedProf (Data.cert[252]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof253 : guardedProf (Data.cert[253]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof254 : guardedProf (Data.cert[254]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof255 : guardedProf (Data.cert[255]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof256 : guardedProf (Data.cert[256]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof257 : guardedProf (Data.cert[257]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof258 : guardedProf (Data.cert[258]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof259 : guardedProf (Data.cert[259]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof260 : guardedProf (Data.cert[260]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof261 : guardedProf (Data.cert[261]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof262 : guardedProf (Data.cert[262]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof263 : guardedProf (Data.cert[263]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock10 : ((List.range 24).all fun j => guardedProf (Data.cert[240+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prof249
  · exact prof250
  · exact prof251
  · exact prof252
  · exact prof253
  · exact prof254
  · exact prof255
  · exact prof256
  · exact prof257
  · exact prof258
  · exact prof259
  · exact prof260
  · exact prof261
  · exact prof262
  · exact prof263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof264 : guardedProf (Data.cert[264]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof265 : guardedProf (Data.cert[265]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof266 : guardedProf (Data.cert[266]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof267 : guardedProf (Data.cert[267]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof268 : guardedProf (Data.cert[268]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof269 : guardedProf (Data.cert[269]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof270 : guardedProf (Data.cert[270]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof271 : guardedProf (Data.cert[271]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof272 : guardedProf (Data.cert[272]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof273 : guardedProf (Data.cert[273]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof274 : guardedProf (Data.cert[274]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof275 : guardedProf (Data.cert[275]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof276 : guardedProf (Data.cert[276]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof277 : guardedProf (Data.cert[277]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock11 : ((List.range 24).all fun j => guardedProf (Data.cert[264+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · exact prof264
  · exact prof265
  · exact prof266
  · exact prof267
  · exact prof268
  · exact prof269
  · exact prof270
  · exact prof271
  · exact prof272
  · exact prof273
  · exact prof274
  · exact prof275
  · exact prof276
  · exact prof277
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock12 : ((List.range 24).all fun j => guardedProf (Data.cert[288+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock13 : ((List.range 24).all fun j => guardedProf (Data.cert[312+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof336 : guardedProf (Data.cert[336]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof337 : guardedProf (Data.cert[337]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof338 : guardedProf (Data.cert[338]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof339 : guardedProf (Data.cert[339]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof340 : guardedProf (Data.cert[340]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof341 : guardedProf (Data.cert[341]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof342 : guardedProf (Data.cert[342]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock14 : ((List.range 24).all fun j => guardedProf (Data.cert[336+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · exact prof336
  · exact prof337
  · exact prof338
  · exact prof339
  · exact prof340
  · exact prof341
  · exact prof342
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof377 : guardedProf (Data.cert[377]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof378 : guardedProf (Data.cert[378]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof379 : guardedProf (Data.cert[379]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prof380 : guardedProf (Data.cert[380]!).2=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pblock15 : ((List.range 24).all fun j => guardedProf (Data.cert[360+j]!).2)=true := by 
  apply List.all_eq_true.mpr;intro j hj;have h := List.mem_range.mp hj
  interval_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact prof377
  · exact prof378
  · exact prof379
  · exact prof380
  · rfl
  · rfl
  · rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pblock16 : ((List.range 24).all fun j => guardedProf (Data.cert[384+j]!).2)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profData_valid (i : Nat) (hi:i<408) : guardedProf (Data.cert[i]!).2=true := by
  have h : ∀ k : Fin 17, ((List.range 24).all fun j => guardedProf (Data.cert[24*k.val+j]!).2)=true := by
    intro k;fin_cases k
    · exact pblock0
    · exact pblock1
    · exact pblock2
    · exact pblock3
    · exact pblock4
    · exact pblock5
    · exact pblock6
    · exact pblock7
    · exact pblock8
    · exact pblock9
    · exact pblock10
    · exact pblock11
    · exact pblock12
    · exact pblock13
    · exact pblock14
    · exact pblock15
    · exact pblock16
  let k : Fin 17 := ⟨i/24,by omega⟩
  have hh := List.all_eq_true.mp (h k) (i%24) (List.mem_range.mpr (by omega))
  have idx : 24*k.val+i%24=i := by dsimp [k];omega
  simpa only [idx] using hh
end Sparse128Quarter
namespace Sparse128Quarter.Radix
open Sparse128Quarter

def PacketProof := {p : ℕ×ℕ // PieceSound p.1 p.2}

def Covers (l : List PacketProof) := ∀ g : Fin 32, ∀s : Fin 23,
  (filteredBlock g.val s.val).isEmpty=true ∨ (g.val,s.val)∈l.map Subtype.val

theorem exact_H2_of_cover (l : List PacketProof) (h : Covers l) :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H2 := by
  apply h2_numeric_profile _ profData_valid
  apply numeric_of_pieces
  intro g hg s hs
  rcases h ⟨g,hg⟩ ⟨s,hs⟩ with hv | hm
  · exact vacuous_piece g s hg hs hv
  · obtain ⟨⟨⟨i,j⟩,hp⟩,_,he⟩:=List.mem_map.mp hm
    change (i,j)=(g,s) at he
    cases he
    exact @hp

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def lowPart (m : ℕ) (e : Lin ℕ) := e.filter (fun p => p.1 < m)
def highPart (m : ℕ) (e : Lin ℕ) := e.filterMap (fun p => if p.1 < m then none else some (p.1-m,p.2))

theorem code_cut (b : ℤ) (e : Lin ℕ) (m : ℕ) :
    code b e = code b (lowPart m e) + b^m * code b (highPart m e) := by
 induction e with
 | nil => simp [code,lowPart,highPart]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   by_cases h : i < m
   · simp [code,lowPart,highPart,h,ih,add_assoc]
   · have hpow : b^i = b^m*b^(i-m) := by rw [←pow_add,Nat.add_sub_of_le (by omega : m≤ i)]
     simp [code,lowPart,highPart,h] at ih ⊢
     rw [ih,hpow]; ring

theorem mass_cut (e : Lin ℕ) (m : ℕ) :
    mass (lowPart m e) + mass (highPart m e) = mass e := by
 induction e with
 | nil => simp [mass,lowPart,highPart]
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   by_cases h : i < m <;> simp [mass,lowPart,highPart,h] at ih ⊢ <;> omega

theorem mass_ge_zero (e : Lin ℕ) : 0 ≤ mass e := by
 induction e with
 | nil => rfl
 | cons p ps ih => exact add_nonneg (abs_nonneg _) ih

theorem lowSmall (e : Lin ℕ) (m : ℕ) : ∀p∈lowPart m e, p.1 < m := by
 intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem highSmall (e : Lin ℕ) (m : ℕ) (h : ∀p∈e, p.1 < m+m) :
    ∀p∈highPart m e, p.1 < m := by
 intro u hu
 obtain ⟨p,hp,he⟩:=List.mem_filterMap.mp hu
 split at he
 · contradiction
 · have he':(p.1-m,p.2)=u := Option.some.inj he
   subst u
   have hh:=h p hp; dsimp only; omega

theorem calc_cut (Y : ℕ→ℚ) (e : Lin ℕ) (m off : ℕ) :
    linVal (fun j=>Y (off+j)) e = linVal (fun j=>Y (off+j)) (lowPart m e) +
      linVal (fun j=>Y ((off+m)+j)) (highPart m e) := by
 induction e with
 | nil => simp [lowPart,highPart]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   by_cases h:i < m
   · simp [lowPart,highPart,h] at ih ⊢; rw [ih]; ring
   · have : off+m+(i-m)=off+i := by omega
     simp [lowPart,highPart,h,this] at ih ⊢; rw [ih]; ring

theorem abs_code_bound (e : Lin ℕ) (m : ℕ)
    (h : ∀p∈e, p.1 ≤ m) : |code radixBase e| ≤ mass e*radixBase^m := by
 induction e with
 | nil => simp [code,mass]
 | cons p t ih =>
   rcases p with ⟨i,k⟩
   have hh:=h (i,k) (by simp)
   have hp : (0:ℤ) ≤ radixBase^i := pow_nonneg (by decide) _
   have he : radixBase^i ≤ radixBase^m := pow_le_pow_right₀ (by decide) hh
   have hh':=ih (fun u hu => h u (by simp [hu]))
   rw [code,mass,add_mul]
   refine (abs_add_le ..).trans (add_le_add ?_ hh')
   rw [abs_mul,abs_of_nonneg hp]
   exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

def highCode (z : ℤ) (m : ℕ) : ℤ := (z+((1:ℤ) <<< (64*m-1))) >>> (64*m)
def lowCode (z : ℤ) (m : ℕ) : ℤ := z - (highCode z m <<< (64*m))

set_option maxHeartbeats 800000 in
theorem calc_codes (e : Lin ℕ) (r : ℕ) (h : mass e < radixHalf) :
    highCode (code radixBase e) (r+1) = code radixBase (highPart (r+1) e) ∧
    lowCode (code radixBase e) (r+1) = code radixBase (lowPart (r+1) e) := by
 let m:=r+1
 have hc:=code_cut radixBase e m
 have hm:=mass_cut e m
 have hh:=mass_ge_zero (highPart m e)
 have hbound:=abs_code_bound (lowPart m e) r (fun p hp=>Nat.le_of_lt_succ (lowSmall _ _ _ hp))
 have hr : 0 < radixBase^r := pow_pos (by decide) _
 have hlim : |code radixBase (lowPart m e)| < radixHalf*radixBase^r :=
   hbound.trans_lt (mul_lt_mul_of_pos_right (by omega) hr)
 have hpow : (2:ℤ)^(64*m)=radixBase^m := by simp [radixBase,radixWidth,pow_mul]
 have hpow' : (2:ℤ)^(64*m-1)=radixHalf*radixBase^r := by
   have : 64*m-1=63+64*r := by dsimp [m]; omega
   rw [this,pow_add,pow_mul]; rfl
 have hbase : radixBase^m = 2*(radixHalf*radixBase^r) := by
   change radixBase^(r+1) = 2*(radixHalf*radixBase^r)
   rw [pow_succ',←mul_assoc]; exact congrArg (· * radixBase^r) (by decide : radixBase=2*radixHalf)
 have hp : 0 < radixBase^m := pow_pos (by decide) _
 have hq : highCode (code radixBase e) m = code radixBase (highPart m e) := by
   rw [highCode,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq,one_mul]
   change (code radixBase e+(2:ℤ)^(64*m-1))/(2:ℤ)^(64*m)=_
   rw [hpow,hpow',hc]
   rw [show code radixBase (lowPart m e) + radixBase^m * code radixBase (highPart m e) +
      radixHalf*radixBase^r =
      code radixBase (lowPart m e)+radixHalf*radixBase^r + radixBase^m * code radixBase (highPart m e) by ring]
   rw [Int.add_mul_ediv_left _ _ hp.ne',Int.ediv_eq_zero_of_lt,zero_add]
   · have:=neg_le_abs (code radixBase (lowPart m e)); omega
   · rw [hbase]; have:=le_abs_self (code radixBase (lowPart m e)); omega
 exact ⟨hq,by change code radixBase e - (highCode (code radixBase e) m <<< (64*m)) = _
              rw [hq,Int.shiftLeft_eq,hpow,hc]; ring⟩

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def binEval (f : ℕ → ℤ → ℤ) (off : ℕ) (z : ℤ) : ℕ → ℤ
 | 0 => if z=0 then 0 else f off z
 | n+1 => if z=0 then 0 else
    let m:=2^n
    let hi:=highCode z m
    let lo:=z-(hi <<< (64*m))
    binEval f off lo n + binEval f (off+m) hi n

lemma unpack0 (off n : ℕ) : unpack radixHalf off 0 n = [] := by
 induction n generalizing off with
 | zero => rfl
 | succ n ih =>
   have hn : next radixHalf 0 = 0 := by decide
   have hd : digit radixHalf 0 = 0 := by decide
   simpa only [unpack,hd,hn,reduceIte] using ih (off+1)

lemma val_of_zero (Y : ℕ→ℚ) (e : Lin ℕ) (n off : ℕ) (H : mass e < radixHalf)
    (Hb : ∀p∈e, p.1<n) (hz : code radixBase e=0) :
    linVal (fun j => Y (off+j)) e = 0 := by
  have hh:=unpack_val radixHalf Y e n off H Hb
  rw [←show radixBase=2*radixHalf by decide,hz,unpack0] at hh
  simpa using hh.symm

lemma binEval_val (Y : ℕ→ℤ) (f : ℕ→ℤ→ℤ) (hf : ∀ i k, f i k=k*Y i)
    (e : Lin ℕ) (off n : ℕ) (H : mass e < radixHalf)
    (Hb : ∀p∈e, p.1<2^n) :
     (binEval f off (code radixBase e) n:ℚ) = linVal (fun j => (Y (off+j):ℚ)) e := by
 induction n generalizing e off with
 | zero =>
   by_cases hz : code radixBase e=0
   · rw [binEval,if_pos hz,Int.cast_zero]; exact (val_of_zero (fun j => (Y j:ℚ)) e 1 off H (by simpa using Hb) hz).symm
   · rw [binEval,if_neg hz,hf,Int.cast_mul]
     have haux : ∀ (ll : Lin ℕ), (∀ p∈ll,p.1<1) →
        (code radixBase ll:ℚ) * Y off = linVal (fun j => (Y (off+j):ℚ)) ll := by
       intro ll hb
       induction ll with
       | nil => simp [code]
       | cons p t iht =>
         obtain ⟨i,k⟩:=p
         have hi := hb (i,k) (by simp); dsimp only at hi; have := Nat.lt_one_iff.mp hi; subst i
         simp only [code,pow_zero,mul_one,Int.cast_add,linVal_cons,Nat.add_zero,add_mul]
         rw [iht (fun p hp=>hb p (by simp [hp]))]
     exact haux e (by simpa using Hb)
 | succ n ih =>
   by_cases hz : code radixBase e=0
   · rw [binEval,if_pos hz,Int.cast_zero]; exact (val_of_zero (fun j => (Y j:ℚ)) e _ off H Hb hz).symm
   · let m:=2^n
     have hm : 0 < m := Nat.two_pow_pos _
     obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
     have hd' : m=d+1 := hd
     have hc := calc_codes e d H
     rw [←hd'] at hc
     rw [binEval,if_neg hz]
     change ((binEval f off (lowCode (code radixBase e) m) n +
        binEval f (off+m) (highCode (code radixBase e) m) n:ℤ):ℚ) = _
     rw [hc.1,hc.2,Int.cast_add]
     have hh:=mass_cut e m; have hl:=mass_ge_zero (lowPart m e); have hr:=mass_ge_zero (highPart m e)
     have hlow : mass (lowPart m e) < radixHalf := by omega
     have hhigh : mass (highPart m e) < radixHalf := by omega
     rw [ih (lowPart m e) off hlow (lowSmall _ _),ih (highPart m e) (off+m) hhigh
         (highSmall _ _ (by simpa [m,pow_succ,Nat.mul_two] using Hb))]
     exact (calc_cut (fun j => (Y j:ℚ)) e m off).symm

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def quotientUp (N : ℤ) (D : ℕ) : ℤ := -((-N) / (D:ℤ))

theorem quotientUp_eq (N : ℤ) (D : ℕ) : quotientUp N D = ⌈(N:ℚ)/(D:ℚ)⌉ :=
  (Rat.ceil_intCast_div_natCast N D).symm

theorem num_eq (q : ℚ) : (q.num:ℚ) = q*(q.den:ℚ) :=
  by exact (div_eq_iff (by exact_mod_cast q.den_nz : (q.den:ℚ)≠0)).mp q.num_div_den

def productRound (M a : ℤ) (d : ℕ) (u v : ℚ) :=
  quotientUp (M*a*u.num*v.num) (d*u.den*v.den)

theorem productRound_eq (M a : ℤ) (d : ℕ) (u v : ℚ) :
    productRound M a d u v = ⌈(M:ℚ)*((a:ℚ)/(d:ℚ)*u*v)⌉ := by
  rw [productRound,quotientUp_eq]; congr 1
  push_cast
  rw [num_eq u,num_eq v]
  by_cases hd : d=0
  · simp [hd]
  · have H0 : (d:ℚ)≠0 := by exact_mod_cast hd
    have H1 : (u.den:ℚ)≠0 := by exact_mod_cast u.den_nz
    have H2 : (v.den:ℚ)≠0 := by exact_mod_cast v.den_nz
    field_simp

def profileCoeff (u v R : ℚ) : ℚ :=
  -4*(4/25)*u*v + ((1/4)-(4/25))/R*(2*u-1-R)*(2*v-1-R)

def profileRound (M : ℤ) (u v R : ℚ) :=
  if R.num>0 then
    let A:=2*u.num*R.den - (u.den:ℤ)*(R.den+R.num)
    let B:=2*v.num*R.den - (v.den:ℤ)*(R.den+R.num)
    quotientUp (M*(-64*u.num*v.num*R.num*R.den + 9*A*B))
      (100*u.den*v.den*R.num.toNat*R.den)
  else ⌈(M:ℚ)*profileCoeff u v R⌉

theorem profileRound_eq (M : ℤ) (u v R : ℚ) :
    profileRound M u v R = ⌈(M:ℚ)*profileCoeff u v R⌉ := by
  unfold profileRound
  split
  · rename_i h
    dsimp only
    rw [quotientUp_eq]; congr 1
    have hr : ((R.num.toNat:ℕ):ℚ) = (R.num:ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg (le_of_lt h))
    have Rn : (R.num:ℚ)≠0 := by exact_mod_cast (ne_of_gt h)
    have Ud : (u.den:ℚ)≠0 := by exact_mod_cast u.den_nz
    have Vd : (v.den:ℚ)≠0 := by exact_mod_cast v.den_nz
    have Rd : (R.den:ℚ)≠0 := by exact_mod_cast R.den_nz
    have Rp : R ≠ 0 := by
      intro hr0; rw [num_eq R,hr0,zero_mul] at Rn; contradiction
    simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,
      Nat.cast_mul,Nat.cast_ofNat,Int.cast_natCast,Int.cast_ofNat,hr,num_eq u,num_eq v,num_eq R]
    unfold profileCoeff; field_simp; ring
  · rfl

def weighted (p : Pattern) (mask : ℕ) (k : ℤ) : State×ℤ :=
  (⟨p.colors,p.mask,forbBits p mask⟩,k)

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def standardEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (ts : List Term) : List α :=
  ts.map fun t => mk t.required t.absent ⌈(M:ℚ)*t.coeff⌉

def profEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (tab : List Probe) (R : ℚ) :
    List α :=
  let t:=r.colors.length
  tab.flatMap fun u => tab.flatMap fun v =>
    let k:=r.mask ||| (u.bits * 2^(t*(t-1)/2)) ||| (v.bits * 2^((t+1)*t/2))
    let p:=append r [u.col,v.col] k
    let mask:=dropBit (colorMask p.colors) (bitIndex (t+1) t)
    [mk p mask (profileRound M u.val v.val R)] ++
      (if u.col=v.col then [] else [mk {p with mask:= k ||| edgeBit (t+1) t} mask
        (productRound M 4 1 u.val v.val)])

theorem profEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (tab : List Probe) (R : ℚ) :
    profEmit mk M r tab R = standardEmit mk M (profileTerms r tab R) := by
  unfold profEmit standardEmit profileTerms
  simp only [List.map_flatMap]
  apply congrArg (fun f => tab.flatMap f); funext u
  apply congrArg (fun f => tab.flatMap f); funext v
  by_cases h : u.col = v.col <;> simp [h,profileRound_eq,productRound_eq,atom,profileCoeff]

def sqUnionEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (mask i j : ℕ) (u v : ℚ) :
    List α :=
  let n:=r.colors.length
  let k:=productRound M (-1) 1 u v
  let k':=productRound M 1 1 u v
  [mk r mask (productRound M 3 2 u v)] ++ colors3.flatMap fun c =>
    [mk (append r [c] (r.mask ||| edgeBit n i)) mask k,
     mk (append r [c] (r.mask ||| edgeBit n j)) mask k,
     mk (append r [c] (r.mask ||| edgeBit n i ||| edgeBit n j)) mask k']

theorem sqUnionEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (mask i j : ℕ) (u v : ℚ) :
    sqUnionEmit mk M r mask i j u v = standardEmit mk M (scaleTerms (u*v) (uterms r mask i j)) := by
  simp [sqUnionEmit,standardEmit,scaleTerms,uterms,productRound_eq,colors3,atom,mul_assoc,mul_comm,mul_left_comm]

def sqEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) : List α :=
  let t:=r.colors.length
  let mask:=colorMask r.colors
  flags.flatMap fun (p,z) => flags.flatMap fun (q,w) =>
    let extras:=p.colors.length
    let code:=((edgePairs (t+q.colors.length)).filter fun (i,j) => q.mask.testBit (bitIndex i j)).foldl
      (fun a (i,j) => a ||| edgeBit (i+extras) (if j<t then j else j+extras)) (r.mask ||| p.mask)
    let joint:=append r (p.colors++q.colors) code
    match factor with
    | none => [mk joint mask (productRound M 1 1 z w)]
    | some (i,j) => sqUnionEmit mk M joint mask i j z w

theorem sqEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) :
    sqEmit mk M r flags factor = standardEmit mk M (sqTerms r flags factor) := by
  unfold sqEmit sqTerms standardEmit
  simp only [List.map_flatMap]
  apply congrArg (fun f => flags.flatMap f); funext pr; rcases pr with ⟨p,z⟩
  apply congrArg (fun f => flags.flatMap f); funext qw; rcases qw with ⟨q,w⟩
  cases factor with
  | none => simp [productRound_eq,atom]
  | some ij => rcases ij with ⟨i,j⟩; apply sqUnionEmit_eq

def fastEmit (mk : Pattern → ℕ → ℤ → α) (M : ℤ) : Row → List α
  | .square r f u => sqEmit mk M r f u
  | .profile r p T => profEmit mk M r p T
  | row => standardEmit mk M (terms row)

theorem fastEmit_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Row) :
    fastEmit mk M r = standardEmit mk M (terms r) := by
  cases r <;> first | rfl | apply sqEmit_eq | apply profEmit_eq

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter
def relocWords : Nat := 0x7800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000007800e001a0030005800a001200200038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8036006a00d00198032006200c00138026004a009001180220042008000b8016002a00500098012002200400038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a00100018002000200000038006000a0010001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000007000c00140020003000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000998132026204c00918122024204800898112022204400818102020204000198032006200c0011802200420080009801200220040001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000001800200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00b4016402c005300a40144028004b00940124024004300840104020001b0034006400c001300240044008000b001400240040003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000003000400040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c00300050008000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000c00100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000049009001040200009001000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000005400a00110020001400200010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000400000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000e00180028004000600080008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def relLong (t a n g : ℕ) :=
  ((edgePairs (t+n)).filter (fun (i,j) => g.testBit (bitIndex i j))).foldl
    (fun k (i,j) => k ||| edgeBit (i+a) (if j<t then j else j+a)) 0

def relocVal (t a n b : ℕ) :=
  packedEntry relocWords (32*((3*t+a)*3+n)+b) 15

def fitsRel (t a n : ℕ) : Prop := t<5 ∧ a<3 ∧ n<3 ∧ t+a+n≤ 6
instance (t a n : ℕ) : Decidable (fitsRel t a n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def rCheck (t : ℕ) : Prop := ∀ a : Fin 3, ∀ n : Fin 3, ∀ b : Fin 32,
    fitsRel t a n → relocVal t a n b = relLong t a n (b.val <<< (t*(t-1)/2))
instance (t : ℕ) : Decidable (rCheck t) := inferInstanceAs (Decidable (∀ a : Fin 3,
   ∀ n : Fin 3, ∀ b : Fin 32, fitsRel t a n → _ = relLong t a n (b.val <<< (t*(t-1)/2))))

theorem allRel (t : Fin 5) : rCheck t := by fin_cases t <;> decide +kernel

def relFast (t a n g : ℕ) :=
  let base:=t*(t-1)/2
  let b:=g >>> base
  if fitsRel t a n ∧ b<32 ∧ (b <<< base)=g then relocVal t a n b else relLong t a n g

theorem relFast_eq (t a n g : ℕ) : relFast t a n g = relLong t a n g := by
  unfold relFast; dsimp only
  split
  · rename_i h; obtain ⟨hc,hm,he⟩ := h
    have H:=allRel ⟨t,hc.1⟩ ⟨a,hc.2.1⟩ ⟨n,hc.2.2.1⟩ ⟨_,hm⟩ hc
    exact H.trans (congrArg (relLong t a n) he)
  · rfl

theorem or_fold (xs : List α) (f : α → ℕ) (g : ℕ) :
    xs.foldl (fun a i => a ||| f i) g = g ||| xs.foldl (fun a i => a ||| f i) 0 := by
  induction xs generalizing g with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,Nat.zero_or]
    rw [ih (g ||| f x),ih (f x),Nat.or_assoc]

theorem joint_eq (t a n g r : ℕ) :
    ((edgePairs (t+n)).filter (fun (i,j) => g.testBit (bitIndex i j))).foldl
      (fun z (i,j) => z ||| edgeBit (i+a) (if j<t then j else j+a)) r = r ||| relFast t a n g := by
  rw [relFast_eq,relLong]; exact or_fold _ (fun (i,j) => edgeBit (i+a) (if j<t then j else j+a)) _

end Sparse128Quarter.Radix

namespace Sparse128Quarter

def maskByWord (c : List (Fin 3)) := (2^(c.length*(c.length-1)/2)-1) ^^^ (packedEntry wordMono (colorWord c) 15)
def wordMaskAgrees (v : ℕ) := if usedWord.testBit v then
  maskByWord (unWord 6 v) == colorMask (unWord 6 v) else true
def wordMaskValid := ∀ w : Fin 1093, wordMaskAgrees w = true
def cachedMask (c : List (Fin 3)) :=
 let w:=colorWord c
 if c.length≤ 6 ∧ w<1093 ∧ usedWord.testBit w=true then maskByWord c else colorMask c

lemma cachedMask_eq (h : wordMaskValid) (c : List (Fin 3)) : cachedMask c = colorMask c := by
  unfold cachedMask; dsimp only
  split
  · rename_i hready
    obtain ⟨hn,hw,hu⟩:=hready
    have hh:=h ⟨_,hw⟩
    simpa [wordMaskAgrees,hu,unWord_ok _ _ hn] using hh
  · rfl
def tileGoodMask (i : ℕ) := (List.range 16).all (fun j => wordMaskAgrees (16*i+j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allWordMasks : wordMaskValid := by
 intro w
 let a := w.val / 16
 have ha : a≤ 68 := by dsimp [a]; omega
 have h : tileGoodMask a = true := by interval_cases a <;> decide +kernel
 have hh := List.all_eq_true.mp h (w.val%16) (List.mem_range.mpr (by omega))
 have he : 16*a + w.val%16 = w.val := by dsimp [a]; omega
 simpa [he] using hh

end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter
def profEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (tab : List Probe) (R : ℚ) :
    List α :=
  let t:=r.colors.length
  tab.flatMap fun u => tab.flatMap fun v =>
    let k:=r.mask ||| (u.bits * 2^(t*(t-1)/2)) ||| (v.bits * 2^((t+1)*t/2))
    let p:=append r [u.col,v.col] k
    let mask:=dropBit (cachedMask p.colors) (bitIndex (t+1) t)
    [mk p mask (profileRound M u.val v.val R)] ++
      (if u.col=v.col then [] else [mk {p with mask:= k ||| edgeBit (t+1) t} mask
        (productRound M 4 1 u.val v.val)])

def sqEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Pattern) (flags : List (Pattern × ℚ))
    (factor : Option (ℕ × ℕ)) : List α :=
  let t:=r.colors.length
  let mask:=cachedMask r.colors
  flags.flatMap fun (p,z) => flags.flatMap fun (q,w) =>
    let extras:=p.colors.length
    let code:=(r.mask ||| p.mask) ||| relFast t extras q.colors.length q.mask
    let joint:=append r (p.colors++q.colors) code
    match factor with
    | none => [mk joint mask (productRound M 1 1 z w)]
    | some (i,j) => sqUnionEmit mk M joint mask i j z w

def fastEmit2 (mk : Pattern → ℕ → ℤ → α) (M : ℤ) : Row → List α
  | .square r f u   => sqEmit2 mk M r f u
  | .profile r p T => profEmit2 mk M r p T
  | row => standardEmit mk M (terms row)

theorem fastEmit2_eq (mk : Pattern → ℕ → ℤ → α) (M : ℤ) (r : Row) :
    fastEmit2 mk M r = fastEmit mk M r := by
  cases r <;> try rfl
  case profile r tab T => simp only [fastEmit2,fastEmit,profEmit,profEmit2,cachedMask_eq allWordMasks]
  case square r flags factor =>
    change sqEmit2 mk M r flags factor = sqEmit mk M r flags factor
    unfold sqEmit2 sqEmit
    apply congrArg (fun f => flags.flatMap f); funext pr; rcases pr with ⟨p,z⟩
    apply congrArg (fun f => flags.flatMap f); funext qw; rcases qw with ⟨q,w⟩
    cases factor with
    | none => simp only [joint_eq,cachedMask_eq allWordMasks]
    | some ij => rcases ij with ⟨i,j⟩; simp only [joint_eq,cachedMask_eq allWordMasks]

end Sparse128Quarter.Radix

namespace Sparse128Quarter

def denseShape (i : ℕ) : ℕ := ((List.range 23).reverse.find? fun s =>
    field (packedEntry shapeTemplates s 74) 13 13 ≤ i).getD 0

def directAt (_sid i : ℕ) : Option ℕ :=
  let k:=packedEntry canonSelectors i 9
  if k=511 then none else some (packedEntry directTargets k 13)

def directCanon (i : ℕ) : Option ℕ := directAt 0 i

def hopWorks (i : ℕ) := ∀ {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop),
  (∀u v, adj u v→c u≠c v) → (∀u v z, adj u v→adj u z→adj v z→False) →
  X w c adj (decodeDense i) = (directCanon i).elim 0 (fun k=>X w c adj (decodeDense k))
def directValid := ∀ i : Fin 7997, hopWorks i.val

theorem X_directCanon_of_check {V : Type} [Fintype V] (w : V → ℚ) (color : V → Fin 3)
    (adj : V → V → Prop) (hproper : ∀ u v, adj u v → color u ≠ color v)
    (htri : ∀ u v z, adj u v → adj u z → adj v z → False)
    (i : ℕ) (hc : hopWorks i) :
    X w color adj (decodeDense i) = (directCanon i).elim 0 (fun j => X w color adj (decodeDense j)) := hc w color adj hproper htri

end Sparse128Quarter

namespace Sparse128Quarter

def directStart (s : ℕ) := field (packedEntry shapeTemplates s 74) 13 13
def directSlots (s : ℕ) := 2^(field (packedEntry shapeTemplates s 74) 9 4)
def directLayout (s : ℕ) : Bool :=
  decide (denseShape (directStart s)=s ∧ directStart s + directSlots s ≤ 7997) &&
  (List.range 23).all (fun k => decide (directStart k ≤ directStart s ∨
    directStart s + directSlots s ≤ directStart k))

set_option maxHeartbeats 0 in
def layout_checked : (List.range 23).all directLayout = true := by decide +kernel

theorem find_same_pred (l : List α) (f g : α → Bool)
    (h : ∀ i∈l, f i = g i) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.find?_cons,h i (by simp)]
    rw [ih (fun a ha => h a (by simp [ha]))]

theorem directRange {sid j : ℕ} (hs : sid<23) (hj : j<directSlots sid) :
    directStart sid + j < 7997 ∧ denseShape (directStart sid+j)=sid := by
  have H := List.all_eq_true.mp layout_checked sid (List.mem_range.mpr hs)
  simp only [directLayout, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  refine ⟨by omega, ?_⟩
  have EqF := find_same_pred ((List.range 23).reverse) (fun k => decide (directStart k ≤ directStart sid+j))
    (fun k => decide (directStart k ≤ directStart sid)) (by
      intro k hk
      have hh := H.2 k (List.mem_reverse.mp hk)
      apply decide_eq_decide.mpr
      omega)
  calc denseShape (directStart sid+j) = denseShape (directStart sid) :=
         congrArg (fun x : Option ℕ => x.getD 0) EqF
       _ = sid := H.1.1

end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def startId (sid : ℕ) := field (shapeCode sid) 13 13

theorem spread_scatter (g n gather : ℕ) :
    spreadMask g n gather = scatter (fun i => field gather (4*i) 4) g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.range (n+1)).foldl _ 0 = _
    rw [List.range_succ,List.foldl_append]
    change (if g.testBit n then (spreadMask g n gather) ||| (1 <<< field gather (4*n) 4)
      else spreadMask g n gather) = _
    rw [ih,scatter]
    by_cases h : g.testBit n <;> simp [h,Nat.shiftLeft_eq]

theorem decode_at (sid j : ℕ) (H : denseShape (startId sid+j)=sid) :
    decodeDense (startId sid+j) = shapePattern sid j := by
  change (let s:=denseShape (startId sid+j); let w:=shapeCode s
          ; ⟨colorList w,spreadMask (startId sid+j-startId s) (field w 9 4) (w >>> 26)⟩ : Pattern) = _
  rw [H]
  simp [shapePattern,spread_scatter,nDigits]; rfl

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

abbrev Tile := ℕ × List ℕ

def factor (t : Tile) : ℤ := shiftProd 1 t.2 <<< (64*t.1)

end Sparse128Quarter.Radix

namespace Sparse128Quarter
open Radix

def emitRecord (s : ℕ) (p : Pattern) (a : ℕ) (z : ℤ) : Option Record :=
 if shapeIndex p.colors=s then some (rawRecord s ⟨0,p,a⟩ z) else none
def fastRecords (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit (emitRecord s) (10*p.1) p.2).filterMap id

lemma rawRecord_irrel_coef (s : ℕ) (p : Pattern) (a : ℕ) (z : ℤ) (k : ℚ) :
 rawRecord s ⟨0,p,a⟩ z = rawRecord s ⟨k,p,a⟩ z := by
   have hs : termState ⟨0,p,a⟩ = termState ⟨k,p,a⟩ := rfl
   have hm : absentMask ⟨0,p,a⟩ = absentMask ⟨k,p,a⟩ := rfl
   by_cases hh : z=0 ∨ redundant (termState ⟨0,p,a⟩)=true
   · have hh' : z=0 ∨ redundant (termState ⟨k,p,a⟩)=true := hs ▸ hh
     simp only [rawRecord,if_pos hh,if_pos hh']
   · have hh' : ¬(z=0 ∨ redundant (termState ⟨k,p,a⟩)=true) := hs ▸ hh
     by_cases hpos : readyTerm ⟨0,p,a⟩ s
     · have hpos' : readyTerm ⟨k,p,a⟩ s := hpos
       simp only [rawRecord,if_neg hh,if_neg hh',if_pos hpos,if_pos hpos',hm]
     · have hpos' : ¬readyTerm ⟨k,p,a⟩ s := hpos
       simp only [rawRecord,if_neg hh,if_neg hh',if_neg hpos,if_neg hpos']

lemma fastRecords_eq (C : List (ℤ × Row)) (s : ℕ) : fastRecords C s = rawRecords C s := by
   simp only [fastRecords,rawRecords,sourceFor,sourceAtoms,List.filter_flatMap,List.map_flatMap,
     List.filterMap_flatMap,fastEmit_eq,standardEmit]
   apply congrArg (fun f => C.flatMap f)
   funext p
   generalize terms p.2 = ts
   induction ts with
   | nil => rfl
   | cons t ts ih =>
     cases t with
     | mk coeff req a =>
       by_cases h : shapeIndex req.colors=s
       · simpa only [List.map_cons,List.filter_cons,List.filterMap_cons,emitRecord,h,reduceIte,
            beq_self_eq_true,id_eq,Option.elim_some,rawRecord_irrel_coef s req a _ coeff] using congrArg (List.cons
                (rawRecord s ⟨coeff,req,a⟩ ⌈(10*p.1:ℤ)*coeff⌉)) ih
       · simpa [List.filter_cons,emitRecord,h] using ih
end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def rec2 (C : List (ℤ × Row)) (s : ℕ) : List Record :=
 (C.flatMap fun p=>fastEmit2 (emitRecord s) (10*p.1) p.2).filterMap id

theorem rec2_eq (C : List (ℤ × Row)) (s : ℕ) : rec2 C s = rawRecords C s := by
  simp only [rec2,fastEmit2_eq,←fastRecords_eq,fastRecords]

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def routed (f : ℕ → Option ℕ) (e : Lin ℕ) := e.filterMap (fun p => (f p.1).map (fun i=>(i,p.2)))

theorem mass_routed (f : ℕ→Option ℕ) (e : Lin ℕ) : mass (routed f e) ≤ mass e := by
 induction e with
 | nil => simp [routed,mass]
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   have hh:=abs_nonneg k
   cases he:f i <;> simp [routed,he,mass] at ih ⊢ <;> omega

theorem val_routed (Y : ℕ→ℚ) (f : ℕ→Option ℕ) (e : Lin ℕ) :
   linVal Y (routed f e) = linVal (fun j=>(f j).elim 0 Y) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨i,k⟩:=p
   cases he:f i <;> simp [routed,he,ih] at *

theorem code_as_val (e : Lin ℕ) :
    (code radixBase e:ℚ) = linVal (fun j=>(radixBase^j:ℤ)) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
    obtain ⟨i,k⟩:=p
    simp [code,ih]

lemma val_eq_of_code_eq (Y : ℕ→ℚ) {e t : Lin ℕ} (he : mass e<radixHalf)
    (ht : mass t<radixHalf) (h : code radixBase e=code radixBase t) : linVal Y e=linVal Y t := by
 let n:=1+(e++t).foldr (fun p v=>max p.1 v) 0
 have hm (r : Lin ℕ) : ∀u∈r, u.1 ≤ r.foldr (fun p v=>max p.1 v) 0 := by
   induction r with
   | nil => simp
   | cons p ps ih =>
      intro u hu; rcases List.mem_cons.mp hu with rfl|hh
      · exact le_max_left ..
      · exact (ih u hh).trans (le_max_right ..)
 have hb : ∀u∈e++t,u.1<n := by intro u hu; have:=hm _ u hu; dsimp [n]; omega
 have h1:=unpack_val radixHalf Y e n 0 he (fun p hp=>hb p (by simp [hp]))
 have h2:=unpack_val radixHalf Y t n 0 ht (fun p hp=>hb p (by simp [hp]))
 rw [←show radixBase=2*radixHalf by decide] at h1 h2
 rw [h] at h1
 simpa only [Nat.zero_add] using h1.symm.trans h2

def targetVal (f : ℕ→Option ℕ) (j : ℕ) : ℤ := (f j).elim 0 (fun i => radixBase^i)
def putDigit (f : ℕ→Option ℕ) (j : ℕ) (z : ℤ) := match f j with
 | none => (0:ℤ)
 | some i => z <<< (64*i)

theorem putDigit_eq (f : ℕ→Option ℕ) (j : ℕ) (k : ℤ) :
    putDigit f j k=k*targetVal f j := by
 cases h : f j <;> simp [putDigit,targetVal,h,Int.shiftLeft_eq,radixBase,radixWidth,pow_mul]

def getIdx (a : FinalTerm) := match a with | .indexed j => some j | .spill _ => none
def outList (e : Lin FinalTerm) := e.filterMap (fun p=>(getIdx p.1).map (fun j=>(j,p.2)))
def allIdx (e : Lin FinalTerm) := e.all (fun p=>(getIdx p.1).isSome)
def outZ (e : Lin FinalTerm) := (e.map (fun p => match p.1 with
 | .indexed j => p.2 <<< (64*j)
 | .spill _ => 0)).sum

theorem val_out (X : Pattern→ℚ) (e : Lin FinalTerm) (h : allIdx e = true) :
     linVal (fun j=>X (decodeDense j)) (outList e)=linVal (finalVal X) e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨p,k⟩:=p; cases p with
   | indexed i =>
       have ht : allIdx t=true := by simpa only [allIdx,List.all_cons,getIdx,Option.isSome_some,Bool.true_and] using h
       simp only [outList,List.filterMap_cons,getIdx,Option.map_some,linVal_cons,finalVal]
       exact congrArg (((k:ℚ)*X (decodeDense i))+ ·) (ih ht)
   | spill s => simp [allIdx,getIdx] at h

theorem code_out (e : Lin FinalTerm) : outZ e = code radixBase (outList e) := by
 induction e with
 | nil => rfl
 | cons p t ih =>
    obtain ⟨p,k⟩:=p
    cases p <;> simp [outZ,code,getIdx,outList,Int.shiftLeft_eq,radixBase,radixWidth,pow_mul] at ih ⊢ <;>
      exact ih

theorem binEval_routed (f : ℕ→Option ℕ) (e : Lin ℕ) (n : ℕ) (he : mass e<radixHalf)
   (hb : ∀ p∈e,p.1<2^n) :
     binEval (putDigit f) 0 (code radixBase e) n = code radixBase (routed f e) := by
 have hh:=binEval_val (targetVal f) (putDigit f) (putDigit_eq f) e 0 n he hb
 have hq : (binEval (putDigit f) 0 (code radixBase e) n:ℚ)=(code radixBase (routed f e):ℚ) := by
   rw [code_as_val,val_routed]
   have hy (j : ℕ) : ((targetVal f (0+j)):ℚ) = (f j).elim 0 (fun k => ((radixBase^k:ℤ):ℚ)) := by
     cases h:f j <;> simp [targetVal,h]
   simpa only [hy] using hh
 exact_mod_cast hq

end Sparse128Quarter.Radix

namespace Sparse128Quarter
def hopWords : Nat := 0x41326223534363144434542444344400312242133323330021122200110000004434542444344414342434142414143131516444544464344434542444144422422254325444542444344414243434425142425261526442544454144434541333236413443444133424342434242433414351333343543341245434442444233332422333234423233244233434343351425233433333335142523343334400211254004434440034243414241414213131412131216421213144243414341222223212122254122212341224242422413242224132422231222222312234001100001323134400110034002414141131113123332333112111211111112400002222131323230000121200000014003122421333233300211222001100000809080a0809080b0809080a0809081409090a0a09090b0b09090a0a09091444080a080a080b080b080a080a082408340a0a0a0a0b0b0b0b0a0a0a0a144434540809080b0809080b080908340809082409090b0b09090b0b0909245409092444080b080b080b080b08230844083408340b0b0b0b0b0b0b0b33514252334333440809080a080908440809080a0809081409090a0a0909216409090a0a09091434080a080a08120854080a080a082408240a0a0a0a224132420a0a0a0a22312234080908000809084408090834080908140909113109092333090911210909112408000822081308230800081208000814003122421333233300211222001100000044345424443444143424341424141431315164445444643444345424441444224222543254445424443444142434344251424252615264425444541444345413332364134434441334243424342424334143513333435433412454344424442333324223332344232332442334343433514252334333333351425233433344002112540044344400342434142414142131314121312164212131442434143412222232121222541222123412242424224132422241324222312222223122340011000013231344001100340024141411311131233323331121112111111124000022221313232300001212000000140031224213332333002112220011000000433343233323233455546343533353244445533443434334544444445444531434245335433333244434443434344314243434242424331444344424342424214543533343234335354565355523433155556531434353445555654465446324452453455533433445345545553453141434532443243334344454344424441233354323333333226545552253334325352555252545333445455534545553121235433543453324442463343433432424354535244543243424442434343422433333334333433145455531553353223535452243454322453535224535552243333322433343314531553455315322223545242245433444344534443444002313432533232311551163354523330000455325333523345444442553435315251515154535232435244435454543141425342535353314241444143424241133233323232333213521453545234311331153232323332135446521452343112511332535353311351135252525451111141125353533243424342435243400132323131313230000234313331323121225352513353312342555121235330000152315252523002400001545252300002525151515351414242414142524003323331323131321213143233313331222123312232323223122352231223300110033002313131121112111251123000012120000151300211222001100000809080908090809080a080b080a080b0809080908090809080a080c080a080d0809080908090809080a080b080a080b0809080908090809080a080c080a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a0d0d0a0a0c0c0a0a0d0d0a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0c0c0a0a21330a0a0c0c0a0a21210809080908090809080c080c080d080d0809080908090809080c080c080d080d0809080908090809080c080c081208230809080908090809080c080c081208120c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0c224333330c0c0c0c313131430c0c0c0c222222330c0c0c0c223122220809080908090809080a080b080a080b0809080908090809080a0800080a08130809080908090809080a080b080a080b0809080908090809080a0800080a08000a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11330a0a23230a0a21210a0a23330a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a11110a0a11230a0a11210a0a1111080908090809080908000823081308130809080908090809081208120812082308090809080908090800080008000813080908090809080908000812080008000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000009090909090909090b0b0b0b0b0b0b0b09090909090909090d0d0d0d0d0d0d0d09090909090909090b0b0b0b0b0b0b0b090909090909090913332333132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b3333434333333333333343433333333309090909090909090d0d0d0d0d0d0d0d09090909090909090d0d0d0d0d0d0d0d09090909090909092333233323232323090909090909090923332333232323230d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d334333333343333343433343434333433343333333433333334333333343333309090909090909090b0b0b0b0b0b0b0b0909090909090909132313131323131309090909090909090b0b0b0b0b0b0b0b090909090909090913231313132313130b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232333333333233323330b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b233323332323232323332333232323230909090909090909131323231313131309090909090909092323232313132323090909090909090913132323131313130909090909090909131323231313131313332333132313133333334323331333234323331323232333433333133323331333233313231313233323432323132313332333132313131333233313231313080a080c080a0800080a080c080a0821080a080c080a0812080a080c080a0822080a080c080a0800080a080c080a0811080a080c080a0800080a080c080a08000a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a31310a0a0c0c0a0a31310a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a21210a0a0c0c0a0a2121080c080c08120812080c080c08220822080c080c08120812080c080c08220822080c080c08120812080c080c08120812080c080c08120812080c080c081208120c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c223122220c0c0c0c223122220c0c0c0c313131310c0c0c0c222222220c0c0c0c22312222080a0800080a0800080a0811080a0811080a0800080a0800080a0800080a0800080a0800080a0800080a0811080a0811080a0800080a0800080a0800080a08000a0a11210a0a11110a0a21210a0a21210a0a11210a0a11110a0a21210a0a21210a0a11110a0a11110a0a11210a0a11110a0a11110a0a11110a0a11210a0a111108000812080008000800081208000800081208120812081208120812081208120800080008000800080008000800080008000812080008000800081208000800002112220011000021213131212121211222122212121212223122222231222200110000001100001121112111111111000012120000000000211222001100000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000021334343333333332121314321332133314331433133434331313131313131432133214321333333212121212121213321333143213321332121313121212121123323332323232322223333223323331222123312122323222222222222223312122333122323231222233312122323121212121212122312221222121212122243333333433333313131433143334322222233224333332231222222312233224333332243333331313143313131432222223322222233223122222231222200231313132313131111112323231323000000131323131300110000132313130011000000231313111111111111112300000000000000130011000000110000113323332323232321212133233323331133113323232323212121212133233311111133112323231121112111111123111111111123112311211121111111110013232313131313000023231313131312121223121323231212121212122323000000230013131300000000000013130000121200000013000012120000000000332333132313132121314323331333122212331223232322312222223122330011003300231313112111211111112300001212000000130021122200110000080a080a080c080e080a080a080c0815090b090b090c090e090b090b090c0935080a080a080d080f080a080a080d0825090b090b090d090f090b090b090d0925090a090a090d090e090a090a090d0946090b090b090d090e090b090b090d0945090a090a090d090f090a090a090d0935090b090b090d090f090b090b090d0935080b080b080c080f080b080b080c0836090b090b090c090f090b090b090c0935080b080b080d080f080b080b080d0825090b090b090d090f090b090b090d0925090b090b090d090f090b090b090d0936090b090b090d090f090b090b090d0946090b090b090d090f090b090b090d0936090b090b090d090f090b090b090d0913080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c15450c0c3525080a080a080d080f080a080a080d08250d0d0f0f0d0d0f0f0d0d25350d0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d15350d0d0e0e0d0d0e0e0d0d35460d0d45450a0a0a0a0d0d0f0f0a0a0a0a0d0d25350d0d0f0f0d0d0f0f0d0d44350d0d4545080c080f080c080f080c0825080c08250c0c0f0f0c0c0f0f0c0c25550c0c3635080d080f080d080f080d0835080d08250d0d0f0f0d0d0f0f0d0d34550d0d25350d0d0f0f0d0d0f0f0d0d15460d0d36460d0d0f0f0d0d0f0f0d0d23460d0d36350d0d0f0f0d0d0f0f0d0d13460d0d36360d0d0f0f0d0d0f0f0d0d34440d0d3435080a080a080c080e080a080a080c0815090b090b090c090e090b090b090c0915080a080a08250835080a080a08250815090b090b09350945090b090b09350925090a090a090e090e090a090a09250925090b090b090e090e090b090b09350945090a090a09450956090a090a09350935090b090b09340945090b090b09350935080b080b080c0835080b080b080c0815090b090b090c0945090b090b090c0935080b080b08350845080b080b08460825090b090b09240945090b090b09350925090b090b09130956090b090b09460936090b090b09230956090b090b09460946090b090b09130956090b090b09460925090b090b09240934090b090b09240925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c15250c0c1525080a080a08250835080a080a08250815144535353535354525252535253525150a0a0a0a0e0e0e0e0a0a0a0a242515250e0e0e0e0e0e0e0e34452525352515350a0a0a0a243535350a0a0a0a2525152534443445445545553455454535453535080c0814080c0835080c0825080c08150c0c24450c0c35350c0c15250c0c1525081408350825083508250825082508152434244534454555243535453545352513332446232523351313152536251515234533453535353523451525352515251323353513133535252525252525151524443434343434552424244524453535080a080a080c080e080a080a080c08360b0b0b0b0c0c0e0e0b0b0b0b0c0c2545080a080a080f080f080a080a083508350b0b0b0b0f0f0f0f0b0b0b0b263525350a0a0a0a0e0e0e0e0a0a0a0a263626360b0b0b0b0e0e0e0e0b0b0b0b463536560a0a0a0a0f0f0f0f0a0a0a0a364625460b0b0b0b0f0f0f0f0b0b0b0b34352546080b080b080c080f080b080b080c08360b0b0b0b0c0c0f0f0b0b0b0b0c0c3646080b080b080f080f080b080b084608360b0b0b0b0f0f0f0f0b0b0b0b243525250b0b0b0b0f0f0f0f0b0b0b0b364636460b0b0b0b0f0f0f0f0b0b0b0b334636560b0b0b0b0f0f0f0f0b0b0b0b234636460b0b0b0b0f0f0f0f0b0b0b0b23332346080a080a080c080e080a080a080c08350c0c0e0e0c0c0e0e0c0c25360c0c3535080a080a080f080f080a080a082508350f0f0f0f0f0f0f0f44553535453525450a0a0a0a0e0e0e0e0a0a0a0a362526460e0e0e0e0e0e0e0e26362636352526350a0a0a0a0f0f0f0f0a0a0a0a362525460f0f0f0f0f0f0f0f4444444644454545080c080f080c080f080c0836080c08460c0c0f0f0c0c0f0f0c0c25360c0c3635080f080f080f080f08130835082508250f0f0f0f0f0f0f0f34343435453525350f0f0f0f0f0f0f0f33463636464636560f0f0f0f0f0f0f0f33333336333536560f0f0f0f0f0f0f0f23233636234636460f0f0f0f0f0f0f0f3333333344443345080a080a080c080e080a080a080c08250b0b0b0b0c0c0e0e0b0b0b0b0c0c1525080a080a08350846080a080a082508250b0b0b0b344545450b0b0b0b353525350a0a0a0a0e0e0e0e0a0a0a0a263615360b0b0b0b0e0e0e0e0b0b0b0b263515360a0a0a0a253626460a0a0a0a252515250b0b0b0b343434560b0b0b0b34353535080b080b080c0846080b080b080c08360b0b0b0b0c0c12450b0b0b0b0c0c1525080b080b08350846080b080b084608250b0b0b0b242424450b0b0b0b353525250b0b0b0b234636460b0b0b0b364636460b0b0b0b334633460b0b0b0b334636560b0b0b0b232323460b0b0b0b234625460b0b0b0b232323230b0b0b0b34233435080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c34250c0c3535080a080a08240835080a080a08250825243424353445354524453535253525250a0a0a0a0e0e0e0e0a0a0a0a242515360e0e0e0e0e0e0e0e34343436343535350a0a0a0a242424460a0a0a0a2425252524342426344524452434353524352525080c0824080c0835080c0825080c08250c0c34450c0c34350c0c34250c0c1535082408350824083508240825082508252434243534452445242435353545352524463636344636562446364624463646333333463445333533333336342515352423243624232446242435252424152534443434444434443444343434443435080a080a080c080e080a080a080c0826090c090e090c090e090c0935090c0935080a080a080d0845080a080a080d0825090d0924090d0945090d0935090d0925090a090a090d090e090a090a090d0926090d090e090d090e090d0946090d0956090a090a090d0956090a090a090d0946090d0934090d0945090d0935090d0935080c0816080c0826080c0816080c0826090c0936090c0945090c0926090c0946080d0826080d0836080d0835080d0836090d0924090d0945090d0935090d0936090d0946090d0936090d0926090d0936090d0923090d0936090d0926090d0946090d0913090d0936090d0926090d0936090d0913090d0923090d0913090d0936080a080a080c080e080a080a080c08250c0c0e0e0c0c0e0e0c0c15450c0c2625080a080a080d0835080a080a080d08250d0d34550d0d45450d0d25350d0d25350a0a0a0a0d0d0e0e0a0a0a0a0d0d26360d0d0e0e0d0d0e0e0d0d15460d0d26250a0a0a0a0d0d11350a0a0a0a0d0d25250d0d44550d0d44450d0d44350d0d2545080c0826080c0835080c0816080c08360c0c16450c0c26350c0c16160c0c2625080d0826080d0835080d0835080d08360d0d34340d0d34550d0d34550d0d36350d0d23560d0d36560d0d26260d0d26460d0d23230d0d23450d0d23260d0d26460d0d13130d0d13360d0d26260d0d26360d0d23340d0d23340d0d23230d0d2335080a080a080c080e080a080a080c0815090c090e090c090e090c0925090c0915080a080a08250835080a080a0836081509240945093509450935093509350925090a090a090e090e090a090a09360926090e090e090e090e0900092509350915090a090a09250956090a090a0936091509340945093409450934093509350935080c0816080c0826080c0825080c0826090c0916090c0945090c0925090c0926082608350826082608160825083608150924092409240945092409450946092509130946093609360926094609360936092309230936093609230926093609460913091309130936091309350936093609130924091309130913092409130925080a080a080c080e080a080a080c08150c0c0e0e0c0c0e0e0c0c24450c0c1525080a080a08140835080a080a08250815142414352435354514252535253525150a0a0a0a0e0e0e0e0a0a0a0a142515150e0e0e0e0e0e0e0e24242425352515250a0a0a0a141414350a0a0a0a2525151514443445243524551414254525352515080c0814080c0835080c0825080c08260c0c24240c0c24450c0c24450c0c2625081408140814083508140835083608151424141424352445141425351635251514241414363636562626264626463636232423242335233523232323362526251313141413131313131325252636151524342424343434342424242424342425080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c11360c0c2636080a080a08000846080a080a08360826002212361135114500002535263525250a0a0a0a0e0e0e0e0a0a0a0a263626360e0e0e0e0e0e0e0e22362626363626460a0a0a0a123626360a0a0a0a2636263634362626443626463436263626362636080c0836080c0826080c0816080c08260c0c11460c0c26460c0c16160c0c1636080008360826082608160836082608262434242426262646161616361636262600362626262626361616162616261616233333462336364623462636363626361323233613363646132626362636262613332323232323461313133613362626080a080a080c080e080a080a080c08360c0c0e0e0c0c0e0e0c0c11360c0c2625080a080a08110846080a080a08360836115522554545454511551135453525350a0a0a0a0e0e0e0e0a0a0a0a223626460e0e0e0e0e0e0e0e22222226222526460a0a0a0a223622360a0a0a0a2236264622222236445522452222222644352245080c0811080c0826080c0816080c08360c0c11110c0c11350c0c11160c0c1636081108110826082608110816082608361134113411451145111111112635163511222236112626361136162626261626112222361125113611221126262616361122233611261136131326362626262623333333232323332333233323232336080a080a080c080e080a080a080c08260c0c0e0e0c0c0e0e0c0c00360c0c2626080a080a08000846080a080a08360815001245450000454535353535353525250a0a0a0a0e0e0e0e0a0a0a0a123626360e0e0e0e0e0e0e0e12122626123626360a0a0a0a121212360a0a0a0a1236153612121226121212363412453534122535080c0800080c0826080c0816080c08260c0c00000c0c00260c0c16160c0c1626080008000800082608000825082608260000242400000000000035351626252500121226002626360016162616261616003312262336124600001626163616160012122600001236000015261626162613232323131323231313132313131326080a080a080c080e080a080a080c08000c0c0e0e0c0c0e0e0c0c24340c0c2425080a080a08140824080a080a08140815143424242424244514141435143525250a0a0a0a0e0e0e0e0a0a0a0a122212360e0e0e0e0e0e0e0e22222222343422350a0a0a0a121212120a0a0a0a2412242524342424343424342434242424342425080c0800080c0811080c0800080c08260c0c11240c0c11240c0c11110c0c11250800081408000800080008140800081514241414242424241414141414241415002212121111113600000026002616161122222211111122112211221111112600121212000012120000001200000016002212121124112200001412001100000000312242133323330021122200110000003323331323131321213143233313331222123312232323223122222231223300110033002313131121112111111123000012120000001300211222001100000809080a0809081309090a0a09091333080a080a082308230a0a0a0a2231223308090833080908130909112109091123080008120800081300211222001100000033233313231313212131432333133312221233122323232231222222312233001100330023131311211121111111230000121200000013002112220011000008090809080a080b08090809080a08000a0a0b0b0a0a0b0b0a0a23330a0a23230809080908130823080908090813081313332323232323331313132313231313090909090b0b0b0b09090909122212120b0b0b0b0b0b0b0b22222222333322220909090912121212090909092312231223332323333323332333232323332323080a0800080a0811080a0800080a08000a0a11230a0a11230a0a11110a0a1111080008130800080008000813080008001323131323232323131313131323131300221212111111220000001200110000112222221111112211221122111111110012121200001212000000120000000000221212112311220000131200110000000021122200110000002212121123112200001312001100000809081209091122080008120011000000221212111111220000001200110000000011000008121112001300000000000000
def hopShapes : Nat := 0x1caf00e4700723443118018aad8935102b220150f00a66c0533061d95406c900363c01a1a00d8a202840014180090a20182000408002000000000000
def genWords : Nat := 0x222d688000000000000445911000000000000088b1b20000000000001116348000000000000222c689000000034210445911000000008462088b1b2000000010c481116348000000021900a22c689000032107654445ad100000cea8462088b1b200001d590c48111634800003b229900a22c689000832107654485ad100010cea8462088b1b200021d590c48111634800043b229900a22c68900085274163044d8ec6000a870ec42088b5a200021d884150d1164440003c3229890222c6900008675342014458d121350ec420a8688b22202a5e1914c481116348054c33a9a100a22c689b732a61098544859610632a41096f4c8ab1ab262e951d8c48113634d3b2a5d4c1908222d688ab98675410324458d917512ec8a460288b1a2400000000000110244400000000000022046c80000000000004408d200000000000008811a24000000008c4110236400000000189022046900000000032014408d12000000420a86881222000000114c48110234800000029a100a204689000006210543480911000000c8a62408811a400000194d080510234480002a3b1890224469a0000675410324408d900000ec8a46028811a2400000000000110036400000000000022006900000000000004400d120000000002408801a40000000000805100344800000001890224069a0000000010324400d900000000046028801a240000001040c9200364000000021180a20068900000000000044001200000000000008800224000000000005100044800000000100a400090000000000012450011400000000024089002240000000000011000048000000000002240009
def triWords : Nat := 0x188b18a258848ac222360520b1182569242c250559448b0120d62822b215119602a8831446412b012918501a8028c40192340a5190498c05446418a22129180518800d344055a000e88
end Sparse128Quarter

namespace Sparse128Quarter
open Radix

-- One lookup table per local orbit generator. The proof checks the full input-to-output map.
def hopWidth (idx : ℕ) := field 0x55558888999999999bbbcccccc0000444666777888000334445500233301 (4*idx) 4
def hopNibbles : Nat := 0x800000800000800000800000800000800000800000800001701601501401301201101000700600500400300200100000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000f00e00d00c00700600500400b00a00900800300200100000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000f00e00b00a00d00c00900800700600300200500400100000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000f00d00e00c00b00900a00800700500600400300100200000000000000000000000000000000000000000000000000000f00e00d00c00b00a0090080070060050040030020010000f00e00d00c00b00a00900800700600500400300200100000000000000000000000000000000000000000000000000000f00e00d00c00700600500400b00a009008003002001000000f00e00d00c00700600500400b00a0090080030020010000000000000000000000000000000000000000000000000000f00e00b00a00d00c009008007006003002005004001000000f00e00b00a00d00c0090080070060030020050040010000000000000000000000000000000000000000000000000000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00b00900a00800700500600400300100200010000010000010000010000010000010000010000010000000f00e00d00c00b00a0090080070060050040030020010000f00e00d00c00b00a00900800700600500400300200100001000001000001000001000001000001000001000001000000f00e00d00c00700600500400b00a009008003002001000000f00e00d00c00700600500400b00a0090080030020010001000001000001000001000001000001000001000001000000f00e00b00a00d00c009008007006003002005004001000000f00e00b00a00d00c0090080070060030020050040010001000001000001000001000001000001000001000001000000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00b00900a0080070050060040030010020001000001000001000001000001000001000001000001000000b40a40340240b00a003002009408401400409008001000004b04a04304200b00a0030020490480410400090080010000200000200000200000200000200000200000200000200001981180980181901100900101881080880081801000800000470460450440430420410400070060050040030020010001000001000001000001000001000001000001000001000000c60c40c20c008608408208004604404204000600400200003903102902101901100900103803002802001801000800008000008000008000008000008000008000008000008000017015016014013011012010007005006004003001002000000f00e00b00a00d00c0090080070060030020050040010001000001000001000001000001000001000001000001000000e80e00c80c00680600480400a80a00880800280200080000170150160140130110120100070050060040030010020007006003002005004001000007006003002005004001000000c60c40c20c008608408208004604404204000600400200003903102902101901100900103803002802001801000800068060048040028020008000068060048040028020008000017015016014013011012010007005006004003001002000000f00e00b00a00d00c0090080070060030020050040010007006005004003002001000007006005004003002001000000e80e00c80c00680600480400a80a008808002802000800001701501601401301101201000700500600400300100200088c88888488080c80880480008c08808408000c00800400044344244144040340240140004304204104000300200100033032031030023022021020013012011010003002001000022a20a02a00a228208028008222202022002220200020000115105015005114104014004111101011001110100010000cc0c808c0880c40c008408004c04800c0080440400040000f00b00700300e00a00600200d00900500100c008004000000f00b00700300e00a00600200d00900500100c008004000000f00e00b00a00d00c0090080070060030020050040010000f00e00d00c00b00a0090080070060050040030020010000f00e00d00c00b00a0090080070060050040030020010000000f00e00d00c00b00a009008007006005004003002001000f00e00d00c00700600500400b00a009008003002001000000f00e00d00c00700600500400b00a009008003002001000000f00b00700300e00a00600200d00900500100c008004000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00700500600400b00900a00800300100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00e00d00c00700600500400b00a00900800300200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00e00b00a00d00c00900800700600300200500400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00d00e00c00b00900a00800700500600400300100200000000000000000000000000000000000000000000000000000600400200000600400200000600400200000600400200003903102902101901100900103803002802001801000800000000000000000000000000000000000000000000000000003001002000003001002000003001002000003001002000000f00e00b00a00d00c00900800700600300200500400100000000000000000000000000000000000000000000000000002802000800002802000800002802000800002802000800001701501601401301101201000700500600400300100200000000000000000000000000000000000000000000000000004604404204000600400200004604404204000600400200003903102902101901100900103803002802001801000800000000000000000000000000000000000000000000000000007005006004003001002000007005006004003001002000000f00e00b00a00d00c0090080070060030020050040010000000000000000000000000000000000000000000000000000680600480400280200080000680600480400280200080000170150160140130110120100070050060040030010020000000000000000000000000000000000000000000000000000f00b00700300e00a00600200d00900500100c008004000000f00e00b00a00d00c0090080070060030020050040010000000000000000000000000000000000000000000000000000f00e00d00c00700600500400b00a009008003002001000000f00b00700300e00a00600200d00900500100c0080040000000000000000000000000000000000000000000000000000f00d00e00c00b00900a008007005006004003001002000000f00d00e00c00700500600400b00900a00800300100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700600300200500400100000700600300200500400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700500600400300100200000700500600400300100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00e00b00a00d00c00900800700600300200500400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00b00700300e00a00600200d00900500100c00800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00d00e00c00700500600400b00900a00800300100200000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000f00b00700300e00a00600200d00900500100c00800400000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000000f00d00e00c00700500600400b00900a008003001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003001002000003001002000003001002000003001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007005006004003001002000007005006004003001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007003005001006002004000007003005001006002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007006003002005004001000007006003002005004001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000001000001000001000001000001000001000
def hopBit (idx k : ℕ) := field (packedEntry genWords idx 75 >>> 27) (4*k) 4
def hopNib (idx part digit : ℕ) :=
  field (packedEntry hopNibbles idx 576) (12*(16*part+digit)) 12
def hopPermute (idx j : ℕ) :=
  hopNib idx 0 (j%16) ||| hopNib idx 1 ((j>>>4)%16) ||| hopNib idx 2 ((j>>>8)%16)

def hopGoodNib (idx : ℕ) : Bool :=
  (List.range 3).all fun part => (List.range 16).all fun digit =>
    decide (hopNib idx part digit =
      scatter (hopBit idx) (digit <<< (4*part)) (hopWidth idx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def hopNibs_verified : (List.range 65).all hopGoodNib = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hopSplit : (List.range 4096).all (fun (j : ℕ) =>
    decide (((j%16) <<< 0 ||| (((j>>>4)%16) <<< 4) ||| (((j>>>8)%16) <<< 8)) = j)) = true := by
  decide +kernel

theorem hopPermute_eq {idx j : ℕ} (hi : idx<65) (hj : j<4096) :
    hopPermute idx j = scatter (hopBit idx) j (hopWidth idx) := by
  have hh := List.all_eq_true.mp hopNibs_verified idx (List.mem_range.mpr hi)
  have he (k d : ℕ) (hk:k<3) (hd:d<16) :
      hopNib idx k d = scatter (hopBit idx) (d <<< (4*k)) (hopWidth idx) :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (show (List.range 3).all _ = true from hh) k (List.mem_range.mpr hk))
      d (List.mem_range.mpr hd))
  have hs := of_decide_eq_true (List.all_eq_true.mp hopSplit j (List.mem_range.mpr hj))
  unfold hopPermute
  rw [he 0 _ (by decide) (Nat.mod_lt _ (by decide)),he 1 _ (by decide) (Nat.mod_lt _ (by decide)),
      he 2 _ (by decide) (Nat.mod_lt _ (by decide)),← scatter_or,← scatter_or]
  exact congrArg (fun z => scatter (hopBit idx) z (hopWidth idx)) hs

end Sparse128Quarter

namespace Sparse128Quarter
open Radix

def hopShapeWord (s : ℕ) := packedEntry hopShapes s 21
def ngHop (s : ℕ) := field (hopShapeWord s) 7 3
def ntHop (s : ℕ) := field (hopShapeWord s) 17 4
def hopIdx (s a : ℕ) := field (hopShapeWord s) 0 7+a
def hopGen (s a : ℕ) := packedEntry genWords (hopIdx s a) 75
def hopTri (s a : ℕ) := packedEntry triWords (field (hopShapeWord s) 10 7+a) 21
def hopDigit (s a i : ℕ) := hopBit (hopIdx s a) i
def nextHop (s a j : ℕ) := scatter (hopDigit s a) j (nDigits s)
def fastNextHop (s a j : ℕ) :=
  if hopIdx s a<65 ∧ j<4096 ∧ hopWidth (hopIdx s a)=nDigits s then hopPermute (hopIdx s a) j
  else nextHop s a j
theorem fastNextHop_eq (s a j : ℕ) : fastNextHop s a j=nextHop s a j := by
  unfold fastNextHop
  split
  · rename_i h; rw [hopPermute_eq h.1 h.2.1,h.2.2]; rfl
  · rfl
def hopCode (s j : ℕ) := packedEntry hopWords (startId s+j) 8
def hopDepth (s j : ℕ) := hopCode s j >>> 4
def hopCl (s : ℕ) := colorList (shapeCode s)
def hopEquiv (s a : ℕ) := decodeSwaps (hopCl s).length (field (hopGen s a) 0 18)
def hopSigma (s a : ℕ) := decodeSwaps 3 (field (hopGen s a) 18 9)

def genHopPass (s a : ℕ) : Bool :=
  let e:=hopEquiv s a
  decide ((∀ i, (hopCl s).get i = hopSigma s a ((hopCl s).get (e i))) ∧
    (∀ k : Fin (nDigits s), hopDigit s a k.val < nDigits s) ∧
    (∀ i j : Fin (hopCl s).length, i≠j → ∀ k : Fin (nDigits s),
      position s k.val = bitIndex i.val j.val ↔
      position s (hopDigit s a k.val) = bitIndex (e i).val (e j).val))

def triHopPass (s a : ℕ) : Bool :=
  let v:=hopTri s a
  triPass (shapePattern s (v >>> 9)) (field v 0 3) (field v 3 3) (field v 6 3)

def hopGeometry (s : ℕ) :=
  (List.range (ngHop s)).all (genHopPass s) && (List.range (ntHop s)).all (triHopPass s)

def hopCheck (s j : ℕ) : Bool :=
  let tag:=hopCode s j % 16
  let tgt:=directAt s (startId s+j)
  if tag=0 then decide (tgt=some (startId s+j)) else
  if tag<8 then
    let j':=fastNextHop s (tag-1) j
    decide (tag-1<ngHop s ∧ j'<directSlots s ∧ hopDepth s j' < hopDepth s j ∧
        tgt=directAt s (startId s+j')) else
    let a:=tag-8
    let m:=hopTri s a >>> 9
    decide (a<ntHop s ∧ j &&& m = m ∧ tgt=none)

def hopValid := ∀ s<23, hopGeometry s=true ∧ ∀ j<directSlots s, hopCheck s j=true

theorem hop_scatter_comp (p f : ℕ→ℕ) (j r : ℕ) (h : ∀ i<r, f i<r) :
    scatter p (scatter f j r) r = scatter (fun i=>p (f i)) j r := by
  apply Nat.eq_of_testBit_eq; intro k; apply Bool.eq_iff_iff.mpr
  rw [test_scatter,test_scatter]
  constructor
  · rintro ⟨i,hi,hu,hv⟩
    obtain ⟨l,hl,he,hb⟩:= (test_scatter j r i).mp hv
    exact ⟨l,hl,by simpa only [he] using hu,hb⟩
  · rintro ⟨l,hl,he,hb⟩
    exact ⟨f l,h l hl,he,(test_scatter j r (f l)).mpr ⟨l,hl,rfl,hb⟩⟩

theorem X_hopGen {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
    (s a j : ℕ) (hg : genHopPass s a=true) :
    X w cl adj (shapePattern s j) = X w cl adj (shapePattern s (nextHop s a j)) := by
  obtain ⟨hc,hd,he⟩ := of_decide_eq_true hg
  have E : ∀ k<nDigits s, bitAgree (hopEquiv s a) (position s k) (position s (hopDigit s a k)) := by
    intro k hk i l hne
    exact he i l hne ⟨k,hk⟩
  change X w cl adj ⟨hopCl s,scatter (position s) j (nDigits s)⟩ =
    X w cl adj ⟨hopCl s,scatter (position s) (scatter (hopDigit s a) j (nDigits s)) (nDigits s)⟩
  rw [hop_scatter_comp _ _ _ _ (fun i hi=>hd ⟨i,hi⟩)]
  exact isoIE w cl adj (hopEquiv s a) (hopSigma s a) hc (scatter_agree _ _ _ _ _ E) (List.Forall₂.nil)

theorem hop_up_bit (s j m k : ℕ) (h : j &&& m = m)
    (hb : (shapePattern s m).mask.testBit k=true) :
    (shapePattern s j).mask.testBit k=true := by
  change (scatter (position s) j (nDigits s)).testBit k=true
  obtain ⟨a,ha,he,hv⟩:= (test_scatter m (nDigits s) k).mp hb
  apply (test_scatter j (nDigits s) k).mpr
  refine ⟨a,ha,he,?_⟩
  have hh:=congrArg (fun z : ℕ=>z.testBit a) h
  simpa only [Nat.testBit_and,hv,Bool.and_true] using hh

theorem tri_hop_up (s a j : ℕ) (hg : triHopPass s a=true)
    (h : j &&& (hopTri s a >>> 9) = (hopTri s a >>> 9)) :
    triPass (shapePattern s j) (field (hopTri s a) 0 3) (field (hopTri s a) 3 3)
      (field (hopTri s a) 6 3)=true := by
  obtain ⟨hi,hj,hk,hij,hik,hjk,ha,hb,hc⟩:= of_decide_eq_true hg
  apply decide_eq_true
  exact ⟨hi,hj,hk,hij,hik,hjk,hop_up_bit _ _ _ _ h ha,hop_up_bit _ _ _ _ h hb,
    hop_up_bit _ _ _ _ h hc⟩

theorem X_hop_valid {V : Type} [Fintype V] (w : V→ℚ) (cl : V→Fin 3) (adj : V→V→Prop)
    (ht : ∀ u v z, adj u v→adj u z→adj v z→False)
    (v : hopValid) (s j : ℕ) (hs : s<23) (hj : j<directSlots s) :
    X w cl adj (shapePattern s j) =
      (directAt s (startId s+j)).elim 0 (fun i=>X w cl adj (decodeDense i)) := by
  obtain ⟨Hgeo,Hchecks⟩:=v s hs
  simp only [hopGeometry,Bool.and_eq_true] at Hgeo
  obtain ⟨hgens,htris⟩:=Hgeo
  suffices H : ∀ z j, hopDepth s j=z → j<directSlots s →
      X w cl adj (shapePattern s j) = (directAt s (startId s+j)).elim 0
        (fun i=>X w cl adj (decodeDense i)) from H _ _ rfl hj
  intro z; induction z using Nat.strong_induction_on with
  | h z ih =>
    intro j hdepth hj
    have hc:=Hchecks j hj
    unfold hopCheck at hc; dsimp only at hc
    split at hc
    · have h0:=of_decide_eq_true hc
      rw [h0]; change _ = X w cl adj (decodeDense (startId s+j))
      rw [decode_at s j (directRange hs hj).2]
    · split at hc
      · obtain ⟨ha,hb,hl,htg⟩ := of_decide_eq_true hc
        rw [htg,←ih _ (show _<z by omega) _ rfl hb, fastNextHop_eq]
        exact X_hopGen w cl adj _ _ _ (List.all_eq_true.mp hgens _ (List.mem_range.mpr ha))
      · obtain ⟨ha,hb,htg⟩:= of_decide_eq_true hc
        rw [htg]
        exact X_zero_triangle w cl adj ht (tri_hop_up _ _ _ (List.all_eq_true.mp htris _ (List.mem_range.mpr ha)) hb)
end Sparse128Quarter

namespace Sparse128Quarter
open Radix
def hopTile (s t : ℕ) := (List.range (min 128 (directSlots s-128*t))).all fun k => hopCheck s (128*t+k)
theorem fromHopTiles {s N : ℕ} (hm:directSlots s≤128*N) (ht:∀t : Fin N, hopTile s t.val=true)
    (j : ℕ) (hj:j<directSlots s) : hopCheck s j=true := by
  let t : Fin N := ⟨j/128,by omega⟩
  have H := List.all_eq_true.mp (ht t) (j%128) (List.mem_range.mpr (by dsimp only [t]; omega))
  have E : 128*t.val+j%128=j := by dsimp [t]; omega
  simpa only [E] using H
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH0 : hopGeometry 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH0_0 : hopTile 0 0=true := by decide +kernel
theorem allHops0 : hopGeometry 0=true ∧ ∀ j<directSlots 0, hopCheck 0 j=true := by
  refine ⟨geoH0,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH1 : hopGeometry 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH1_0 : hopTile 1 0=true := by decide +kernel
theorem allHops1 : hopGeometry 1=true ∧ ∀ j<directSlots 1, hopCheck 1 j=true := by
  refine ⟨geoH1,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH1_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH2 : hopGeometry 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH2_0 : hopTile 2 0=true := by decide +kernel
theorem allHops2 : hopGeometry 2=true ∧ ∀ j<directSlots 2, hopCheck 2 j=true := by
  refine ⟨geoH2,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH2_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH3 : hopGeometry 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH3_0 : hopTile 3 0=true := by decide +kernel
theorem allHops3 : hopGeometry 3=true ∧ ∀ j<directSlots 3, hopCheck 3 j=true := by
  refine ⟨geoH3,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH3_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH4 : hopGeometry 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH4_0 : hopTile 4 0=true := by decide +kernel
theorem allHops4 : hopGeometry 4=true ∧ ∀ j<directSlots 4, hopCheck 4 j=true := by
  refine ⟨geoH4,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH4_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH5 : hopGeometry 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH5_0 : hopTile 5 0=true := by decide +kernel
theorem allHops5 : hopGeometry 5=true ∧ ∀ j<directSlots 5, hopCheck 5 j=true := by
  refine ⟨geoH5,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH5_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH6 : hopGeometry 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH6_0 : hopTile 6 0=true := by decide +kernel
theorem allHops6 : hopGeometry 6=true ∧ ∀ j<directSlots 6, hopCheck 6 j=true := by
  refine ⟨geoH6,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH7 : hopGeometry 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH7_0 : hopTile 7 0=true := by decide +kernel
theorem allHops7 : hopGeometry 7=true ∧ ∀ j<directSlots 7, hopCheck 7 j=true := by
  refine ⟨geoH7,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH8 : hopGeometry 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH8_0 : hopTile 8 0=true := by decide +kernel
theorem allHops8 : hopGeometry 8=true ∧ ∀ j<directSlots 8, hopCheck 8 j=true := by
  refine ⟨geoH8,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH8_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH9 : hopGeometry 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH9_0 : hopTile 9 0=true := by decide +kernel
theorem allHops9 : hopGeometry 9=true ∧ ∀ j<directSlots 9, hopCheck 9 j=true := by
  refine ⟨geoH9,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH10 : hopGeometry 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH10_0 : hopTile 10 0=true := by decide +kernel
theorem allHops10 : hopGeometry 10=true ∧ ∀ j<directSlots 10, hopCheck 10 j=true := by
  refine ⟨geoH10,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH11 : hopGeometry 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH11_0 : hopTile 11 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH11_1 : hopTile 11 1=true := by decide +kernel
theorem allHops11 : hopGeometry 11=true ∧ ∀ j<directSlots 11, hopCheck 11 j=true := by
  refine ⟨geoH11,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH11_0
  · exact tileH11_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH12 : hopGeometry 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH12_0 : hopTile 12 0=true := by decide +kernel
theorem allHops12 : hopGeometry 12=true ∧ ∀ j<directSlots 12, hopCheck 12 j=true := by
  refine ⟨geoH12,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH12_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH13 : hopGeometry 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH13_0 : hopTile 13 0=true := by decide +kernel
theorem allHops13 : hopGeometry 13=true ∧ ∀ j<directSlots 13, hopCheck 13 j=true := by
  refine ⟨geoH13,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH13_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH14 : hopGeometry 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH14_0 : hopTile 14 0=true := by decide +kernel
theorem allHops14 : hopGeometry 14=true ∧ ∀ j<directSlots 14, hopCheck 14 j=true := by
  refine ⟨geoH14,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH14_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH15 : hopGeometry 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH15_0 : hopTile 15 0=true := by decide +kernel
theorem allHops15 : hopGeometry 15=true ∧ ∀ j<directSlots 15, hopCheck 15 j=true := by
  refine ⟨geoH15,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH15_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH16 : hopGeometry 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_0 : hopTile 16 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_1 : hopTile 16 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_2 : hopTile 16 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_3 : hopTile 16 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_4 : hopTile 16 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_5 : hopTile 16 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_6 : hopTile 16 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_7 : hopTile 16 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_8 : hopTile 16 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_9 : hopTile 16 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_10 : hopTile 16 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_11 : hopTile 16 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_12 : hopTile 16 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_13 : hopTile 16 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_14 : hopTile 16 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_15 : hopTile 16 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_16 : hopTile 16 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_17 : hopTile 16 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_18 : hopTile 16 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_19 : hopTile 16 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_20 : hopTile 16 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_21 : hopTile 16 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_22 : hopTile 16 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_23 : hopTile 16 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_24 : hopTile 16 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_25 : hopTile 16 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_26 : hopTile 16 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_27 : hopTile 16 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_28 : hopTile 16 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_29 : hopTile 16 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_30 : hopTile 16 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH16_31 : hopTile 16 31=true := by decide +kernel
theorem allHops16 : hopGeometry 16=true ∧ ∀ j<directSlots 16, hopCheck 16 j=true := by
  refine ⟨geoH16,fromHopTiles (N:=32) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH16_0
  · exact tileH16_1
  · exact tileH16_2
  · exact tileH16_3
  · exact tileH16_4
  · exact tileH16_5
  · exact tileH16_6
  · exact tileH16_7
  · exact tileH16_8
  · exact tileH16_9
  · exact tileH16_10
  · exact tileH16_11
  · exact tileH16_12
  · exact tileH16_13
  · exact tileH16_14
  · exact tileH16_15
  · exact tileH16_16
  · exact tileH16_17
  · exact tileH16_18
  · exact tileH16_19
  · exact tileH16_20
  · exact tileH16_21
  · exact tileH16_22
  · exact tileH16_23
  · exact tileH16_24
  · exact tileH16_25
  · exact tileH16_26
  · exact tileH16_27
  · exact tileH16_28
  · exact tileH16_29
  · exact tileH16_30
  · exact tileH16_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH17 : hopGeometry 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_0 : hopTile 17 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_1 : hopTile 17 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_2 : hopTile 17 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_3 : hopTile 17 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_4 : hopTile 17 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_5 : hopTile 17 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_6 : hopTile 17 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_7 : hopTile 17 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_8 : hopTile 17 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_9 : hopTile 17 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_10 : hopTile 17 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_11 : hopTile 17 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_12 : hopTile 17 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_13 : hopTile 17 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_14 : hopTile 17 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH17_15 : hopTile 17 15=true := by decide +kernel
theorem allHops17 : hopGeometry 17=true ∧ ∀ j<directSlots 17, hopCheck 17 j=true := by
  refine ⟨geoH17,fromHopTiles (N:=16) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH17_0
  · exact tileH17_1
  · exact tileH17_2
  · exact tileH17_3
  · exact tileH17_4
  · exact tileH17_5
  · exact tileH17_6
  · exact tileH17_7
  · exact tileH17_8
  · exact tileH17_9
  · exact tileH17_10
  · exact tileH17_11
  · exact tileH17_12
  · exact tileH17_13
  · exact tileH17_14
  · exact tileH17_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH18 : hopGeometry 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH18_0 : hopTile 18 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH18_1 : hopTile 18 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH18_2 : hopTile 18 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH18_3 : hopTile 18 3=true := by decide +kernel
theorem allHops18 : hopGeometry 18=true ∧ ∀ j<directSlots 18, hopCheck 18 j=true := by
  refine ⟨geoH18,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH18_0
  · exact tileH18_1
  · exact tileH18_2
  · exact tileH18_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH19 : hopGeometry 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH19_0 : hopTile 19 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH19_1 : hopTile 19 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH19_2 : hopTile 19 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH19_3 : hopTile 19 3=true := by decide +kernel
theorem allHops19 : hopGeometry 19=true ∧ ∀ j<directSlots 19, hopCheck 19 j=true := by
  refine ⟨geoH19,fromHopTiles (N:=4) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH19_0
  · exact tileH19_1
  · exact tileH19_2
  · exact tileH19_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH20 : hopGeometry 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH20_0 : hopTile 20 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH20_1 : hopTile 20 1=true := by decide +kernel
theorem allHops20 : hopGeometry 20=true ∧ ∀ j<directSlots 20, hopCheck 20 j=true := by
  refine ⟨geoH20,fromHopTiles (N:=2) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH20_0
  · exact tileH20_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH21 : hopGeometry 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH21_0 : hopTile 21 0=true := by decide +kernel
theorem allHops21 : hopGeometry 21=true ∧ ∀ j<directSlots 21, hopCheck 21 j=true := by
  refine ⟨geoH21,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH21_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def geoH22 : hopGeometry 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tileH22_0 : hopTile 22 0=true := by decide +kernel
theorem allHops22 : hopGeometry 22=true ∧ ∀ j<directSlots 22, hopCheck 22 j=true := by
  refine ⟨geoH22,fromHopTiles (N:=1) (by decide) ?_⟩
  intro t; fin_cases t
  · exact tileH22_0
theorem verifiedHop : hopValid := by
  have H : ∀ s : Fin 23, hopGeometry s.val=true ∧ ∀ j<directSlots s.val, hopCheck s.val j=true := by
    intro s; fin_cases s
    · exact allHops0
    · exact allHops1
    · exact allHops2
    · exact allHops3
    · exact allHops4
    · exact allHops5
    · exact allHops6
    · exact allHops7
    · exact allHops8
    · exact allHops9
    · exact allHops10
    · exact allHops11
    · exact allHops12
    · exact allHops13
    · exact allHops14
    · exact allHops15
    · exact allHops16
    · exact allHops17
    · exact allHops18
    · exact allHops19
    · exact allHops20
    · exact allHops21
    · exact allHops22
  exact fun s hs=>H ⟨s,hs⟩
theorem hopCover (i : Fin 7997) : ∃ s j : ℕ, s<23 ∧ j<directSlots s ∧ i.val=startId s+j := by
  have n:=i.isLt
  by_cases h0 : i.val < 1
  · refine ⟨0,i.val-0,by decide,?_,?_⟩ <;> first | change i.val-0<1; omega | change i.val=0+(i.val-0); omega
  by_cases h1 : i.val < 2
  · refine ⟨1,i.val-1,by decide,?_,?_⟩ <;> first | change i.val-1<1; omega | change i.val=1+(i.val-1); omega
  by_cases h2 : i.val < 4
  · refine ⟨2,i.val-2,by decide,?_,?_⟩ <;> first | change i.val-2<2; omega | change i.val=2+(i.val-2); omega
  by_cases h3 : i.val < 5
  · refine ⟨3,i.val-4,by decide,?_,?_⟩ <;> first | change i.val-4<1; omega | change i.val=4+(i.val-4); omega
  by_cases h4 : i.val < 13
  · refine ⟨4,i.val-5,by decide,?_,?_⟩ <;> first | change i.val-5<8; omega | change i.val=5+(i.val-5); omega
  by_cases h5 : i.val < 17
  · refine ⟨5,i.val-13,by decide,?_,?_⟩ <;> first | change i.val-13<4; omega | change i.val=13+(i.val-13); omega
  by_cases h6 : i.val < 18
  · refine ⟨6,i.val-17,by decide,?_,?_⟩ <;> first | change i.val-17<1; omega | change i.val=17+(i.val-17); omega
  by_cases h7 : i.val < 50
  · refine ⟨7,i.val-18,by decide,?_,?_⟩ <;> first | change i.val-18<32; omega | change i.val=18+(i.val-18); omega
  by_cases h8 : i.val < 66
  · refine ⟨8,i.val-50,by decide,?_,?_⟩ <;> first | change i.val-50<16; omega | change i.val=50+(i.val-50); omega
  by_cases h9 : i.val < 74
  · refine ⟨9,i.val-66,by decide,?_,?_⟩ <;> first | change i.val-66<8; omega | change i.val=66+(i.val-66); omega
  by_cases h10 : i.val < 75
  · refine ⟨10,i.val-74,by decide,?_,?_⟩ <;> first | change i.val-74<1; omega | change i.val=74+(i.val-74); omega
  by_cases h11 : i.val < 331
  · refine ⟨11,i.val-75,by decide,?_,?_⟩ <;> first | change i.val-75<256; omega | change i.val=75+(i.val-75); omega
  by_cases h12 : i.val < 459
  · refine ⟨12,i.val-331,by decide,?_,?_⟩ <;> first | change i.val-331<128; omega | change i.val=331+(i.val-331); omega
  by_cases h13 : i.val < 523
  · refine ⟨13,i.val-459,by decide,?_,?_⟩ <;> first | change i.val-459<64; omega | change i.val=459+(i.val-459); omega
  by_cases h14 : i.val < 539
  · refine ⟨14,i.val-523,by decide,?_,?_⟩ <;> first | change i.val-523<16; omega | change i.val=523+(i.val-523); omega
  by_cases h15 : i.val < 540
  · refine ⟨15,i.val-539,by decide,?_,?_⟩ <;> first | change i.val-539<1; omega | change i.val=539+(i.val-539); omega
  by_cases h16 : i.val < 4636
  · refine ⟨16,i.val-540,by decide,?_,?_⟩ <;> first | change i.val-540<4096; omega | change i.val=540+(i.val-540); omega
  by_cases h17 : i.val < 6684
  · refine ⟨17,i.val-4636,by decide,?_,?_⟩ <;> first | change i.val-4636<2048; omega | change i.val=4636+(i.val-4636); omega
  by_cases h18 : i.val < 7196
  · refine ⟨18,i.val-6684,by decide,?_,?_⟩ <;> first | change i.val-6684<512; omega | change i.val=6684+(i.val-6684); omega
  by_cases h19 : i.val < 7708
  · refine ⟨19,i.val-7196,by decide,?_,?_⟩ <;> first | change i.val-7196<512; omega | change i.val=7196+(i.val-7196); omega
  by_cases h20 : i.val < 7964
  · refine ⟨20,i.val-7708,by decide,?_,?_⟩ <;> first | change i.val-7708<256; omega | change i.val=7708+(i.val-7708); omega
  by_cases h21 : i.val < 7996
  · refine ⟨21,i.val-7964,by decide,?_,?_⟩ <;> first | change i.val-7964<32; omega | change i.val=7964+(i.val-7964); omega
  refine ⟨22,i.val-7996,by decide,?_,?_⟩ <;> first | change i.val-7996<1; omega | change i.val=7996+(i.val-7996); omega
def hopSemanticValid := ∀ {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop),
  (∀u v, adj u v→c u≠c v) → (∀u v z, adj u v→adj u z→adj v z→False) →
  ∀ i:Fin 7997, X w c adj (decodeDense i.val) = (directCanon i.val).elim 0 (fun k=>X w c adj (decodeDense k))

theorem verifiedHopSemantic : hopSemanticValid := by
  intro V _ w c adj _hp ht i
  obtain ⟨s,j,hs,hj,he⟩:=hopCover i
  have hd : denseShape (startId s+j)=s := (directRange hs hj).2
  have hk : directCanon (startId s+j)=directAt s (startId s+j) := by
    rfl
  rw [he,decode_at s j hd,hk]
  exact X_hop_valid w c adj ht verifiedHop s j hs hj
theorem verifiedDirect : directValid := by
  intro i V _ w c adj hp ht
  exact verifiedHopSemantic w c adj hp ht i

end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def directFn (s i : ℕ) := directAt s (startId s+i)
def routeOk (g s : ℕ) :=
 let rs:=rec2 (filteredBlock g s) s
 let out:=blockE g s
 rs.all good && decide (foldBound rs < radixHalf) && allIdx out &&
   decide (mass (outList out) < radixHalf) &&
   decide (binEval (putDigit (directFn s)) 0 (foldCode rs) (nDigits s) = outZ out)

theorem directFn_val {V : Type} [Fintype V] (w : V→ℚ) (c : V→Fin 3) (adj : V→V→Prop)
    (hp : ∀u v, adj u v → c u≠c v) (ht : ∀u v t, adj u v→adj u t→adj v t→False)
    (s j : ℕ) (hs : s<23) (hj : j<2^nDigits s) :
    X w c adj (shapePattern s j) = (directFn s j).elim 0 (fun i=>X w c adj (decodeDense i)) := by
  obtain ⟨hb,hh⟩:=directRange hs (show j<directSlots s from hj)
  have he:=X_directCanon_of_check w c adj hp ht (startId s+j) (verifiedDirect ⟨_,hb⟩)
  change denseShape (startId s+j)=s at hh
  have hf : directCanon (startId s+j)=directFn s j := rfl
  simpa only [hf,decode_at _ _ hh] using he

end Sparse128Quarter.Radix

namespace Sparse128Quarter.Radix
open Sparse128Quarter

def mFn (s j : ℕ) : Option ℕ :=
  let k := packedEntry canonSelectors (startId s+j) 9
  if k=511 then none else some k

def mKey (i : ℕ) := packedEntry canonSelectors i 9
def mDict (j : ℕ) := packedEntry directTargets j 13
def mCheck (e : Lin ℕ) := e.all (fun p=>decide (mDict (mKey p.1)=p.1))
def mOut (e : Lin ℕ) := e.map (fun p=>(mKey p.1,p.2))
def mZ (e : Lin ℕ) : ℤ := (e.map (fun p : ℕ × ℤ => Int.shiftLeft p.2 (64*mKey p.1))).sum

theorem mFact (s j : ℕ) : (mFn s j).map mDict = directFn s j := by
  simp only [mFn,directFn,directAt]
  split <;> rfl

theorem mOut_val (Y : ℕ→ℚ) (e : Lin ℕ) (he : mCheck e=true) :
    linVal (fun i=>Y (mDict i)) (mOut e)=linVal Y e := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   obtain ⟨h,h'⟩ := (show mDict (mKey p.1)=p.1 ∧ mCheck t=true by
      simpa only [mCheck,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using he)
   simp only [mOut,List.map_cons,linVal_cons,h] at ih ⊢
   rw [ih h']

theorem mOut_mass (e : Lin ℕ) : mass (mOut e)=mass e := by
 induction e with
 | nil => rfl
 | cons p t ih => simp only [mOut,List.map_cons,mass] at ih ⊢; rw [ih]

theorem mOut_code (e : Lin ℕ) : mZ e=code radixBase (mOut e) := by
 induction e with
 | nil => rfl
 | cons p t ih =>
   simp only [mOut,mZ,List.map_cons,List.sum_cons,code] at ih ⊢
   rw [ih]
   apply congrArg (· + _)
   change (p.2 <<< (64*mKey p.1 : ℕ) : ℤ) = _
   rw [Int.shiftLeft_eq,radixBase,radixWidth,pow_mul]

def mRouteOk (g s : ℕ) :=
 let rs:=rec2 (filteredBlock g s) s
 let out:=blockE g s
 let e:=outList out
 rs.all good && decide (foldBound rs<radixHalf) && allIdx out &&
   decide (mass e<radixHalf) && mCheck e &&
   decide (binEval (putDigit (mFn s)) 0 (foldCode rs) (nDigits s)=mZ e)

theorem mRouteOk_sound (g s : ℕ) (hg : g<32) (hs : s<23) (hok : mRouteOk g s=true) :
    PieceSound g s := by
 intro V _ w c adj hp ht
 simp only [mRouteOk,rec2_eq,Bool.and_eq_true,decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,hk⟩,he⟩:=hok
 let rs:=rawRecords (filteredBlock g s) s
 let t:=rs.flatMap recordGhost
 have hm : mass t < radixHalf := by change mass (rs.flatMap _) < _; simpa only [foldBound_eq] using h1
 have hmo : mass (mOut (outList (blockE g s)))<radixHalf := (mOut_mass _).trans_lt h3
 have hc : code radixBase (routed (mFn s) t) = code radixBase (mOut (outList (blockE g s))) := by
   rw [←mOut_code,←he,foldCode_eq,binEval_routed _ _ _ hm (raw_all_bound _ _)]
 let Y := fun j=> X w c adj (decodeDense j)
 have hsem := val_eq_of_code_eq (fun j=>Y (mDict j)) ((mass_routed _ _).trans_lt hm) hmo hc
 rw [←val_out _ _ h2,←mOut_val Y _ hk,←hsem,val_routed,←filteredInputs g s hg,←raw_all_val w c adj hp _ s h0]
 unfold linVal
 apply congrArg List.sum
 apply List.map_congr_left
 intro p hp'
 apply congrArg (((p.2:ℚ)* ·))
 have hd:=directFn_val w c adj hp ht s p.1 hs (raw_all_bound _ _ p hp')
 rw [←mFact] at hd
 cases hh:mFn s p.1 <;> simpa only [hh,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some] using hd.symm

end Sparse128Quarter.Radix

namespace Sparse128Quarter
open Radix

end Sparse128Quarter

namespace Sparse128Quarter.Radix
open Sparse128Quarter
end Sparse128Quarter.Radix

/- # Exact graph certificate assembly for the existing H2 statement

Each packet is independently derived from the typed rows and compared in the Lean kernel against its signed endpoint. The 12-by-23 cover accounts for every row and every feasible colour multiplicity; empty blocks use the structurally proved zero relation. -/
namespace Sparse128Quarter.Radix
open Sparse128Quarter

def routePiece (g s : ℕ) (h : g<32 ∧ s<23) (c : mRouteOk g s=true) : PacketProof :=
 ⟨(g,s),mRouteOk_sound g s h.1 h.2 c⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack0 : List PacketProof := [
  routePiece 0 0 (by decide) (by decide +kernel),
  routePiece 0 1 (by decide) (by decide +kernel),
  routePiece 0 2 (by decide) (by decide +kernel),
  routePiece 0 3 (by decide) (by decide +kernel),
  routePiece 0 4 (by decide) (by decide +kernel),
  routePiece 0 5 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack1 : List PacketProof := [
  routePiece 0 6 (by decide) (by decide +kernel),
  routePiece 0 7 (by decide) (by decide +kernel),
  routePiece 0 8 (by decide) (by decide +kernel),
  routePiece 0 9 (by decide) (by decide +kernel),
  routePiece 0 10 (by decide) (by decide +kernel),
  routePiece 0 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack2 : List PacketProof := [
  routePiece 0 12 (by decide) (by decide +kernel),
  routePiece 0 13 (by decide) (by decide +kernel),
  routePiece 0 14 (by decide) (by decide +kernel),
  routePiece 0 15 (by decide) (by decide +kernel),
  routePiece 0 16 (by decide) (by decide +kernel),
  routePiece 0 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack3 : List PacketProof := [
  routePiece 0 18 (by decide) (by decide +kernel),
  routePiece 0 19 (by decide) (by decide +kernel),
  routePiece 1 7 (by decide) (by decide +kernel),
  routePiece 1 16 (by decide) (by decide +kernel),
  routePiece 1 17 (by decide) (by decide +kernel),
  routePiece 1 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack4 : List PacketProof := [
  routePiece 2 7 (by decide) (by decide +kernel),
  routePiece 2 16 (by decide) (by decide +kernel),
  routePiece 2 17 (by decide) (by decide +kernel),
  routePiece 2 19 (by decide) (by decide +kernel),
  routePiece 3 7 (by decide) (by decide +kernel),
  routePiece 3 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack5 : List PacketProof := [
  routePiece 3 17 (by decide) (by decide +kernel),
  routePiece 3 19 (by decide) (by decide +kernel),
  routePiece 4 7 (by decide) (by decide +kernel),
  routePiece 4 16 (by decide) (by decide +kernel),
  routePiece 4 17 (by decide) (by decide +kernel),
  routePiece 4 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack6 : List PacketProof := [
  routePiece 5 7 (by decide) (by decide +kernel),
  routePiece 5 16 (by decide) (by decide +kernel),
  routePiece 5 17 (by decide) (by decide +kernel),
  routePiece 5 19 (by decide) (by decide +kernel),
  routePiece 6 7 (by decide) (by decide +kernel),
  routePiece 6 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack7 : List PacketProof := [
  routePiece 6 17 (by decide) (by decide +kernel),
  routePiece 6 19 (by decide) (by decide +kernel),
  routePiece 7 7 (by decide) (by decide +kernel),
  routePiece 7 16 (by decide) (by decide +kernel),
  routePiece 7 17 (by decide) (by decide +kernel),
  routePiece 7 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack8 : List PacketProof := [
  routePiece 8 7 (by decide) (by decide +kernel),
  routePiece 8 16 (by decide) (by decide +kernel),
  routePiece 8 17 (by decide) (by decide +kernel),
  routePiece 8 19 (by decide) (by decide +kernel),
  routePiece 9 7 (by decide) (by decide +kernel),
  routePiece 9 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack9 : List PacketProof := [
  routePiece 9 17 (by decide) (by decide +kernel),
  routePiece 9 19 (by decide) (by decide +kernel),
  routePiece 10 7 (by decide) (by decide +kernel),
  routePiece 10 16 (by decide) (by decide +kernel),
  routePiece 10 17 (by decide) (by decide +kernel),
  routePiece 10 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack10 : List PacketProof := [
  routePiece 11 7 (by decide) (by decide +kernel),
  routePiece 11 16 (by decide) (by decide +kernel),
  routePiece 11 17 (by decide) (by decide +kernel),
  routePiece 11 19 (by decide) (by decide +kernel),
  routePiece 12 7 (by decide) (by decide +kernel),
  routePiece 12 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack11 : List PacketProof := [
  routePiece 12 17 (by decide) (by decide +kernel),
  routePiece 12 19 (by decide) (by decide +kernel),
  routePiece 13 7 (by decide) (by decide +kernel),
  routePiece 13 16 (by decide) (by decide +kernel),
  routePiece 13 17 (by decide) (by decide +kernel),
  routePiece 13 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack12 : List PacketProof := [
  routePiece 14 7 (by decide) (by decide +kernel),
  routePiece 14 16 (by decide) (by decide +kernel),
  routePiece 14 17 (by decide) (by decide +kernel),
  routePiece 14 19 (by decide) (by decide +kernel),
  routePiece 15 7 (by decide) (by decide +kernel),
  routePiece 15 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack13 : List PacketProof := [
  routePiece 15 17 (by decide) (by decide +kernel),
  routePiece 15 19 (by decide) (by decide +kernel),
  routePiece 16 7 (by decide) (by decide +kernel),
  routePiece 16 11 (by decide) (by decide +kernel),
  routePiece 16 12 (by decide) (by decide +kernel),
  routePiece 16 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack14 : List PacketProof := [
  routePiece 16 17 (by decide) (by decide +kernel),
  routePiece 16 19 (by decide) (by decide +kernel),
  routePiece 17 7 (by decide) (by decide +kernel),
  routePiece 17 11 (by decide) (by decide +kernel),
  routePiece 17 12 (by decide) (by decide +kernel),
  routePiece 17 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack15 : List PacketProof := [
  routePiece 17 17 (by decide) (by decide +kernel),
  routePiece 17 19 (by decide) (by decide +kernel),
  routePiece 18 7 (by decide) (by decide +kernel),
  routePiece 18 11 (by decide) (by decide +kernel),
  routePiece 18 12 (by decide) (by decide +kernel),
  routePiece 18 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack16 : List PacketProof := [
  routePiece 18 17 (by decide) (by decide +kernel),
  routePiece 18 19 (by decide) (by decide +kernel),
  routePiece 19 7 (by decide) (by decide +kernel),
  routePiece 19 11 (by decide) (by decide +kernel),
  routePiece 19 12 (by decide) (by decide +kernel),
  routePiece 19 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack17 : List PacketProof := [
  routePiece 19 17 (by decide) (by decide +kernel),
  routePiece 19 19 (by decide) (by decide +kernel),
  routePiece 20 4 (by decide) (by decide +kernel),
  routePiece 20 7 (by decide) (by decide +kernel),
  routePiece 20 11 (by decide) (by decide +kernel),
  routePiece 20 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack18 : List PacketProof := [
  routePiece 20 16 (by decide) (by decide +kernel),
  routePiece 20 17 (by decide) (by decide +kernel),
  routePiece 20 19 (by decide) (by decide +kernel),
  routePiece 21 2 (by decide) (by decide +kernel),
  routePiece 21 4 (by decide) (by decide +kernel),
  routePiece 21 7 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack19 : List PacketProof := [
  routePiece 21 8 (by decide) (by decide +kernel),
  routePiece 21 11 (by decide) (by decide +kernel),
  routePiece 21 12 (by decide) (by decide +kernel),
  routePiece 21 13 (by decide) (by decide +kernel),
  routePiece 21 14 (by decide) (by decide +kernel),
  routePiece 21 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack20 : List PacketProof := [
  routePiece 21 17 (by decide) (by decide +kernel),
  routePiece 21 18 (by decide) (by decide +kernel),
  routePiece 21 19 (by decide) (by decide +kernel),
  routePiece 21 20 (by decide) (by decide +kernel),
  routePiece 22 8 (by decide) (by decide +kernel),
  routePiece 22 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack21 : List PacketProof := [
  routePiece 22 17 (by decide) (by decide +kernel),
  routePiece 22 18 (by decide) (by decide +kernel),
  routePiece 22 20 (by decide) (by decide +kernel),
  routePiece 23 8 (by decide) (by decide +kernel),
  routePiece 23 16 (by decide) (by decide +kernel),
  routePiece 23 17 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack22 : List PacketProof := [
  routePiece 23 18 (by decide) (by decide +kernel),
  routePiece 23 20 (by decide) (by decide +kernel),
  routePiece 24 8 (by decide) (by decide +kernel),
  routePiece 24 11 (by decide) (by decide +kernel),
  routePiece 24 13 (by decide) (by decide +kernel),
  routePiece 24 16 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack23 : List PacketProof := [
  routePiece 24 17 (by decide) (by decide +kernel),
  routePiece 24 18 (by decide) (by decide +kernel),
  routePiece 24 20 (by decide) (by decide +kernel),
  routePiece 25 0 (by decide) (by decide +kernel),
  routePiece 25 2 (by decide) (by decide +kernel),
  routePiece 25 3 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack24 : List PacketProof := [
  routePiece 25 4 (by decide) (by decide +kernel),
  routePiece 25 5 (by decide) (by decide +kernel),
  routePiece 25 7 (by decide) (by decide +kernel),
  routePiece 25 8 (by decide) (by decide +kernel),
  routePiece 25 9 (by decide) (by decide +kernel),
  routePiece 25 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack25 : List PacketProof := [
  routePiece 25 12 (by decide) (by decide +kernel),
  routePiece 25 13 (by decide) (by decide +kernel),
  routePiece 25 16 (by decide) (by decide +kernel),
  routePiece 25 17 (by decide) (by decide +kernel),
  routePiece 25 18 (by decide) (by decide +kernel),
  routePiece 25 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack26 : List PacketProof := [
  routePiece 25 20 (by decide) (by decide +kernel),
  routePiece 26 0 (by decide) (by decide +kernel),
  routePiece 26 2 (by decide) (by decide +kernel),
  routePiece 26 3 (by decide) (by decide +kernel),
  routePiece 26 4 (by decide) (by decide +kernel),
  routePiece 26 5 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack27 : List PacketProof := [
  routePiece 26 7 (by decide) (by decide +kernel),
  routePiece 26 8 (by decide) (by decide +kernel),
  routePiece 26 9 (by decide) (by decide +kernel),
  routePiece 26 10 (by decide) (by decide +kernel),
  routePiece 26 11 (by decide) (by decide +kernel),
  routePiece 26 12 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack28 : List PacketProof := [
  routePiece 26 13 (by decide) (by decide +kernel),
  routePiece 26 14 (by decide) (by decide +kernel),
  routePiece 26 16 (by decide) (by decide +kernel),
  routePiece 26 17 (by decide) (by decide +kernel),
  routePiece 26 18 (by decide) (by decide +kernel),
  routePiece 26 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack29 : List PacketProof := [
  routePiece 26 20 (by decide) (by decide +kernel),
  routePiece 26 21 (by decide) (by decide +kernel),
  routePiece 27 9 (by decide) (by decide +kernel),
  routePiece 27 17 (by decide) (by decide +kernel),
  routePiece 27 18 (by decide) (by decide +kernel),
  routePiece 27 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack30 : List PacketProof := [
  routePiece 27 20 (by decide) (by decide +kernel),
  routePiece 27 21 (by decide) (by decide +kernel),
  routePiece 28 9 (by decide) (by decide +kernel),
  routePiece 28 17 (by decide) (by decide +kernel),
  routePiece 28 18 (by decide) (by decide +kernel),
  routePiece 28 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack31 : List PacketProof := [
  routePiece 28 20 (by decide) (by decide +kernel),
  routePiece 28 21 (by decide) (by decide +kernel),
  routePiece 29 9 (by decide) (by decide +kernel),
  routePiece 29 12 (by decide) (by decide +kernel),
  routePiece 29 13 (by decide) (by decide +kernel),
  routePiece 29 14 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack32 : List PacketProof := [
  routePiece 29 17 (by decide) (by decide +kernel),
  routePiece 29 18 (by decide) (by decide +kernel),
  routePiece 29 19 (by decide) (by decide +kernel),
  routePiece 29 20 (by decide) (by decide +kernel),
  routePiece 29 21 (by decide) (by decide +kernel),
  routePiece 30 2 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack33 : List PacketProof := [
  routePiece 30 4 (by decide) (by decide +kernel),
  routePiece 30 5 (by decide) (by decide +kernel),
  routePiece 30 7 (by decide) (by decide +kernel),
  routePiece 30 8 (by decide) (by decide +kernel),
  routePiece 30 9 (by decide) (by decide +kernel),
  routePiece 30 11 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack34 : List PacketProof := [
  routePiece 30 12 (by decide) (by decide +kernel),
  routePiece 30 13 (by decide) (by decide +kernel),
  routePiece 30 14 (by decide) (by decide +kernel),
  routePiece 30 16 (by decide) (by decide +kernel),
  routePiece 30 17 (by decide) (by decide +kernel),
  routePiece 30 18 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack35 : List PacketProof := [
  routePiece 30 19 (by decide) (by decide +kernel),
  routePiece 30 20 (by decide) (by decide +kernel),
  routePiece 30 21 (by decide) (by decide +kernel),
  routePiece 31 2 (by decide) (by decide +kernel),
  routePiece 31 4 (by decide) (by decide +kernel),
  routePiece 31 5 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack36 : List PacketProof := [
  routePiece 31 7 (by decide) (by decide +kernel),
  routePiece 31 8 (by decide) (by decide +kernel),
  routePiece 31 9 (by decide) (by decide +kernel),
  routePiece 31 11 (by decide) (by decide +kernel),
  routePiece 31 12 (by decide) (by decide +kernel),
  routePiece 31 13 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack37 : List PacketProof := [
  routePiece 31 14 (by decide) (by decide +kernel),
  routePiece 31 15 (by decide) (by decide +kernel),
  routePiece 31 16 (by decide) (by decide +kernel),
  routePiece 31 17 (by decide) (by decide +kernel),
  routePiece 31 18 (by decide) (by decide +kernel),
  routePiece 31 19 (by decide) (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pack38 : List PacketProof := [
  routePiece 31 20 (by decide) (by decide +kernel),
  routePiece 31 21 (by decide) (by decide +kernel),
  routePiece 31 22 (by decide) (by decide +kernel)]
def allPieces : List PacketProof := pack0 ++ pack1 ++ pack2 ++ pack3 ++ pack4 ++ pack5 ++ pack6 ++ pack7 ++ pack8 ++ pack9 ++ pack10 ++ pack11 ++ pack12 ++ pack13 ++ pack14 ++ pack15 ++ pack16 ++ pack17 ++ pack18 ++ pack19 ++ pack20 ++ pack21 ++ pack22 ++ pack23 ++ pack24 ++ pack25 ++ pack26 ++ pack27 ++ pack28 ++ pack29 ++ pack30 ++ pack31 ++ pack32 ++ pack33 ++ pack34 ++ pack35 ++ pack36 ++ pack37 ++ pack38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pieces_cover : Covers allPieces := by
  intro g; fin_cases g <;> decide +kernel
end Sparse128Quarter.Radix

/-- The asserted three-color branch, proved without an unmerged assumption. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H3_R1.H2 :=
  Sparse128Quarter.Radix.exact_H2_of_cover _ Sparse128Quarter.Radix.pieces_cover
